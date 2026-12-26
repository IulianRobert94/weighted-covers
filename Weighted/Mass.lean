/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Weighted.Primes

namespace Weighted
open Finset

variable {x y z p n J a : ℕ}

private theorem band_add (hxy : x ≤ y) (hyz : y ≤ z) (J : ℕ) :
    (∑ p ∈ band x y, J/p) + (∑ p ∈ band y z, J/p) = ∑ p ∈ band x z, J/p := by
  have hd : Disjoint (band x y) (band y z) := by
    refine disjoint_left.mpr (fun p hp hp' => ?_)
    exact (not_le.mpr (mem_band.mp hp').2.1) (mem_band.mp hp).2.2
  have he : band x y ∪ band y z = band x z := by
    ext p
    simp only [mem_union, mem_band]
    by_cases h : p.Prime <;> simp only [h, true_and, false_and, false_or]; omega
  rw [← sum_union hd, he]

private theorem band_transfer (hx : 16 ≤ x) (hj : x^16 ∣ J) :
    J ≤ 8*(∑ p ∈ band x (x^16), J/p) := by
  obtain ⟨t, rfl⟩ := hj
  calc
    _ ≤ 8*(∑ p ∈ band x (x^16), x^16/p)*t := Nat.mul_le_mul_right t (band_mass hx)
    _ = 8*(∑ p ∈ band x (x^16), x^16/p*t) := by rw [Nat.mul_assoc, sum_mul]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      refine sum_le_sum (fun p hp => ?_)
      apply (Nat.le_div_iff_mul_le (mem_band.mp hp).1.pos).mpr
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

/-- Iterating the elementary band bound increases the available mass. -/
theorem wide_mass (hx : 16 ≤ x) (hj : x^(16^n) ∣ J) :
    n*J ≤ 8*(∑ p ∈ band x (x^(16^n)), J/p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ 16 n, pow_mul] at hj ⊢
    let y := x^(16^n)
    have xy : x ≤ y := Nat.le_self_pow (by positivity) x
    have yz : y ≤ y^16 := Nat.le_self_pow (by decide) y
    have hd : y ∣ J := (dvd_pow_self y (by decide : 16 ≠ 0)).trans hj
    have h := ih hd
    have he := band_transfer (hx.trans xy) hj
    rw [← band_add xy yz, mul_add, Nat.add_mul, one_mul]
    exact Nat.add_le_add h he

theorem multiples_Ico (ha : 0 < a) (hp : 0 < p) (J : ℕ) :
    J/p ≤ ((Ico a (a+J)).filter (fun u => p ∣ u)).card := by
  let f : ℕ → ℕ := fun t => p*((a-1)/p + (t+1))
  rw [← card_range (J/p)]
  apply card_le_card_of_injOn f
  · intro t ht
    have ht' : t+1 ≤ J/p := mem_range.mp ht
    have h1 := Nat.lt_mul_div_succ (a-1) hp
    have h2 := Nat.mul_div_le (a-1) p
    have h3 := (Nat.mul_le_mul_left p ht').trans (Nat.mul_div_le J p)
    have h4 : p*((a-1)/p + 1) ≤ f t := Nat.mul_le_mul_left _ (by omega)
    have h5 : f t = p*((a-1)/p)+p*(t+1) := Nat.mul_add _ _ _
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,dvd_mul_right _ _⟩
  · intro i _ j _ e
    unfold f at e
    have := Nat.eq_of_mul_eq_mul_left hp e
    omega

def factors (P : Finset ℕ) (u : ℕ) : ℕ := (P.filter (· ∣ u)).card

theorem block_mass (hx : 16 ≤ x) (hj : x^(16^24) ∣ J) (ha : 0 < a) :
    3*J ≤ ∑ u ∈ Ico a (a+J), factors (band x (x^(16^24))) u := by
  have hs := wide_mass hx hj
  have ht : 3*J ≤ ∑ p ∈ band x (x^(16^24)), J/p := by omega
  refine ht.trans ?_
  unfold factors
  simp only [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro p hp
  rw [← card_filter]
  exact multiples_Ico ha (mem_band.mp hp).1.pos J

end Weighted
