/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Mathlib

/-!
For the first and last L indices in the falling factorial for n choose k,
a prime greater than 2L can occur at only one index in the shared divisors.
This module is independent of the existence proof for weighted covers.
-/

namespace Weighted.Ends

open Finset

/-- Symmetric exchange coefficient. -/
def coeff (k i : ℕ) := k * (k - 1).choose i

theorem coeff_eq {k : ℕ} (hk : 0 < k) (i : ℕ) :
    coeff k i = k.choose (i + 1) * (i + 1) := by
  have h := Nat.add_one_mul_choose_eq (k - 1) i
  rw [Nat.sub_add_cancel hk] at h
  exact h

theorem exchange (n : ℕ) {k i : ℕ} (hi : i < k) :
    coeff k i * n.choose k =
      (n - i) * n.choose i * (n - (i + 1)).choose (k - (i + 1)) := by
  rw [coeff_eq (by omega)]
  calc
    _ = n.choose k * k.choose (i + 1) * (i + 1) := by ring
    _ = _ := by
      rw [Nat.choose_mul hi, mul_right_comm, Nat.choose_succ_right_eq, mul_comm (n.choose i)]

theorem quotient_dvd {n k i : ℕ} (hn : k ≤ n) (hi : i < k) :
    (n - i) / Nat.gcd (n - i) (coeff k i) ∣ n.choose k := by
  have h := Nat.gcd_pos_of_pos_left (coeff k i) (show 0 < n - i by omega)
  apply (Nat.coprime_div_gcd_div_gcd h).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left h
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), exchange n hi, mul_assoc]
  exact dvd_mul_right _ _

theorem coeff_dvd {k : ℕ} (hk : 0 < k) (i : ℕ) :
    coeff k i ∣ k.descFactorial (i + 1) := by
  rw [coeff_eq hk, Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ]
  exact ⟨i.factorial, by ring⟩

theorem coeff_dvd_long {k L i : ℕ} (hk : 0 < k) (hi : i < L) :
    coeff k i ∣ k.descFactorial L := by
  apply (coeff_dvd hk i).trans
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hi)

abbrev Slot := Bool × ℕ

def slots (L : ℕ) : Finset Slot := univ ×ˢ range L

def idx (k : ℕ) (s : Slot) := if s.1 then k - 1 - s.2 else s.2

def shared (n k : ℕ) (s : Slot) := Nat.gcd (n - idx k s) (coeff k s.2)

theorem shared_eq (n : ℕ) {k : ℕ} {s : Slot} (hs : s.2 < k) :
    shared n k s = Nat.gcd (n - idx k s) (coeff k (idx k s)) := by
  unfold shared coeff idx
  split
  · rw [Nat.choose_symm_of_eq_add (show k - 1 = k - 1 - s.2 + s.2 by omega)]
  · rfl

theorem prime_source {n k p : ℕ} {s : Slot} (hp : p.Prime)
    (hk : 0 < k) (hd : p ∣ shared n k s) :
    ∃ d ≤ s.2, p ∣ k - d := by
  have h := hd.trans ((Nat.gcd_dvd_right _ _).trans (coeff_dvd hk s.2))
  rw [Nat.descFactorial_eq_prod_range] at h
  obtain ⟨d, hdi, hpd⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  exact ⟨d, (mem_range.mp hdi : d < s.2 + 1) |> Nat.le_of_lt_succ, hpd⟩

/-- If no divisor occupies the proposed interval then each shared divisor
has to be large. All comparisons are in the natural numbers. -/
theorem gap_necessary {n k B i : ℕ} (hn : 2 * k ≤ n) (hi : i < k) (hB : 0 < B)
    (gap : ∀ d, d ∣ n.choose k → d ≤ n → B * d ≤ n) :
    B < 2 * Nat.gcd (n - i) (coeff k i) := by
  let g := Nat.gcd (n - i) (coeff k i)
  let d := (n - i) / g
  have hd : d ≤ n := (Nat.div_le_self _ _).trans (Nat.sub_le n i)
  have he : g * d = n - i := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h := gap d (quotient_dvd (by omega) hi) hd
  suffices B * n < 2 * g * n from Nat.lt_of_mul_lt_mul_right this
  calc
    B * n < B * (2 * (n - i)) := Nat.mul_lt_mul_of_pos_left (by omega) hB
    _ = 2 * g * (B * d) := by rw [← he]; ring
    _ ≤ 2 * g * n := Nat.mul_le_mul_left _ h

private theorem same_side {n p i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (hij : i < j + p) (hji : j < i + p) (dx : p ∣ n - i) (dy : p ∣ n - j) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have := Nat.le_of_dvd (show 0 < (n - i) - (n - j) by omega) (Nat.dvd_sub dx dy)
    omega
  · exact h
  · have := Nat.le_of_dvd (show 0 < (n - j) - (n - i) by omega) (Nat.dvd_sub dy dx)
    omega

private theorem opposite_sides {n k L p i j d : ℕ} (hn : k ≤ n) (hk : 2 * L ≤ k)
    (hi : i < L) (hj : j < L) (hp : 2 * L < p) (hd : d ≤ i)
    (di : p ∣ n - i) (dj : p ∣ n - (k - 1 - j)) (dd : p ∣ k - d) : False := by
  have ha := Nat.dvd_sub dd (Nat.dvd_sub di dj)
  have := Nat.le_of_dvd (show 0 < k - d - (n - i - (n - (k - 1 - j))) by omega) ha
  omega

/-- An eligible prime cannot occur at two distinct positions, even at opposite ends. -/
theorem unique_slot {n k L p : ℕ} {s t : Slot}
    (hn : k ≤ n) (hk : 2 * L ≤ k) (hp : p.Prime) (hpL : 2 * L < p)
    (hs : s ∈ slots L) (ht : t ∈ slots L)
    (ds : p ∣ shared n k s) (dt : p ∣ shared n k t) : s = t := by
  have hi := mem_range.mp (mem_product.mp hs).2
  have hj := mem_range.mp (mem_product.mp ht).2
  have di := ds.trans (Nat.gcd_dvd_left _ _)
  have dj := dt.trans (Nat.gcd_dvd_left _ _)
  obtain ⟨d, hd, dd⟩ := prime_source hp (by omega) ds
  obtain ⟨e, he, de⟩ := prime_source hp (by omega) dt
  rcases s with ⟨a,i⟩
  rcases t with ⟨b,j⟩
  cases a <;> cases b <;> simp only [idx, Bool.false_eq_true, ↓reduceIte] at di dj hi hj hd he
  · have := same_side (by omega) (by omega) (by omega) (by omega) di dj
    subst j
    rfl
  · exact (opposite_sides hn hk hi hj hpL hd di dj dd).elim
  · exact (opposite_sides hn hk hj hi hpL he dj di de).elim
  · have := same_side (by omega) (by omega) (by omega) (by omega) di dj
    have hij : i = j := by omega
    subst j
    rfl

/-- The budget for each large prime is the valuation in a product of length L,
although the sum uses 2L positions. -/
theorem valuation_bound {n k L p : ℕ}
    (hn : k ≤ n) (hk : 2 * L ≤ k) (hp : p.Prime) (hpL : 2 * L < p) :
    ∑ s ∈ slots L, (shared n k s).factorization p ≤ (k.descFactorial L).factorization p := by
  by_cases h : ∃ s ∈ slots L, p ∣ shared n k s
  · obtain ⟨s, hs, ds⟩ := h
    rw [sum_eq_single_of_mem s hs]
    · have hi := mem_range.mp (mem_product.mp hs).2
      have hj : idx k s < n := by unfold idx; split <;> omega
      have hg := Nat.gcd_pos_of_pos_left (coeff k s.2) (show 0 < n - idx k s by omega)
      have hd : shared n k s ∣ k.descFactorial L :=
        (Nat.gcd_dvd_right _ _).trans (coeff_dvd_long (by omega) hi)
      exact ((Nat.factorization_le_iff_dvd hg.ne'
        (Nat.descFactorial_pos.mpr (by omega)).ne').mpr hd) p
    · intro t ht htne
      exact Nat.factorization_eq_zero_of_not_dvd
        (fun dt => htne (unique_slot hn hk hp hpL ht hs dt ds))
  · rw [sum_eq_zero]
    · exact Nat.zero_le _
    · intro s hs
      exact Nat.factorization_eq_zero_of_not_dvd (fun ds => h ⟨s, hs, ds⟩)

end Weighted.Ends
