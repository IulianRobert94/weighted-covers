/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Weighted.Variance

namespace Weighted
open Finset

variable {P : Finset ℕ} {W T N s r k D : ℕ}

def excluded (P : Finset ℕ) (s W N : ℕ) : Finset ℕ :=
  (sparse P W N ×ˢ range s).image (fun x => s*x.1 + x.2)

theorem excluded_count {u : ℕ} (h : ∀ p ∈ P, p.Prime ∧ W ≤ p ∧ p ≤ T)
    (hp : 0 < P.card) (hw : 0 < W) (ht : 0 < T)
    (hb : T ≤ u * P.card) (hs : T*T*W ≤ N) (s : ℕ) :
    (excluded P s W N).card * W ≤ (12 + 8*u) * N * s := by
  have hc : (excluded P s W N).card ≤ (sparse P W N).card*s := by
    refine card_image_le.trans ?_
    rw [card_product, card_range]
  refine (Nat.mul_le_mul_right W hc).trans ?_
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (sparse_count h hp hw ht hb hs)

theorem excluded_clean (he : k ∉ excluded P s W N) (hs : 0 < s) :
    k/s ∉ sparse P W N := fun h =>
  he (mem_image.mpr ⟨(k/s,k%s),
    mem_product.mpr ⟨h,mem_range.mpr (Nat.mod_lt k hs)⟩, Nat.div_add_mod k s⟩)

/-- One fixed retained prime s works at all middle positions. -/
theorem lift_remainder (h : k/s%r < W) (hs : 0 < s) (hd : s*W ≤ D) (hr : D ≤ r) :
    k%r < D ∧ s ∣ k - k%r := by
  let i := s*(k/s%r)+k%s
  have hi : i < D := by
    have hh := Nat.mul_le_mul_left s (show k/s%r+1 ≤ W from h)
    rw [Nat.mul_add, mul_one] at hh
    have := Nat.mod_lt k hs
    unfold i
    omega
  have he : k = r*(s*(k/s/r)) + i := by
    calc
      _ = s*(k/s)+k%s := (Nat.div_add_mod _ _).symm
      _ = s*(r*(k/s/r)+k/s%r)+k%s := by rw [Nat.div_add_mod (k/s) r]
      _ = _ := by unfold i; ring
  have hr' : k%r = i := by
    calc
      _ = (r*(s*(k/s/r)) + i)%r := congrArg (· % r) he
      _ = _ := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hi.trans_le hr)]
  rw [hr']
  refine ⟨hi, ?_⟩
  have hd' : k - i = r*(s*(k/s/r)) := by omega
  rw [hd']
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _

end Weighted
