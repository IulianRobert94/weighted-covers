/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Weighted.Polynomial

namespace Weighted
open Finset

open Filter

variable {k B : ℕ} {T : Finset ℕ} {a : ℕ → ℕ}

theorem endpoint_product (hk : 0 < k) (hl : legal k T a) :
    weight T a 1 * weight T a k ∣ k := by
  let A := T.filter (fun p => 1%p = a p)
  have he : T.filter (fun p => k%p = a p) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨hp0,he⟩ := mem_filter.mp hp
    exact (hl p hp0).2.2.1.ne he
  have hw : weight T a 1 = ∏ p ∈ A, p := by simp [weight, z, smooth, A]
  have hw' : weight T a k = z T k := by rw [weight, he,prod_empty,mul_one]
  have hd : (∏ p ∈ A, p) ∣ smooth T k := by
    have hsub : A ⊆ T := filter_subset _ _
    refine dvd_trans ?_ (prod_dvd_prod_of_subset A T (fun p => p^k.factorization p) hsub)
    apply prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨hp0,he⟩ := mem_filter.mp hp
    obtain ⟨hp',_,hl',_⟩ := hl p hp0
    rw [Nat.mod_eq_of_lt hp'.one_lt] at he
    have hd' : p ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
    have hpow : k.factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (Nat.mem_primeFactors.mpr ⟨hp',hd',hk.ne'⟩)
    exact dvd_pow_self p hpow
  rw [hw,hw']
  refine (mul_dvd_mul_right hd (z T k)).trans ?_
  exact dvd_of_eq (Nat.mul_div_cancel' (smooth_dvd T hk))

theorem square_lower (h : cover k B) : B^2 ≤ k := by
  obtain ⟨T,a,⟨p,hp⟩,hl,hw⟩ := h
  have hk := (hl p hp).1.pos.trans_le (hl p hp).2.1
  rw [pow_two]
  exact (Nat.mul_le_mul (hw 1 (mem_Icc.mpr ⟨le_rfl,hk⟩))
    (hw k (mem_Icc.mpr ⟨hk,le_rfl⟩))).trans (Nat.le_of_dvd hk (endpoint_product hk hl))

/-- The least length appearing in Remark 5.4. The value 0 for the empty
set is harmless because we prove eventual existence of a cover. -/
noncomputable def leastLength (B : ℕ) : ℕ := sInf {k | cover k B}

theorem least_bounds_explicit :
    ∀ᶠ B : ℕ in atTop, cover (leastLength B) B ∧
      B^2 ≤ leastLength B ∧ leastLength B ≤ B^(deg stretch) := by
  filter_upwards [polynomial_cover_explicit] with B h
  obtain ⟨k,_,hu,hc⟩ := h
  have hh : cover (leastLength B) B :=
    Nat.sInf_mem (s := {n | cover n B}) ⟨k,hc⟩
  exact ⟨hh,square_lower hh,(Nat.sInf_le (s := {n | cover n B}) (m := k) hc).trans hu⟩

theorem bnpz_remark_5_4 :
    ∃ C : ℕ, ∀ᶠ B : ℕ in atTop, cover (leastLength B) B ∧
      B^2 ≤ leastLength B ∧ leastLength B ≤ B^C :=
  ⟨deg stretch,least_bounds_explicit⟩

end Weighted
