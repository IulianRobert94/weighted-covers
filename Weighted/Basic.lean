/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Mathlib

/-!
The weight is exactly that of Bui, Naprienko, Pratt and Zaharescu,
arXiv:2605.21221v3, Definition 5.3 (page 13).
-/

namespace Weighted
open Finset

def smooth (T : Finset ℕ) (j : ℕ) : ℕ := ∏ p ∈ T, p ^ j.factorization p

def z (T : Finset ℕ) (j : ℕ) : ℕ := j / smooth T j

def weight (T : Finset ℕ) (a : ℕ → ℕ) (j : ℕ) : ℕ :=
  z T j * ∏ p ∈ T with j % p = a p, p

def legal (k : ℕ) (T : Finset ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ p ∈ T, p.Prime ∧ p ≤ k ∧ k % p < a p ∧ a p < p

def cover (k B : ℕ) : Prop :=
  ∃ (T : Finset ℕ) (a : ℕ → ℕ), T.Nonempty ∧ legal k T a ∧
    ∀ j ∈ Icc 1 k, B ≤ weight T a j

def hit (T : Finset ℕ) (a : ℕ → ℕ) (j : ℕ) : Prop :=
  ∃ p ∈ T, j % p = a p

def low (T : Finset ℕ) (B k : ℕ) : Finset ℕ :=
  (Icc 1 k).filter (fun j => z T j < B)

variable {T U : Finset ℕ} {a : ℕ → ℕ} {p j k B : ℕ}

theorem smooth_dvd (T : Finset ℕ) {j : ℕ} (hj : 0 < j) : smooth T j ∣ j := by
  let S := T ∩ j.primeFactors
  have he : smooth T j = ∏ p ∈ S, p ^ j.factorization p := by
    refine (prod_subset (s₁ := S) (s₂ := T) (f := fun p => p ^ j.factorization p)
      inter_subset_left ?_).symm
    intro x h hx
    have hz : j.factorization x = 0 := by
      by_contra ht
      exact hx (mem_inter.mpr ⟨h, Finsupp.mem_support_iff.mpr ht⟩)
    simp [hz]
  rw [he]
  exact (prod_dvd_prod_of_subset S j.primeFactors
    (fun p => p ^ j.factorization p) inter_subset_right).trans
      (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hj.ne').symm)

theorem z_pos (T : Finset ℕ) (hj : 0 < j) : 0 < z T j := by
  have he : z T j * smooth T j = j := Nat.div_mul_cancel (smooth_dvd T hj)
  exact Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at he; omega)

/-- A retained prime contributes its full first factor. -/
theorem z_reserve (hj : 0 < j) (ht : ∀ r ∈ T, r.Prime) (hp : p.Prime)
    (hn : p ∉ T) (hd : p ∣ j) : p ≤ z T j := by
  have hc : p.Coprime (smooth T j) := by
    refine Nat.Coprime.prod_right (fun r hr => ?_)
    have hne : p ≠ r := fun e => hn (e ▸ hr)
    exact (hp.coprime_iff_not_dvd.mpr
      (mt (Nat.prime_dvd_prime_iff_eq hp (ht r hr)).mp hne)).pow_right _
  apply Nat.le_of_dvd (z_pos T hj)
  apply hc.dvd_of_dvd_mul_right
  rw [z, Nat.div_mul_cancel (smooth_dvd T hj)]
  exact hd

theorem z_peel (hp : p.Prime) (hm : p ∈ T) (hj : 0 < j) :
    z T (p*j) = z T j := by
  have he : smooth T (p*j) = p * smooth T j := by
    have h1 : smooth T p = p := by
      unfold smooth
      rw [prod_eq_single_of_mem p hm]
      · simp [hp.factorization]
      · intro r _ hne
        simp [hp.factorization, hne]
    unfold smooth at *
    simp_rw [Nat.factorization_mul hp.ne_zero hj.ne', Finsupp.add_apply,
      pow_add, prod_mul_distrib]
    rw [h1]
  unfold z
  rw [he, Nat.mul_div_mul_left _ _ hp.pos]

theorem z_extend (hu : ∀ p ∈ U, ¬p ∣ j) : z (T ∪ U) j = z T j := by
  have he : smooth T j = smooth (T ∪ U) j := by
    refine prod_subset subset_union_left (fun p hp hn => ?_)
    have h := hu p ((mem_union.mp hp).resolve_left hn)
    simp [Nat.factorization_eq_zero_of_not_dvd h]
  unfold z
  rw [he]

theorem z_untouched (ht : ∀ p ∈ T, ¬p ∣ j) : z T j = j := by
  rw [show T = (∅ : Finset ℕ) ∪ T by simp, z_extend ht]
  simp [z, smooth]

theorem weight_ge (hp : ∀ p ∈ T, p.Prime ∧ B ≤ p) (hj : 0 < j)
    (h : B ≤ z T j ∨ hit T a j) : B ≤ weight T a j := by
  have hw : 0 < weight T a j := Nat.mul_pos (z_pos T hj)
    (prod_pos fun p hmem => (hp p (mem_filter.mp hmem).1).1.pos)
  rcases h with hz | ⟨p,hp',he⟩
  · exact hz.trans (Nat.le_of_dvd hw (dvd_mul_right _ _))
  · exact (hp p hp').2.trans (Nat.le_of_dvd hw
      (dvd_mul_of_dvd_right (dvd_prod_of_mem id (mem_filter.mpr ⟨hp',he⟩)) _))

end Weighted
