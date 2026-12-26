/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Weighted.Basic

namespace Weighted
open Finset

variable {p q W N : ℕ}

theorem mod_div_inj {x y : ℕ} (hm : x%p = y%p) (hd : x/p = y/p) : x = y := by
  calc
    x = p*(x/p)+x%p := (Nat.div_add_mod _ _).symm
    _ = _ := by rw [hm,hd,Nat.div_add_mod]

theorem class_upper (X : Finset ℕ) (h : ∀ x ∈ X, x < N ∧ x%p < W) :
    p * X.card ≤ (N+p)*W := by
  have hc : X.card ≤ ((range (N/p+1)) ×ˢ range W).card := by
    refine card_le_card_of_injOn (fun x => (x/p,x%p)) ?_ ?_
    · intro x hx
      obtain ⟨hl,hm⟩ := h x hx
      exact mem_product.mpr ⟨mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right hl.le)),mem_range.mpr hm⟩
    · intro x _ y _ he
      exact mod_div_inj (congrArg Prod.snd he) (congrArg Prod.fst he)
  rw [card_product, card_range, card_range] at hc
  refine (Nat.mul_le_mul_left p hc).trans ?_
  rw [← Nat.mul_assoc,Nat.mul_add p,mul_one]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_div_le N p) p)

theorem class_lower (hp : 0 < p) (hw : W ≤ p) (N : ℕ) :
    N*W ≤ p*((range N).filter (fun x => x%p < W)).card + p*W := by
  have hc : ((range (N/p)) ×ˢ range W).card ≤ ((range N).filter
      (fun x => x%p < W)).card := by
    let f : ℕ × ℕ → ℕ := fun x => p*x.1+x.2
    have hm : ∀ x ∈ (range (N/p)) ×ˢ range W, f x%p = x.2 := by
      intro x hx
      have hl := (mem_range.mp (mem_product.mp hx).2).trans_le hw
      simp only [f, Nat.mul_add_mod, Nat.mod_eq_of_lt hl]
    refine card_le_card_of_injOn f ?_ ?_
    · intro x hx
      obtain ⟨hl,hr⟩ := mem_product.mp hx
      have hl' : x.1+1 ≤ N/p := mem_range.mp hl
      have hr' := mem_range.mp hr
      have hu := (Nat.mul_le_mul_left p hl').trans (Nat.mul_div_le N p)
      rw [Nat.mul_add, mul_one] at hu
      refine mem_filter.mpr ⟨mem_range.mpr ?_, (hm x hx).trans_lt hr'⟩
      unfold f
      omega
    · intro x hx y hy he
      have hxy : x.2 = y.2 := by rw [← hm x hx, ← hm y hy, he]
      unfold f at he
      rw [hxy] at he
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel he)) hxy
  rw [card_product, card_range, card_range] at hc
  have h := Nat.mul_le_mul_right W (Nat.lt_mul_div_succ N hp).le
  rw [Nat.mul_add, mul_one, Nat.add_mul, Nat.mul_assoc] at h
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left p hc) _)

theorem pair_upper (hpq : p.Coprime q) (W N : ℕ) :
    (p*q)*((range N).filter (fun x => x%p<W ∧ x%q<W)).card ≤ (N+p*q)*(W*W) := by
  have hc : ((range N).filter (fun x => x%p<W ∧ x%q<W)).card ≤
      ((range (N/(p*q)+1)) ×ˢ (range W ×ˢ range W)).card := by
    refine card_le_card_of_injOn (fun x => (x/(p*q),x%p,x%q)) ?_ ?_
    · intro x hx
      obtain ⟨hl,hm,hn⟩ := mem_filter.mp hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp hl).le)),
        mem_product.mpr ⟨mem_range.mpr hm,mem_range.mpr hn⟩⟩
    · intro x _ y _ he
      have h := Prod.mk.inj he
      have h' := Prod.mk.inj h.2
      exact mod_div_inj ((Nat.modEq_and_modEq_iff_modEq_mul hpq).mp h') h.1
  simp only [card_product, card_range] at hc
  refine (Nat.mul_le_mul_left (p*q) hc).trans ?_
  rw [← Nat.mul_assoc, Nat.mul_add (p*q), mul_one]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_div_le N (p*q)) _)

end Weighted
