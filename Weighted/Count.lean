/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Weighted.Basic

namespace Weighted
open Finset

variable {T U S : Finset ℕ} {m L B j k : ℕ}

private def grow (S T : Finset ℕ) : Finset ℕ :=
  (S ×ˢ insert 1 T).image (fun x => x.2 * x.1)

private lemma grow_card (S T : Finset ℕ) :
    (grow S T).card ≤ S.card * (T.card + 1) := by
  refine card_image_le.trans ?_
  rw [card_product]
  exact Nat.mul_le_mul_left _ (card_insert_le _ _)

private lemma keep (h : j ∈ S) : j ∈ grow S T := by
  exact mem_image.mpr ⟨(j, 1), mem_product.mpr ⟨h, mem_insert_self _ _⟩, one_mul j⟩

private lemma add_factor {p : ℕ} (h : j ∈ S) (hp : p ∈ T) : p*j ∈ grow S T :=
  mem_image.mpr ⟨(j,p), mem_product.mpr ⟨h, mem_insert_of_mem hp⟩, rfl⟩

private def pool (T : Finset ℕ) (B : ℕ) : ℕ → Finset ℕ
  | 0 => range B
  | m + 1 => grow (pool T B m) T

private lemma pool_card (T : Finset ℕ) (B m : ℕ) :
    (pool T B m).card ≤ B * (T.card + 1)^m := by
  induction m with
  | zero => simp [pool]
  | succ m ih =>
    rw [pool, pow_succ, ← Nat.mul_assoc]
    exact (grow_card _ _).trans (Nat.mul_le_mul_right _ ih)

private lemma pool_small (T : Finset ℕ) (m : ℕ) (h : j < B) : j ∈ pool T B m := by
  induction m with
  | zero => exact mem_range.mpr h
  | succ _ ih => exact keep ih

private lemma in_pool (ht : ∀ p ∈ T, p.Prime ∧ L ≤ p) (hj : 0 < j)
    (hj' : j < L^(m+1)) (h : z T j < B) : j ∈ pool T B m := by
  induction m generalizing j with
  | zero =>
    rw [pow_one] at hj'
    have hno : ∀ p ∈ T, ¬p ∣ j := fun p hp hd =>
      (Nat.not_le.mpr hj') ((ht p hp).2.trans (Nat.le_of_dvd hj hd))
    rw [z_untouched hno] at h
    exact pool_small T _ h
  | succ m ih =>
    by_cases hc : ∃ p ∈ T, p ∣ j
    · obtain ⟨p,hp,x,rfl⟩ := hc
      obtain ⟨hp',hl⟩ := ht p hp
      have hx : 0 < x := Nat.pos_of_ne_zero (fun e => by simp [e] at hj)
      rw [z_peel hp' hp hx] at h
      rw [pow_succ'] at hj'
      have hl' : x < L^(m+1) :=
        Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_right x hl).trans_lt hj')
      rw [pool]
      exact add_factor (ih hx hl' h) hp
    · push Not at hc
      rw [z_untouched hc] at h
      exact pool_small T _ h

/-- Counting products with at most m prime factors from T. -/
theorem low_card (ht : ∀ p ∈ T, p.Prime ∧ L ≤ p) (hs : k < L^(m+1)) (B : ℕ) :
    (low T B k).card ≤ B * (T.card + 1)^m := by
  refine (card_le_card ?_).trans (pool_card T B m)
  intro j hj
  obtain ⟨h,hz⟩ := mem_filter.mp hj
  obtain ⟨hj1,hjk⟩ := mem_Icc.mp h
  exact in_pool ht hj1 (hjk.trans_lt hs) hz


private def extendPool (U S : Finset ℕ) : ℕ → Finset ℕ
  | 0 => S
  | n+1 => grow (extendPool U S n) U

private lemma extendPool_card (U S : Finset ℕ) (n : ℕ) :
    (extendPool U S n).card ≤ S.card * (U.card + 1)^n := by
  induction n with
  | zero => simp [extendPool]
  | succ n ih =>
    rw [extendPool, pow_succ, ← Nat.mul_assoc]
    exact (grow_card _ _).trans (Nat.mul_le_mul_right _ ih)

private lemma extendPool_keep (U : Finset ℕ) (n : ℕ) (h : j ∈ S) :
    j ∈ extendPool U S n := by
  induction n with
  | zero => exact h
  | succ n ih => exact keep ih

private lemma in_extendPool {R n : ℕ}
    (ht : ∀ p ∈ T, p.Prime ∧ L ≤ p) (hu : ∀ p ∈ U, p.Prime ∧ R ≤ p)
    (hj : 0 < j) (hs : j < L^(m+1)) (hr : j < R^(n+1)) (hz : z (T ∪ U) j < B) :
    j ∈ extendPool U (pool T B m) n := by
  induction n generalizing j with
  | zero =>
    rw [pow_one] at hr
    have hno : ∀ p ∈ U, ¬p ∣ j := fun p hp hd =>
      (Nat.not_le.mpr hr) ((hu p hp).2.trans (Nat.le_of_dvd hj hd))
    rw [z_extend hno] at hz
    exact in_pool ht hj hs hz
  | succ n ih =>
    by_cases hc : ∃ p ∈ U, p ∣ j
    · obtain ⟨p,hp,x,rfl⟩ := hc
      obtain ⟨hp',hl⟩ := hu p hp
      have hx : 0 < x := Nat.pos_of_ne_zero (fun e => by simp [e] at hj)
      rw [z_peel hp' (mem_union_right T hp) hx] at hz
      rw [pow_succ'] at hr
      have hxr := Nat.lt_of_mul_lt_mul_left ((Nat.mul_le_mul_right x hl).trans_lt hr)
      have hxs := (Nat.le_mul_of_pos_left x hp'.pos).trans_lt hs
      exact add_factor (ih hx hxs hxr hz) hp
    · push Not at hc
      rw [z_extend hc] at hz
      exact extendPool_keep _ _ (in_pool ht hj hs hz)

/-- An additional set U contributes at most n more factors with multiplicity. -/
theorem low_card_extra {R n : ℕ} (ht : ∀ p ∈ T, p.Prime ∧ L ≤ p)
    (hs : k < L^(m+1)) (hu : ∀ p ∈ U, p.Prime ∧ R ≤ p)
    (hr : k < R^(n+1)) (B : ℕ) :
    (low (T ∪ U) B k).card ≤ B * (T.card + 1)^m * (U.card + 1)^n := by
  refine (card_le_card ?_).trans ((extendPool_card U (pool T B m) n).trans
    (Nat.mul_le_mul_right _ (pool_card _ _ _)))
  intro j hj
  obtain ⟨h,hz⟩ := mem_filter.mp hj
  obtain ⟨hj1,hjk⟩ := mem_Icc.mp h
  exact in_extendPool ht hu hj1 (hjk.trans_lt hs) (hjk.trans_lt hr) hz

end Weighted
