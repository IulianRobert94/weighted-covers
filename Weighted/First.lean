/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Weighted.Kernel

namespace Weighted
open Finset

variable {P S : Finset ℕ} {k i j n p B : ℕ}

def group (k : ℕ) (P : Finset ℕ) (i : ℕ) : Finset ℕ :=
  P.filter (fun p => k % p = i)

/-- The number left after reserving a prime from S, or from P if S is empty here. -/
def quota (k : ℕ) (P S : Finset ℕ) (i : ℕ) : ℕ :=
  (group k P i).card - (if (group k S i).Nonempty then 0 else 1)

def allowed (k : ℕ) (P S : Finset ℕ) (i : ℕ) : Finset ℕ :=
  if (group k S i).Nonempty then group k P i
  else if h : (group k P i).Nonempty then (group k P i).erase ((group k P i).min' h)
  else ∅

def fresh (k : ℕ) (P S : Finset ℕ) (j : ℕ) : Finset ℕ :=
  (range j).biUnion (allowed k P S)

theorem mem_group : p ∈ group k P i ↔ p ∈ P ∧ k % p = i := mem_filter

theorem allowed_group : allowed k P S i ⊆ group k P i := by
  unfold allowed
  split
  · exact Subset.refl _
  · split
    · exact erase_subset _ _
    · exact empty_subset _

theorem allowed_card (k : ℕ) (P S : Finset ℕ) (i : ℕ) :
    (allowed k P S i).card = quota k P S i := by
  unfold allowed quota
  by_cases hs : (group k S i).Nonempty
  · simp [hs]
  · by_cases hp : (group k P i).Nonempty
    · simp [hs, hp, card_erase_of_mem, min'_mem]
    · simp [hs, not_nonempty_iff_eq_empty.mp hp]

theorem fresh_card (k : ℕ) (P S : Finset ℕ) (j : ℕ) :
    (fresh k P S j).card = ∑ i ∈ range j, quota k P S i := by
  have hd : (↑(range j) : Set ℕ).PairwiseDisjoint (allowed k P S) := by
    intro x _ y _ hxy
    apply disjoint_left.mpr
    intro p hp hq
    have hx := (mem_group.mp (allowed_group hp)).2
    have hy := (mem_group.mp (allowed_group hq)).2
    exact hxy (hx.symm.trans hy)
  rw [fresh, card_biUnion hd]
  exact sum_congr rfl fun i _ => allowed_card _ _ _ _

theorem fresh_mono (h : i ≤ j) : fresh k P S i ⊆ fresh k P S j :=
  biUnion_subset_biUnion_of_subset_left _ (range_mono h)

theorem fresh_info (h : p ∈ fresh k P S j) : p ∈ P ∧ k%p < j := by
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp h
  obtain ⟨hP,he⟩ := mem_group.mp (allowed_group hp)
  exact ⟨hP, he.trans_lt (mem_range.mp hi)⟩

theorem fresh_keeps (h : p ∈ fresh k P S j) (hd : Disjoint P S) :
    ∃ r ∈ P ∪ S, r ∉ fresh k P S j ∧ k%r = k%p := by
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp h
  obtain ⟨hP,he⟩ := mem_group.mp (allowed_group hp)
  by_cases hs : (group k S i).Nonempty
  · obtain ⟨r,hr⟩ := hs
    obtain ⟨hrs,hrk⟩ := mem_group.mp hr
    exact ⟨r, mem_union_right _ hrs, fun hh => disjoint_left.mp hd (fresh_info hh).1 hrs,
      hrk.trans he.symm⟩
  · have hne : (group k P i).Nonempty := ⟨p,allowed_group hp⟩
    let r := (group k P i).min' hne
    obtain ⟨hrp,hrk⟩ := mem_group.mp (min'_mem _ hne)
    refine ⟨r, mem_union_left _ hrp, ?_, hrk.trans he.symm⟩
    intro hr
    obtain ⟨i',hi',hr'⟩ := mem_biUnion.mp hr
    have heq : i' = i := (mem_group.mp (allowed_group hr')).2.symm.trans hrk
    subst i'
    simp [allowed, hs, hne, r] at hr'

/-- The record inequality is precisely the Hall-type condition for assigning
the small positions. The prime sets are nested, so ordinary induction suffices. -/
theorem start (hP : ∀ p ∈ P, p.Prime ∧ p ≤ k ∧ B ≤ p)
    (hrec : ∀ j, 1 ≤ j → j < B → j ≤ ∑ i ∈ range j, quota k P S i)
    (hn : n < B) :
    ∃ (T : Finset ℕ) (a : ℕ → ℕ), T ⊆ fresh k P S n ∧ T.card = n ∧
      legal k T a ∧ ∀ j, 1 ≤ j → j ≤ n → hit T a j := by
  induction n with
  | zero =>
    refine ⟨∅, id, empty_subset _, rfl, by simp [legal], ?_⟩
    intro j hj hj0
    omega
  | succ n ih =>
    obtain ⟨T,a,ht,hc,hl,hh⟩ := ih (by omega)
    have hlt : T.card < (fresh k P S (n+1)).card := by
      rw [hc, fresh_card]
      exact hrec _ (by omega) hn
    obtain ⟨p,hp,hout⟩ := exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨hp0,hi⟩ := fresh_info hp
    obtain ⟨hp',hpk,hbp⟩ := hP p hp0
    let g : ℕ → ℕ := fun r => if r=p then n+1 else a r
    refine ⟨insert p T, g, insert_subset hp (ht.trans (fresh_mono (by omega))), ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hout, hc]
    · intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · simp only [g, ite_eq_left rfl]
        exact ⟨hp', hpk, hi, by omega⟩
      · have hne : r ≠ p := fun e => hout (e ▸ hr)
        simpa only [g, ite_eq_right hne] using hl r hr
    · intro j hj hjn
      by_cases he : j = n+1
      · exact ⟨p, mem_insert_self _ _, by simp [g, he, Nat.mod_eq_of_lt (by omega : n+1<p)]⟩
      · obtain ⟨r,hr,er⟩ := hh j hj (by omega)
        have hne : r ≠ p := fun e => hout (e ▸ hr)
        exact ⟨r, mem_insert_of_mem hr, by simpa only [g, ite_eq_right hne] using er⟩

end Weighted
