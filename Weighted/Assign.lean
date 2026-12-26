/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Weighted.Basic

namespace Weighted
open Finset

variable {T U E : Finset ℕ} {a b : ℕ → ℕ} {j k B : ℕ}

noncomputable def bad (T : Finset ℕ) (a : ℕ → ℕ) (B k : ℕ) : Finset ℕ := by
  classical
  exact (low T B k).filter (fun j => ¬hit T a j)

theorem mem_bad : j ∈ bad T a B k ↔
    (1 ≤ j ∧ j ≤ k) ∧ z T j < B ∧ ¬ hit T a j := by
  classical
  simp only [bad, low, mem_filter, mem_Icc, and_assoc]

theorem bad_card (T : Finset ℕ) (a : ℕ → ℕ) (B k : ℕ) :
    (bad T a B k).card ≤ (low T B k).card := by
  classical
  exact card_filter_le _ _

def join (T : Finset ℕ) (a b : ℕ → ℕ) : ℕ → ℕ := fun p => if p ∈ T then a p else b p

theorem hit_left (h : hit T a j) (U : Finset ℕ) (b : ℕ → ℕ) :
    hit (T ∪ U) (join T a b) j := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨p, mem_union_left _ hp, by simp only [join, ite_eq_left hp, e]⟩

theorem hit_right (hd : Disjoint T U) (a : ℕ → ℕ) (h : hit U b j) :
    hit (T ∪ U) (join T a b) j := by
  obtain ⟨p,hp,e⟩ := h
  have hn : p ∉ T := fun h' => disjoint_left.mp hd h' hp
  exact ⟨p, mem_union_right _ hp, by simp only [join, ite_eq_right hn, e]⟩

theorem legal_join (ht : legal k T a) (hu : legal k U b) :
    legal k (T ∪ U) (join T a b) := by
  intro p hp
  by_cases h : p ∈ T
  · simpa only [join, ite_eq_left h] using ht p h
  · simpa only [join, ite_eq_right h] using hu p ((mem_union.mp hp).resolve_left h)

theorem inherit_bad (hn : j ∈ bad (T ∪ U) (join T a b) B k)
    (hu : ∀ p ∈ U, ¬p ∣ j) : j ∈ bad T a B k := by
  obtain ⟨hj,hz,hh⟩ := mem_bad.mp hn
  rw [z_extend hu] at hz
  exact mem_bad.mpr ⟨hj,hz, fun e => hh (hit_left e U b)⟩

/-- Assign a distinct new prime to every target in E. Only chosen primes
are moved, so later deficiency counts can use the size of E. -/
theorem allot (h : E.card ≤ U.card)
    (hu : ∀ p ∈ U, p.Prime ∧ p ≤ k)
    (he : ∀ j ∈ E, ∀ p ∈ U, k % p < j % p) :
    ∃ (V : Finset ℕ) (g : ℕ → ℕ), V ⊆ U ∧ V.card = E.card ∧
      legal k V g ∧ ∀ j ∈ E, hit V g j := by
  induction E using Finset.induction_on with
  | empty => exact ⟨∅, id, by simp [legal]⟩
  | @insert j E hj ih =>
    rw [card_insert_of_notMem hj] at h
    obtain ⟨V,g,hv,hc,hl,hh⟩ := ih (by omega)
      (fun i hi => he i (mem_insert_of_mem hi))
    obtain ⟨p,hp,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show V.card < U.card by omega)
    let g' : ℕ → ℕ := fun r => if r = p then j % p else g r
    refine ⟨insert p V, g', insert_subset hp hv, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hn, card_insert_of_notMem hj, hc]
    · intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · obtain ⟨hr',hrk⟩ := hu r hp
        simp only [g', ite_eq_left rfl]
        exact ⟨hr', hrk, he j (mem_insert_self _ _) r hp, Nat.mod_lt _ hr'.pos⟩
      · have hne : r ≠ p := fun e => hn (e ▸ hr)
        simpa only [g', ite_eq_right hne] using hl r hr
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact ⟨p, mem_insert_self _ _, by simp [g']⟩
      · obtain ⟨r,hr,e⟩ := hh i hi
        have hne : r ≠ p := fun et => hn (et ▸ hr)
        exact ⟨r, mem_insert_of_mem hr, by simpa only [g', ite_eq_right hne] using e⟩

end Weighted
