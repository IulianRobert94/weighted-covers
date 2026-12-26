/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Weighted.First

namespace Weighted
open Finset

/-- This is the complete discrete input to the weighted construction.
P is the initial interval of primes, S the set of possible reserves, U
the middle primes and Q the top interval restricted to the auxiliary class. -/
structure RecordInput (k B : ℕ) where
  D : ℕ
  M : ℕ
  L : ℕ
  R : ℕ
  m : ℕ
  n : ℕ
  P : Finset ℕ
  S : Finset ℕ
  U : Finset ℕ
  Q : Finset ℕ
  aux : ℕ
  tag : ℕ
  ordered : 1 ≤ B ∧ B ≤ D ∧ D ≤ L ∧ L ≤ R ∧ D ≤ M ∧ M ≤ R
  pow : k < L^(m+1)
  powU : k < R^(n+1)
  first : ∀ p ∈ P, p.Prime ∧ L ≤ p ∧ p < R ∧ 2*p ≤ k
  reserves : ∀ s ∈ S, s.Prime ∧ B ≤ s ∧ s < L
  record : ∀ j, 1 ≤ j → j < B → j ≤ ∑ i ∈ range j, quota k P S i
  auxiliary : aux ∈ P ∧ D ≤ k % aux ∧ k % aux < tag ∧ tag < aux
  middle : ∀ p ∈ U, p.Prime ∧ R ≤ p ∧ 2*p ≤ k ∧ k % p < D ∧
    ∃ s ∈ S, s ∣ k - k % p
  last : ∀ p ∈ Q, p.Prime ∧ k < 2*p ∧ p ≤ k ∧ k < p+M ∧ B ≤ p ∧ p%aux = tag
  supply_middle : B * (B+1)^m ≤ U.card
  supply_last : B * (B+1)^m * (B * (B+1)^m+1)^n ≤ Q.card

/-- Bui–Naprienko–Pratt–Zaharescu's exact weighted cover follows from
the record inequality, the level and size constraints, and the two supplies. -/
theorem RecordInput.weighted_cover {k B : ℕ} (d : RecordInput k B) : cover k B := by
  obtain ⟨hb,hbd,hdl,hlr,hdm,hmr⟩ := d.ordered
  obtain ⟨hp0,hdp,hpa,hap⟩ := d.auxiliary
  have hp : ∀ p ∈ d.P, p.Prime ∧ p ≤ k ∧ B ≤ p := by
    intro p h
    obtain ⟨h1,h2,_,h3⟩ := d.first p h
    exact ⟨h1, by omega, by omega⟩
  have hdis : Disjoint d.P d.S := by
    apply disjoint_left.mpr
    intro p h h'
    exact (not_le.mpr (d.reserves p h').2.2) (d.first p h).2.1
  obtain ⟨W,a,hw,hc,hl,hh⟩ := start hp d.record (show B-1 < B by omega)
  have haux : d.aux ∉ W := by
    intro h
    have := (fresh_info (hw h)).2
    omega
  let T := insert d.aux W
  let g : ℕ → ℕ := fun p => if p = d.aux then d.tag else a p
  have ht : T ⊆ d.P := by
    refine insert_subset hp0 (fun p h => ?_)
    exact (fresh_info (hw h)).1
  have hcard : T.card = B := by
    unfold T
    rw [card_insert_of_notMem haux, hc]
    omega
  have hg : legal k T g := by
    intro p h
    rcases mem_insert.mp h with rfl | hw'
    · simpa only [g, ite_eq_left rfl] using
        (show d.aux.Prime ∧ d.aux ≤ k ∧ k%d.aux < d.tag ∧ d.tag < d.aux from
          ⟨(hp _ hp0).1,(hp _ hp0).2.1,hpa,hap⟩)
    · have hne : p ≠ d.aux := fun he => haux (he ▸ hw')
      simpa only [g, ite_eq_right hne] using hl p hw'
  have hini : ∀ p ∈ T, d.L ≤ p ∧ p < d.R ∧ 2*p ≤ k ∧
      (k%p < d.D → reserve k B T p) := by
    intro p h
    obtain ⟨_,h1,h2,h3⟩ := d.first p (ht h)
    refine ⟨h1,h2,h3,?_⟩
    intro h4
    have hne : p ≠ d.aux := fun he => by rw [he] at h4; omega
    obtain ⟨r,hr,hout,he⟩ := fresh_keeps (hw ((mem_insert.mp h).resolve_left hne)) hdis
    have hprime : r.Prime ∧ B ≤ r := by
      rcases mem_union.mp hr with hr | hr
      · exact ⟨(hp _ hr).1, (hp _ hr).2.2⟩
      · exact ⟨(d.reserves _ hr).1, (d.reserves _ hr).2.1⟩
    refine ⟨r,hprime.1,hprime.2,?_,?_⟩
    · intro hr'
      rcases mem_insert.mp hr' with rfl | hr'
      · omega
      · exact hout (hw hr')
    · rw [← he]
      exact Nat.dvd_sub_mod k
  have hsmall : ∀ j, 1 ≤ j → j < B → hit T g j := by
    intro j hj hj'
    obtain ⟨r,hr,he⟩ := hh j hj (by omega)
    have hne : r ≠ d.aux := fun e => haux (e ▸ hr)
    exact ⟨r, mem_insert_of_mem hr, by simpa only [g, ite_eq_right hne] using he⟩
  have hmid : ∀ p ∈ d.U, p.Prime ∧ d.R ≤ p ∧ 2*p ≤ k ∧ k%p < d.D ∧
      reserve k B (T ∪ d.U) p := by
    intro p h
    obtain ⟨h1,h2,h3,h4,r,hr,hdiv⟩ := d.middle p h
    obtain ⟨hr',hbr,hrl⟩ := d.reserves r hr
    refine ⟨h1,h2,h3,h4,r,hr',hbr,?_,hdiv⟩
    intro hrm
    rcases mem_union.mp hrm with hrm | hrm
    · exact disjoint_left.mp hdis (ht hrm) hr
    · have := (d.middle r hrm).2.1
      omega
  have hend : ∀ p ∈ d.Q, p.Prime ∧ k < 2*p ∧ p ≤ k ∧ k < p+d.M ∧ B ≤ p ∧
      hit T g p := by
    intro p h
    obtain ⟨h1,h2,h3,h4,h5,he⟩ := d.last p h
    exact ⟨h1,h2,h3,h4,h5,d.aux,mem_insert_self _ _,by simp [g, he]⟩
  exact Supply.weighted_cover
    ⟨d.D,d.M,d.L,d.R,d.m,d.n,T,g,d.U,d.Q,⟨hbd,hdl,hdm,hmr⟩,
      d.pow,d.powU,⟨d.aux,mem_insert_self _ _⟩,hg,hini,hsmall,hmid,hend,
      by rw [hcard]; exact d.supply_middle,by rw [hcard]; exact d.supply_last⟩

#print axioms RecordInput.weighted_cover

end Weighted
