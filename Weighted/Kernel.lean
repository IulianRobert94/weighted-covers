/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Weighted.Count
import Weighted.Assign

namespace Weighted
open Finset

/-- The factor left unassigned at k − (k mod p). -/
def reserve (k B : ℕ) (T : Finset ℕ) (p : ℕ) : Prop :=
  ∃ s : ℕ, s.Prime ∧ B ≤ s ∧ s ∉ T ∧ s ∣ k - k % p

/-- Finite hypotheses of the construction. The paper takes M = 3H
and m = 7, n = 1. The bounds on powers replace all real-valued exponents. -/
structure Supply (k B : ℕ) where
  D : ℕ
  M : ℕ
  L : ℕ
  R : ℕ
  m : ℕ
  n : ℕ
  T : Finset ℕ
  a : ℕ → ℕ
  U : Finset ℕ
  Q : Finset ℕ
  ordered : B ≤ D ∧ D ≤ L ∧ D ≤ M ∧ M ≤ R
  pow : k < L^(m+1)
  powU : k < R^(n+1)
  first_ne : T.Nonempty
  admissible : legal k T a
  initial : ∀ p ∈ T, L ≤ p ∧ p < R ∧ 2*p ≤ k ∧ (k % p < D → reserve k B T p)
  small : ∀ j, 1 ≤ j → j < B → hit T a j
  middle : ∀ p ∈ U, p.Prime ∧ R ≤ p ∧ 2*p ≤ k ∧ k % p < D ∧ reserve k B (T ∪ U) p
  last : ∀ p ∈ Q, p.Prime ∧ k < 2*p ∧ p ≤ k ∧ k < p+M ∧ B ≤ p ∧ hit T a p
  supply_middle : B * (T.card+1)^m ≤ U.card
  supply_last : B * (T.card+1)^m * (B * (T.card+1)^m+1)^n ≤ Q.card

variable {k B D j p M : ℕ}

private theorem diff_mod (hjk : j ≤ k) (hd : p ∣ j) (hs : k < j+p) :
    k % p = k - j := by
  calc
    k % p = (j+(k-j)) % p := by rw [Nat.add_sub_of_le hjk]
    _ = k-j := by
      have ht : k-j < p := by omega
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add,
        Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt ht]

private theorem class_middle (h1 : D ≤ j) (h2 : j+D ≤ k)
    (h3 : j < M ∨ k < j+M) (hp : M ≤ p) (hi : k%p < D) : k%p < j%p := by
  rcases h3 with h3 | h3
  · rw [Nat.mod_eq_of_lt (by omega : j < p)]
    omega
  · have hd : k-j < p := by omega
    have hr : k%p = (j%p + (k-j))%p := by
      calc
        k%p = (j+(k-j))%p := by rw [Nat.add_sub_of_le (by omega : j ≤ k)]
        _ = _ := by rw [Nat.add_mod, Nat.mod_eq_of_lt hd]
    have hjp := Nat.mod_lt j (show 0 < p by omega)
    by_cases h : j%p+(k-j) < p
    · rw [Nat.mod_eq_of_lt h] at hr
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : p ≤ j%p+(k-j)),
          Nat.mod_eq_of_lt (by omega : j%p+(k-j)-p < p)] at hr
      omega

private theorem class_last (h1 : M ≤ j) (h2 : j+M ≤ k)
    (ha : k < 2*p) (hb : p ≤ k) (hc : k < p+M) : k%p < j%p := by
  rw [Nat.mod_eq_of_lt (by omega : j < p), Nat.mod_eq_sub_mod hb,
      Nat.mod_eq_of_lt (by omega : k-p < p)]
  omega

namespace Supply

variable (s : Supply k B)

theorem initial_level (h : j ∈ bad s.T s.a B k) : s.D ≤ j ∧ j+s.D ≤ k := by
  obtain ⟨⟨hj,hjk⟩,hz,hn⟩ := mem_bad.mp h
  have hjB : B ≤ j := le_of_not_gt (fun e => hn (s.small j hj e))
  have he : ∃ p ∈ s.T, p ∣ j := by
    by_contra! hno
    rw [z_untouched hno] at hz
    omega
  obtain ⟨p,hp,hd⟩ := he
  obtain ⟨hl,_,_,hres⟩ := s.initial p hp
  have hdp := s.ordered.2.1.trans hl
  refine ⟨hdp.trans (Nat.le_of_dvd hj hd), ?_⟩
  by_contra! hshort
  have hmod := diff_mod hjk hd (by omega)
  obtain ⟨r,hr,hbr,hout,hdiv⟩ := hres (by omega)
  rw [hmod, Nat.sub_sub_self hjk] at hdiv
  exact (not_le.mpr hz) (hbr.trans (z_reserve hj
    (fun q hq => (s.admissible q hq).1) hr hout hdiv))

private noncomputable def edge : Finset ℕ :=
  (bad s.T s.a B k).filter (fun j => j < s.M ∨ k < j+s.M)

private theorem edge_card : s.edge.card ≤ B*(s.T.card+1)^s.m := by
  refine (card_filter_le _ _).trans ((bad_card _ _ _ _).trans (low_card ?_ s.pow _))
  exact fun p hp => ⟨(s.admissible p hp).1, (s.initial p hp).1⟩

private theorem middle_level {V : Finset ℕ} {g : ℕ → ℕ} (hv : V ⊆ s.U)
    (hg : ∀ j ∈ s.edge, hit V g j)
    (h : j ∈ bad (s.T ∪ V) (join s.T s.a g) B k) : s.M ≤ j ∧ j+s.M ≤ k := by
  obtain ⟨⟨hj,hjk⟩,hz,hn⟩ := mem_bad.mp h
  have hd : Disjoint s.T V := by
    apply disjoint_left.mpr
    intro p hp hp'
    exact (Nat.not_le.mpr (s.initial p hp).2.1) (s.middle p (hv hp')).2.1
  by_contra hshort
  by_cases hnew : ∃ p ∈ V, p ∣ j
  · obtain ⟨p,hp,hdiv⟩ := hnew
    obtain ⟨_,hr,_,_,r,hr',hbr,hout,hdiv'⟩ := s.middle p (hv hp)
    have hmp := s.ordered.2.2.2.trans hr
    have hpj := Nat.le_of_dvd hj hdiv
    have hmod := diff_mod hjk hdiv (by omega)
    rw [hmod, Nat.sub_sub_self hjk] at hdiv'
    have hpr : ∀ q ∈ s.T ∪ V, q.Prime := by
      intro q hq
      rcases mem_union.mp hq with hq | hq
      · exact (s.admissible q hq).1
      · exact (s.middle q (hv hq)).1
    have hrout : r ∉ s.T ∪ V := fun hh =>
      hout (union_subset_union (Subset.refl _) hv hh)
    exact (not_le.mpr hz) (hbr.trans (z_reserve hj hpr hr' hrout hdiv'))
  · push Not at hnew
    have he : j ∈ s.edge := mem_filter.mpr ⟨inherit_bad h hnew, by omega⟩
    exact hn (hit_right hd s.a (hg j he))


/-- The finite conclusion. All supplies are explicit hypotheses, with
no analytic premises or external numerical searches hidden in the proof. -/
theorem weighted_cover (s : Supply k B) : cover k B := by
  obtain ⟨hbd,hdl,hdm,hmr⟩ := s.ordered
  have hp0 : ∀ p ∈ s.T, p.Prime ∧ s.L ≤ p := fun p hp =>
    ⟨(s.admissible p hp).1, (s.initial p hp).1⟩
  have hp1 : ∀ p ∈ s.U, p.Prime ∧ p ≤ k := by
    intro p hp
    obtain ⟨ht,_,h2,_⟩ := s.middle p hp
    exact ⟨ht, by omega⟩
  have hx : ∀ j ∈ s.edge, ∀ p ∈ s.U, k%p < j%p := by
    intro j hj p hp
    obtain ⟨hbad,hshort⟩ := mem_filter.mp hj
    obtain ⟨h1,h2⟩ := s.initial_level hbad
    obtain ⟨_,hr,_,hi,_⟩ := s.middle p hp
    exact class_middle h1 h2 hshort (hmr.trans hr) hi
  obtain ⟨V,g,hv,hcard,hl,hg⟩ := allot
    (s.edge_card.trans s.supply_middle) hp1 hx
  let A := s.T ∪ V
  let b := join s.T s.a g
  have hlegal : legal k A b := legal_join s.admissible hl
  have hvp : ∀ p ∈ V, p.Prime ∧ s.R ≤ p := fun p hp =>
    ⟨(s.middle p (hv hp)).1, (s.middle p (hv hp)).2.1⟩
  have hcard' : (bad A b B k).card ≤ s.Q.card := by
    refine (bad_card _ _ _ _).trans ((low_card_extra hp0 s.pow hvp s.powU _).trans ?_)
    rw [hcard]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right s.edge_card 1) _)).trans s.supply_last
  have hpQ : ∀ p ∈ s.Q, p.Prime ∧ p ≤ k := fun p hp =>
    ⟨(s.last p hp).1, (s.last p hp).2.2.1⟩
  have hy : ∀ j ∈ bad A b B k, ∀ p ∈ s.Q, k%p < j%p := by
    intro j hj p hp
    obtain ⟨h1,h2⟩ := s.middle_level hv hg hj
    obtain ⟨_,ha,hb,hc,_⟩ := s.last p hp
    exact class_last h1 h2 ha hb hc
  obtain ⟨W,f,hw,_,hl',hf⟩ := allot hcard' hpQ hy
  have hdis : Disjoint A W := by
    apply disjoint_left.mpr
    intro p hp hp'
    have h2 := (s.last p (hw hp')).2.1
    rcases mem_union.mp hp with hp | hp
    · exact (not_le.mpr h2) (s.initial p hp).2.2.1
    · exact (not_le.mpr h2) (s.middle p (hv hp)).2.2.1
  have hfinal := legal_join hlegal hl'
  have hbig : ∀ p ∈ A ∪ W, p.Prime ∧ B ≤ p := by
    intro p hp
    refine ⟨(hfinal p hp).1, ?_⟩
    rcases mem_union.mp hp with hp | hp
    · rcases mem_union.mp hp with hp | hp
      · exact hbd.trans (hdl.trans (s.initial p hp).1)
      · exact hbd.trans (hdm.trans (hmr.trans (hvp p hp).2))
    · exact (s.last p (hw hp)).2.2.2.2.1
  have hne : (A ∪ W).Nonempty := by
    obtain ⟨p,hp⟩ := s.first_ne
    exact ⟨p, mem_union_left _ (mem_union_left _ hp)⟩
  refine ⟨A ∪ W, join A b f, hne, hfinal, ?_⟩
  intro j hj
  obtain ⟨hj1,hjk⟩ := mem_Icc.mp hj
  apply weight_ge hbig hj1
  by_cases hnew : ∃ p ∈ W, p ∣ j
  · obtain ⟨p,hp,i,hi⟩ := hnew
    obtain ⟨_,h2,_,_,_,hh⟩ := s.last p (hw hp)
    have hi1 : i ≤ 1 := by
      by_contra! h
      have hh' := Nat.mul_le_mul_left p (show 2 ≤ i by omega)
      omega
    have hi' : i = 1 := by
      by_contra h
      have hi0 : i = 0 := by omega
      simp [hi0] at hi
      omega
    have hjp : j = p := by simpa only [hi', mul_one] using hi
    rw [hjp]
    exact Or.inr (hit_left (hit_left hh V g) W f)
  · push Not at hnew
    rw [z_extend hnew]
    by_cases hz : B ≤ z A j
    · exact Or.inl hz
    · by_cases hh : hit A b j
      · exact Or.inr (hit_left hh W f)
      · have hb : j ∈ bad A b B k := mem_bad.mpr ⟨⟨hj1,hjk⟩,by omega,hh⟩
        exact Or.inr (hit_right hdis b (hf j hb))

end Supply

#print axioms Supply.weighted_cover


end Weighted
