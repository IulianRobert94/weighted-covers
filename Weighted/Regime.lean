/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Weighted.Pick
import Weighted.Reduce

namespace Weighted
open Finset

open scoped Classical

/-- At each step of the band argument we raise the preceding endpoint
to its sixteenth power. Twenty-four steps give mean at least three. -/
def stretch : ℕ := 16^24

def cap (B m : ℕ) := B*(B+1)^m
def lastCap (B m : ℕ) := cap B m*(cap B m + 1)^3

/-- Numerical conditions only. The count of large primes in the two bands
will follow from the central binomial coefficient. -/
structure Regime (B : ℕ) where
  L : ℕ
  J : ℕ
  P : ℕ
  p : ℕ
  s : ℕ
  W : ℕ
  M : ℕ
  R : ℕ
  u : ℕ
  X : ℕ
  N : ℕ
  m : ℕ
  hb : 2 ≤ B
  hp : p.Prime
  hs : s.Prime
  hW : 0 < W
  hL : 16 ≤ L
  hD : s*W ≤ L
  haux : L ≤ p ∧ p < R
  hsmall : B ≤ s ∧ s < L
  horder : L^stretch ≤ P ∧ P < p ∧ 2*J ≤ p ∧ L ≤ J
  hdiv : L^stretch ∣ J
  hmass : 2*m*B ≤ J
  hspan : p*(P+1) ≤ M ∧ L ≤ M ∧ M ≤ R
  hmul : u = 2*B^2
  hzone : 2*(u*R) ≤ X ∧ M ≤ X ∧ u*X+M ≤ N
  hpow : N ≤ L^(m+1) ∧ N ≤ R^4
  hvariance : (u*R)*(u*R)*W ≤ N
  hprim : u*X ≤ 2^B
  hres : (N+p)*(2*J)*2 ≤ p*X
  hmid : 2*u*cap B m ≤ W
  hgap : 4*m*(N*(p*lastCap B m)*W+(12+8*u)*N*s*M) < X*(P*J)*W

variable {B : ℕ}

private theorem rich_mono {P Q : Finset ℕ} {k : ℕ} (h : rich P B k)
    (hsub : P ⊆ Q) : rich Q B k := by
  intro j hj hj'
  exact (h j hj hj').trans (sum_le_sum fun i _ =>
    card_le_card (filter_subset_filter _ hsub))

namespace Regime
variable (d : Regime B)

def mids := band d.R (d.u*d.R)
def tops := band d.X (d.u*d.X)
def auxTops := d.tops.filter (fun q => 2*d.J ≤ q%d.p)
def exceptions := excluded d.mids d.s d.W d.N

theorem u_pos : 0 < d.u := by
  have hb := d.hb
  rw [d.hmul]
  positivity

theorem chain : 0 < d.R ∧ d.R ≤ d.u*d.R ∧ d.u*d.R ≤ d.X ∧ d.X < d.N := by
  have h := d.hzone
  have h1 := Nat.le_mul_of_pos_left d.R d.u_pos
  have h2 := Nat.le_mul_of_pos_left d.X d.u_pos
  have h3 := d.hL
  have h4 := d.hspan
  omega

theorem many_mids : d.R ≤ d.mids.card := by
  have he : 2*(B^2*d.R) ≤ 2^B := by
    have hu := (Nat.mul_le_mul_left d.u (d.chain.2.1.trans d.chain.2.2.1)).trans d.hprim
    simpa only [d.hmul,Nat.mul_assoc] using hu
  unfold mids
  rw [d.hmul,Nat.mul_assoc]
  exact band_many d.hb d.chain.1 he

theorem many_tops : d.X ≤ 2*d.auxTops.card := by
  obtain ⟨hr,hr',hrx,_⟩ := d.chain
  have x0 : 0 < d.X := by omega
  have hx : d.X ≤ d.tops.card := by
    have h := d.hprim
    unfold tops
    rw [d.hmul,Nat.mul_assoc] at h ⊢
    exact band_many d.hb x0 h
  have hq : ∀ q ∈ d.tops, q < d.N := by
    intro q hq
    have hh := (mem_band.mp hq).2.2
    have hu := d.hzone.2.2
    have := d.hspan.2.1
    have := d.hL
    omega
  exact hx.trans (top_count hq d.hp.pos
    (d.hres.trans (Nat.mul_le_mul_left d.p hx)))

theorem full_mid : ∀ p ∈ d.mids, p.Prime ∧ d.W ≤ p ∧ p ≤ d.u*d.R := by
  intro r hr
  obtain ⟨h0,h1,h2⟩ := mem_band.mp hr
  have hw := (Nat.le_mul_of_pos_left d.W d.hs.pos).trans d.hD
  have ha := d.haux
  exact ⟨h0,by omega,h2⟩

theorem few_exceptions :
    d.exceptions.card * d.W ≤ (12 + 8*d.u)*d.N*d.s :=
  excluded_count d.full_mid (d.chain.1.trans_le d.many_mids) d.hW
    (Nat.mul_pos d.u_pos d.chain.1) (Nat.mul_le_mul_left d.u d.many_mids)
    d.hvariance d.s

theorem ample_pairs :
    2*d.m*(d.N*(d.p*lastCap B d.m)+d.exceptions.card*d.M) <
      d.auxTops.card*(d.P*d.J) := by
  apply Nat.lt_of_mul_lt_mul_right (a := d.W*2)
  calc
    _ = 4*d.m*(d.N*(d.p*lastCap B d.m)*d.W + (d.exceptions.card*d.W)*d.M) := by ring
    _ ≤ 4*d.m*(d.N*(d.p*lastCap B d.m)*d.W + ((12+8*d.u)*d.N*d.s)*d.M) := by
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ d.few_exceptions) _)
    _ < _ := d.hgap
    _ ≤ (2*d.auxTops.card)*(d.P*d.J)*d.W := by gcongr; exact d.many_tops
    _ = _ := by ring


/-- The arithmetic conditions on the scale parameters alone imply the
existence of a cover. No prime-distribution input remains. -/
theorem finish (d : Regime B) : ∃ k, B ≤ k ∧ k < d.N ∧ cover k B := by
  obtain ⟨hlp,hpr⟩ := d.haux
  obtain ⟨hy,hpp,hjp,hlj⟩ := d.horder
  obtain ⟨hbs,hsl⟩ := d.hsmall
  obtain ⟨hmp,hlm,hmr⟩ := d.hspan
  obtain ⟨htx,hmx,hxn⟩ := d.hzone
  obtain ⟨hr,hrt,hrx,hxn'⟩ := d.chain
  have hb := d.hb
  have hD := d.hD
  have hW := d.hW
  have hq : ∀ q ∈ d.auxTops, q+d.M ≤ d.N ∧ 2*d.J ≤ q%d.p := by
    intro q hq
    obtain ⟨h,hh⟩ := mem_filter.mp hq
    have hu := (mem_band.mp h).2.2
    exact ⟨by omega,hh⟩
  have hcap : 0 < lastCap B d.m := by unfold lastCap cap; positivity
  obtain ⟨k,a,Q,hk,he,hs,ha,ha',hQ,hc,hqq⟩ :=
    pick_endpoint d.hp.pos hjp hmp d.hL d.hdiv d.hmass hq d.hpow.1 hcap d.ample_pairs
  obtain ⟨q,hq'⟩ := card_pos.mp (hcap.trans_le hc)
  have hxk : d.X < k :=
    (mem_band.mp (mem_filter.mp (hQ hq')).1).2.1.trans (hqq q hq').1
  let A := insert d.p (band d.L (d.L^stretch))
  have hap : ∀ p ∈ A, p.Prime ∧ d.L ≤ p ∧ p < d.R ∧ 2*p ≤ k := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨d.hp,hlp,hpr,by omega⟩
    · obtain ⟨hp0,hl,hh⟩ := mem_band.mp hp
      exact ⟨hp0,hl.le,by omega,by omega⟩
  let V := d.mids.filter (fun r => k/d.s%r < d.W)
  have hmid : ∀ p ∈ V, p.Prime ∧ d.R ≤ p ∧ 2*p ≤ k ∧ k % p < d.s*d.W ∧
      ∃ s ∈ ({d.s} : Finset ℕ), s ∣ k - k % p := by
    intro r h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨hrp,hl,hu⟩ := mem_band.mp h1
    obtain ⟨hi,hdiv⟩ := lift_remainder h2 d.hs.pos (le_refl _) (by omega : d.s*d.W ≤ r)
    exact ⟨hrp,hl.le,by omega,hi,d.s,mem_singleton_self _,hdiv⟩
  have hvc : cap B d.m ≤ V.card :=
    nonsparse_count ((Nat.div_le_self k d.s).trans_lt hk) (excluded_clean he d.hs.pos)
      (fun r h => (d.full_mid r h).2.2) (hr.trans_le d.many_mids) d.u_pos
      (Nat.mul_le_mul_left d.u d.many_mids) d.hmid
  have hlast : ∀ p ∈ Q, p.Prime ∧ k < 2*p ∧ p ≤ k ∧ k < p+d.M ∧ B ≤ p ∧
      p%d.p = a := by
    intro p hp
    obtain ⟨h0,h1,h2⟩ := hqq p hp
    obtain ⟨hp0,hl,_⟩ := mem_band.mp (mem_filter.mp (hQ hp)).1
    exact ⟨hp0,by omega,h0.le,h1,by omega,h2⟩
  have hrich : rich A B k := rich_mono hs.1 (subset_insert _ _)
  have hrec := rich_record hrich (by omega : B ≤ k)
    (fun p h => by have := (hap p h).2.1; omega) {d.s}
  have haux : d.p ∈ A ∧ d.s*d.W ≤ k%d.p ∧ k%d.p < a ∧ a < d.p :=
    ⟨mem_insert_self _ _,hD.trans (hlj.trans hs.2.1),ha,ha'⟩
  have hres : ∀ s ∈ ({d.s} : Finset ℕ), s.Prime ∧ B ≤ s ∧ s < d.L := by
    intro s h
    rw [mem_singleton.mp h]
    exact ⟨d.hs,hbs,hsl⟩
  have hbw := hbs.trans (Nat.le_mul_of_pos_right d.s hW)
  exact ⟨k,by omega,hk,RecordInput.weighted_cover
    ⟨d.s*d.W,d.M,d.L,d.R,d.m,3,A,{d.s},V,Q,d.p,a,
      ⟨by omega,hbw,hD,by omega,by omega,hmr⟩,
      hk.trans_le d.hpow.1,hk.trans_le d.hpow.2,hap,hres,hrec,haux,hmid,hlast,hvc,hc⟩⟩

#print axioms finish

end Regime

end Weighted
