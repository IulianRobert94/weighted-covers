/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Weighted.Numbers

namespace Weighted
open Finset

open Filter

set_option maxHeartbeats 1300000 in
/-- All numerical conditions are satisfied on an explicit sequence of scales.
The two primes supplied by Bertrand have different roles. -/
private theorem polynomial_at {B F : ℕ} (hF : F = stretch) (hf : 0 < F)
    (hb : 32 ≤ B) (hm : 27*F ≤ B) (hpow : B^(deg F) ≤ 2^B) :
    ∃ k, B ≤ k ∧ k ≤ B^(deg F) ∧ cover k B := by
  let m := 27*F
  let W := B^(2*m+100)
  let L := W^2
  let Y := L^F
  let J := Y^3
  let P := B^4*J
  let u := 2*B^2
  let M := 4*P^2
  let R := P^3
  let X := P^9
  let N := 4*B^2*X
  have hb0 : 0 < B := by omega
  have hp0 : 0 < P := by unfold P J Y L W; positivity
  obtain ⟨p,hp,hpp,hpu⟩ := Nat.exists_prime_lt_and_le_two_mul P hp0.ne'
  obtain ⟨s,hs,hbs,hsu⟩ := Nat.exists_prime_lt_and_le_two_mul B hb0.ne'
  obtain ⟨hw,hmiddle,hcap⟩ := cap_bounds (m := m) hb (rfl : W = B^(2*m+100))
  have hw0 : 0 < W := by unfold W; positivity
  have hL0 : 0 < L := by unfold L; positivity
  have hly : L ≤ Y := Nat.le_self_pow hf.ne' L
  have hyj : Y ≤ J := Nat.le_self_pow (by decide : 3 ≠ 0) Y
  have hlj := hly.trans hyj
  have hj0 := hL0.trans_le hlj
  have hbj : 2*J < P := by
    exact Nat.mul_lt_mul_of_pos_right (show 2 < B^4 from
      lt_of_lt_of_le (by decide : 2 < 32^4) (Nat.pow_le_pow_left hb 4)) hj0
  have hjp : J ≤ P := by omega
  have hwp : W ≤ P :=
    (Nat.le_self_pow (by decide : 2 ≠ 0) W).trans (hlj.trans hjp)
  have hbl : B^2 ≤ L :=
    (Nat.pow_le_pow_right hb0 (by decide : 2 ≤ 100)).trans
      (hw.trans (Nat.le_self_pow (by decide : 2 ≠ 0) W))
  have hsw : 2*B < W := by
    have := (Nat.pow_le_pow_right hb0 (by decide : 2 ≤ 100)).trans hw
    nlinarith
  have hwL : W ≤ L := Nat.le_self_pow (by decide : 2 ≠ 0) W
  have hsL : s*W ≤ L := by
    unfold L
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  have hP : 4*B^2 ≤ P := by
    have h := Nat.pow_le_pow_left hb 2
    exact (show 4*B^2 ≤ B^4 by nlinarith [Nat.mul_le_mul_right (B^2) h]).trans
      (Nat.le_mul_of_pos_right _ hj0)
  have hpR : p < R := by
    have hP2 : 2 < P^2 := by nlinarith
    exact hpu.trans_lt (by
      change 2*P < P^3
      rw [show P^3 = P^2*P by ring]
      exact Nat.mul_lt_mul_of_pos_right hP2 hp0)
  have hPM : p*(P+1) ≤ M := by
    calc
      _ ≤ (2*P)*(2*P) := Nat.mul_le_mul hpu (by omega)
      _ = _ := by unfold M; ring
  have hMR : M ≤ R := by
    change 4*P^2 ≤ P^3
    rw [show P^3 = P*P^2 by ring]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have hLM : L ≤ M := by
    exact hlj.trans (hjp.trans (hpp.le.trans ((Nat.le_mul_of_pos_right p (Nat.succ_pos P)).trans hPM)))
  have hJ : W^6 ≤ J := by
    rw [show W^6 = (W^2)^3 by ring]
    exact Nat.pow_le_pow_left hly 3
  have hmass : 2*m*B ≤ J := by
    have hm' : m ≤ B := hm
    have h := Nat.pow_le_pow_left hb 2
    have hh := Nat.mul_le_mul_right (B^2) h
    have hi : B^4 ≤ L :=
      (Nat.pow_le_pow_right hb0 (by decide : 4 ≤ 100)).trans (hw.trans hwL)
    have h2 := Nat.mul_le_mul_right B (Nat.mul_le_mul_left 2 hm')
    exact (show 2*m*B ≤ B^4 by nlinarith only [h2,hh,Nat.zero_le (B^2)]).trans (hi.trans hlj)
  obtain ⟨hz1,hz2,hz3,hz4,hz5⟩ := zone hb hP hwp
  obtain ⟨hN,hN'⟩ := sizes (B := B) (F := F) (W := W) (m := m) (L := L)
    (J := J) (P := P) hb rfl rfl rfl rfl rfl
  have hprim : u*X ≤ 2^B := by
    have hux : u*X ≤ N := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4))
    exact hux.trans (hN'.trans hpow)
  have hpx : p ≤ 2*X :=
    hpu.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 9 ≠ 0) P))
  have hres : (N+p)*(2*J)*2 ≤ p*X := top_trim hb hpp.le hpx
  have hgap := pair_gap hb (show m ≤ B from hm) hw hJ (rfl : P = B^4*J)
    hpu hsu hcap (show 0 < X by unfold X; positivity)
  have hdiv : L^stretch ∣ J := by
    rw [← hF]
    exact dvd_pow_self Y (by decide : 3 ≠ 0)
  have hord : L^stretch ≤ P := by rw [← hF]; exact hyj.trans hjp
  let d : Regime B := {
    L := L, J := J, P := P, p := p, s := s, W := W, M := M, R := R,
    u := u, X := X, N := N, m := m,
    hb := by omega
    hp := hp
    hs := hs
    hW := hw0
    hL := by omega
    hD := hsL
    haux := ⟨by omega,hpR⟩
    hsmall := ⟨hbs.le,by omega⟩
    horder := ⟨hord,hpp,by omega,hlj⟩
    hdiv := hdiv
    hmass := hmass
    hspan := ⟨hPM,hLM,hMR⟩
    hmul := rfl
    hzone := ⟨hz1,hz2,hz3⟩
    hpow := ⟨hN,hz4⟩
    hvariance := hz5
    hprim := hprim
    hres := hres
    hmid := hmiddle
    hgap := hgap }
  obtain ⟨k,hk,hkn,hcover⟩ := d.finish
  exact ⟨k,hk,hkn.le.trans hN',hcover⟩

private theorem eventually_pow (c : ℕ) : ∀ᶠ B : ℕ in atTop, B^c ≤ 2^B := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt c (by norm_num : (1:ℝ) < 2)
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with b hb
  have he : (b:ℝ)^c < (2:ℝ)^b := (div_lt_one (by positivity)).mp hb
  exact_mod_cast he.le

/-- The polynomial upper bound asked about in BNPZ, Remark 5.4. -/
theorem polynomial_cover_explicit :
    ∀ᶠ B : ℕ in atTop, ∃ k, B ≤ k ∧ k ≤ B^(deg stretch) ∧ cover k B := by
  filter_upwards [eventually_ge_atTop 32,eventually_ge_atTop (27*stretch),
    eventually_pow (deg stretch)] with B hb hm hc
  exact polynomial_at rfl (by unfold stretch; positivity) hb hm hc

theorem polynomial_cover :
    ∃ C : ℕ, ∀ᶠ B : ℕ in atTop, ∃ k, B ≤ k ∧ k ≤ B^C ∧ cover k B :=
  ⟨deg stretch, polynomial_cover_explicit⟩

#print axioms polynomial_cover_explicit
#print axioms polynomial_cover

end Weighted
