/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Weighted.Regime

namespace Weighted
open Finset

/-! Purely numerical estimates for the elementary version of the argument. -/
variable {B m F W J P X p s : ℕ}

theorem cap_bounds (hb : 32 ≤ B) (hW : W = B^(2*m+100)) :
    B^100 ≤ W ∧ 2*(2*B^2)*cap B m ≤ W ∧ lastCap B m ≤ W^4 := by
  have hb0 : 0 < B := by omega
  have h1 : B+1 ≤ B^2 := by nlinarith
  have hc : cap B m ≤ B*(B^2)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
  have he : 2*(2*B^2)*cap B m ≤ W := by
    calc
      _ ≤ (B*B^2)*(B*(B^2)^m) := Nat.mul_le_mul
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)) hc
      _ = B^(2*m+4) := by rw [pow_add, pow_mul]; ring
      _ ≤ W := by rw [hW]; exact Nat.pow_le_pow_right hb0 (by omega)
  have hc1 : cap B m + 1 ≤ W := by
    have hc0 : 0 < cap B m := by unfold cap; positivity
    have hh := Nat.mul_le_mul_right (cap B m) (show 2 ≤ 2*(2*B^2) by nlinarith)
    omega
  refine ⟨?_,he,?_⟩
  · rw [hW]
    exact Nat.pow_le_pow_right hb0 (by omega)
  · unfold lastCap
    rw [show W^4 = W*W^3 by ring]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hc1 _)

private theorem power_lower (hb : 32 ≤ B) (hw : B^100 ≤ W) :
    B^16+B^16 < W := by
  have hb0 : 0 < B := by omega
  have h : B*B^16 ≤ B^100 := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hb0 (by omega)
  have hx := Nat.mul_lt_mul_of_pos_right (show 2 < B by omega)
    (show 0 < B^16 by positivity)
  omega

theorem pair_gap (hb : 32 ≤ B) (hm : m ≤ B) (hw : B^100 ≤ W)
    (hj : W^6 ≤ J) (hp : P = B^4*J) (hp' : p ≤ 2*P) (hs : s ≤ 2*B)
    (hc : lastCap B m ≤ W^4) (hx : 0 < X) :
    4*m*((4*B^2*X)*(p*lastCap B m)*W+(12+8*(2*B^2))*(4*B^2*X)*s*(4*P^2))
       < X*(P*J)*W := by
  have hb0 : 0 < B := by omega
  have hw0 : 0 < W := (show 0 < B^100 by positivity).trans_le hw
  have hj0 : 0 < J := (show 0 < W^6 by positivity).trans_le hj
  have hp0 : 0 < P := by rw [hp]; positivity
  have hfm : 4*m ≤ B^2 := by nlinarith
  have hN : 4*B^2*X ≤ B^3*X := by
    rw [show B^3 = B*B^2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hpp : p ≤ B*P := hp'.trans (Nat.mul_le_mul_right _ (by omega))
  have hss : s ≤ B^2 := by nlinarith
  have hmp : 4*P^2 ≤ B*P^2 := Nat.mul_le_mul_right _ (by omega)
  have hv : 12+8*(2*B^2) ≤ B^4 := by
    have hh := Nat.pow_le_pow_left hb 2
    nlinarith [Nat.mul_le_mul_right (B^2) hh]
  have hwj := (Nat.pow_le_pow_right hw0 (by decide : 5 ≤ 6)).trans hj
  calc
    _ ≤ B^2*((B^3*X)*((B*P)*W^4)*W+B^4*(B^3*X)*B^2*(B*P^2)) := by
      exact Nat.mul_le_mul hfm (Nat.add_le_add
        (Nat.mul_le_mul_right W (Nat.mul_le_mul hN (Nat.mul_le_mul hpp hc)))
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hv hN) hss) hmp))
    _ = B^6*(X*P)*W^5 + B^12*(X*P)*P := by ring
    _ ≤ B^16*(X*P)*J + B^12*(X*P)*P :=
      Nat.add_le_add_right
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hb0 (by decide))) hwj) _
    _ = X*(P*J)*(B^16+B^16) := by rw [hp]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (power_lower hb hw) (by positivity)

theorem top_trim (hb : 32 ≤ B) (hp : B^4*J ≤ p) (hpx : p ≤ 2*X) :
    (4*B^2*X+p)*(2*J)*2 ≤ p*X := by
  have hf : (4*B^2+2)*4 ≤ B^4 := by
    have hh := Nat.pow_le_pow_left hb 2
    nlinarith [Nat.mul_le_mul_right (B^2) hh]
  calc
    _ ≤ (4*B^2*X+2*X)*(2*J)*2 := by gcongr
    _ = ((4*B^2+2)*4)*J*X := by ring
    _ ≤ B^4*J*X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf)
    _ ≤ _ := Nat.mul_le_mul_right _ hp


def deg (F : ℕ) := 40+54*F*(2*(27*F)+100)

theorem sizes {L : ℕ} (hb : 32 ≤ B)
    (hm : m = 27*F) (hw : W = B^(2*m+100)) (hl : L = W^2)
    (hj : J = (L^F)^3) (hp : P = B^4*J) :
    4*B^2*P^9 ≤ L^(m+1) ∧ 4*B^2*P^9 ≤ B^(deg F) := by
  have hb0 : 0 < B := by omega
  have hd : 4*B^38 ≤ B^40 := by
    calc
      _ ≤ B^2*B^38 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring
  have hwl : B^40 ≤ L := by
    rw [hl, hw, ← pow_mul]
    exact Nat.pow_le_pow_right hb0 (by omega)
  have he : 4*B^2*P^9 = (4*B^38)*(L^F)^27 := by rw [hp,hj]; ring
  rw [he]
  constructor
  · calc
      _ ≤ L*(L^F)^27 := Nat.mul_le_mul_right _ (hd.trans hwl)
      _ = _ := by rw [hm, Nat.mul_comm 27 F, pow_succ' L (F*27), pow_mul]
  · calc
      _ ≤ B^40*(L^F)^27 := Nat.mul_le_mul_right _ hd
      _ = _ := by
        rw [hl, hw, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, hm]
        unfold deg
        congr 1
        ring

theorem zone (hb : 32 ≤ B) (hP : 4*B^2 ≤ P) (hW : W ≤ P) :
    2*(2*B^2*P^3) ≤ P^9 ∧ 4*P^2 ≤ P^9 ∧
    2*B^2*P^9+4*P^2 ≤ 4*B^2*P^9 ∧
    4*B^2*P^9 ≤ (P^3)^4 ∧
    (2*B^2*P^3)*(2*B^2*P^3)*W ≤ 4*B^2*P^9 := by
  have hB := Nat.pow_le_pow_left hb 2
  have hp0 : 0 < P := by omega
  have h1 : 2*(2*B^2*P^3) ≤ P^9 := by
    calc
      _ = (4*B^2)*P^3 := by ring
      _ ≤ P*P^3 := Nat.mul_le_mul_right _ hP
      _ = P^4 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hp0 (by decide)
  have h2 : 4*P^2 ≤ P^3 := by
    rw [show P^3=P*P^2 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  have h3 := h2.trans (Nat.pow_le_pow_right hp0 (by decide : 3 ≤ 9))
  have h4 : 4*P^2 ≤ B^2*P^9 := h3.trans (Nat.le_mul_of_pos_left _ (by omega))
  refine ⟨h1,h3,?_,?_,?_⟩
  · rw [Nat.mul_assoc, Nat.mul_assoc 4 (B^2)]
    omega
  · calc
      _ ≤ P*P^9 := Nat.mul_le_mul_right _ hP
      _ = P^10 := by ring
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right hp0 (by decide)
  · calc
      _ = 4*B^2*(B^2*W*P^6) := by ring
      _ ≤ 4*B^2*(P*P*P^6) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hW))
      _ = 4*B^2*P^8 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp0 (by decide))

end Weighted
