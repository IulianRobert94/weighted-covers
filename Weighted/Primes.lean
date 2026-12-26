/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Weighted.Basic

namespace Weighted
open Finset

open scoped Nat

/-- Primes in the interval (x,y]. -/
def band (x y : ℕ) : Finset ℕ := y.primesLE \ x.primesLE

variable {x y p n t b : ℕ}

theorem mem_band : p ∈ band x y ↔ p.Prime ∧ x < p ∧ p ≤ y := by
  by_cases hp : p.Prime <;> simp [band, Nat.mem_primesLE, hp, and_comm]

private theorem factorial_prod (n : ℕ) :
    n ! = ∏ p ∈ n.primesLE, p ^ (n !).factorization p := by
  refine (Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)).trans ?_
  refine prod_subset ?_ ?_
  · intro p hp
    obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(hp'.dvd_factorial).mp hd, hp'⟩
  · intro p hp hn
    obtain ⟨hl, hp'⟩ := Nat.mem_primesLE.mp hp
    exact (hn (Nat.mem_primeFactors.mpr
      ⟨hp', hp'.dvd_factorial.mpr hl, Nat.factorial_ne_zero n⟩)).elim

private theorem exponent_lower (hp : p.Prime) (x : ℕ) :
    x/p ≤ (x !).factorization p := by
  have hd := Nat.factorial_dvd_factorial (Nat.mul_div_le x p)
  have he := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)).mpr hd p
  rw [Nat.factorization_factorial_mul hp] at he
  omega

private theorem exponent_upper (hp : p.Prime) (x : ℕ) :
    p * (x !).factorization p ≤ 2*x := by
  have h := Nat.sub_one_mul_factorization_factorial (n := x) hp
  have hp2 := hp.two_le
  have ht := Nat.mul_le_mul_right ((x !).factorization p)
    (show p ≤ 2*(p-1) by omega)
  rw [Nat.mul_assoc, h] at ht
  omega

private theorem half_div (hp : 0 < p) (hpx : p ≤ x) :
    x ≤ 2*(p*(x/p)) := by
  have hpx' := Nat.div_add_mod x p
  have hm := Nat.mod_lt x hp
  have hq : 1 ≤ x/p := Nat.div_pos hpx hp
  have h := Nat.mul_le_mul_left p hq
  omega

private theorem small_exponent (hp : p.Prime) (hpx : p ≤ x) (t : ℕ) :
    ((t*x)!).factorization p ≤ (x !).factorization p * (4*t) := by
  apply Nat.le_of_mul_le_mul_left _ hp.pos
  calc
    _ ≤ 2*(t*x) := exponent_upper hp _
    _ ≤ 2*(t*(2*(p*(x/p)))) := by gcongr; exact half_div hp.pos hpx
    _ ≤ 2*(t*(2*(p*(x !).factorization p))) := by gcongr; exact exponent_lower hp x
    _ = _ := by ring

private theorem large_exponent (hp : p.Prime) (hpy : p ≤ y) :
    (y !).factorization p ≤ 4*(y/p) := by
  apply Nat.le_of_mul_le_mul_left _ hp.pos
  calc
    _ ≤ 2*y := exponent_upper hp _
    _ ≤ 2*(2*(p*(y/p))) := Nat.mul_le_mul_left _ (half_div hp.pos hpy)
    _ = _ := by ring

private theorem split_estimate (hx : 16 ≤ x) :
    (x^16)! ≤ x^(4*x^16 + 64*(∑ p ∈ band x (x^16), x^16/p)) := by
  let y := x^16
  have hx1 : 0 < x := by omega
  have hxy : x ≤ y := Nat.le_self_pow (by decide : 16 ≠ 0) x
  have hsub : x.primesLE ⊆ y.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hxy, (Nat.mem_primesLE.mp hp).2⟩
  have hsmall : (∏ p ∈ x.primesLE, p^(y !).factorization p) ≤ x^(4*x^16) := by
    calc
      _ ≤ ∏ p ∈ x.primesLE, (p^(x !).factorization p)^(4*x^15) := by
        apply prod_le_prod
        intro p hp
        obtain ⟨hl,hp'⟩ := Nat.mem_primesLE.mp hp
        rw [← pow_mul]
        apply Nat.pow_le_pow_right hp'.pos
        exact small_exponent hp' hl (x^15)
      _ = (x !)^(4*x^15) := by rw [prod_pow, ← factorial_prod]
      _ ≤ (x^x)^(4*x^15) := Nat.pow_le_pow_left (Nat.factorial_le_pow x) _
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have hlarge : (∏ p ∈ band x y, p^(y !).factorization p) ≤
      x^(64*(∑ p ∈ band x y, y/p)) := by
    calc
      _ ≤ ∏ p ∈ band x y, x^(64*(y/p)) := by
        apply prod_le_prod
        intro p hp
        obtain ⟨hp',_,hl⟩ := mem_band.mp hp
        calc
          _ ≤ y^(4*(y/p)) := (Nat.pow_le_pow_left hl _).trans
            (Nat.pow_le_pow_right (hx1.trans_le hxy) (large_exponent hp' hl))
          _ = _ := by
            change (x^16)^(4*(y/p)) = _
            rw [← pow_mul, ← Nat.mul_assoc]
      _ = _ := by rw [prod_pow_eq_pow_sum, mul_sum]
  calc
    y ! = (∏ p ∈ band x y, p^(y !).factorization p) *
        (∏ p ∈ x.primesLE, p^(y !).factorization p) :=
      (factorial_prod y).trans (prod_sdiff hsub).symm
    _ ≤ _ := by
      rw [mul_comm, pow_add]
      exact Nat.mul_le_mul hsmall hlarge

/-- Elementary substitute for Mertens' estimate on a fixed band. -/
theorem band_mass (hx : 16 ≤ x) :
    x^16 ≤ 8*(∑ p ∈ band x (x^16), x^16/p) := by
  have hx1 : 1 < x := by omega
  have h15 : 15*x^15 ≤ x^16 := by
    change 15*x^15 ≤ x^(15+1)
    rw [pow_succ' x 15]
    exact Nat.mul_le_mul_right _ (by omega : 15 ≤ x)
  have hle : x^15 ≤ x^16 := by omega
  have hlow : x^(15*(x^16-x^15)) ≤ (x^16)! := by
    rw [pow_mul]
    exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans
      (Nat.factorial_mul_pow_sub_le_factorial hle)
  have he := (Nat.pow_le_pow_iff_right hx1).mp (hlow.trans (split_estimate hx))
  omega

/-- A prime count at any fixed power of b. This requires only elementary
growth, not the prime number theorem. -/
theorem band_many (hb : 2 ≤ b) (hx : 0 < x) (hc : 2*(b^2*x) ≤ 2^b) :
    x ≤ (band x (2*(b^2*x))).card := by
  let n := b^2*x
  have hn : 4 ≤ n := by
    have := Nat.mul_le_mul (Nat.pow_le_pow_left hb 2) hx
    simpa [n] using this
  have hcent : 2^n ≤ n.centralBinom := by
    have h := Nat.four_pow_lt_mul_centralBinom n hn
    rw [show 4 = 2*2 by rfl, mul_pow] at h
    exact (Nat.lt_of_mul_lt_mul_left
      (h.trans_le (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le))).le
  have hprime : n.centralBinom.primeFactors ⊆ (2*n).primesLE := by
    intro p hp
    have hpos : n.centralBinom.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    exact Nat.mem_primesLE.mpr
      ⟨le_of_not_gt (fun e => hpos (Nat.factorization_centralBinom_eq_zero_of_two_mul_lt e)),
        (Nat.mem_primeFactors.mp hp).1⟩
  have hcount : n ≤ b*((2*n).primesLE.card) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    calc
      _ ≤ n.centralBinom := hcent
      _ = _ := Nat.prod_primeFactors_pow_factorization ((Nat.lt_of_lt_of_le (by positivity : 0 < 2^n) hcent).ne')
      _ ≤ ∏ _p ∈ n.centralBinom.primeFactors, 2^b := by
        apply prod_le_prod
        intro p _
        rw [Nat.centralBinom_eq_two_mul_choose]
        exact (Nat.pow_factorization_choose_le (by omega : 0 < 2*n)).trans hc
      _ = 2^(b*n.centralBinom.primeFactors.card) := by rw [prod_const, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left b (card_le_card hprime))
  have hpx : x.primesLE.card ≤ x := by
    have h := card_le_card (show x.primesLE ⊆ Icc 1 x from fun p hp =>
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos, (Nat.mem_primesLE.mp hp).1⟩)
    simpa using h
  have h2 : 2*x ≤ (2*n).primesLE.card := by
    have h' : b*(b*x) ≤ b*((2*n).primesLE.card) := by
      simpa only [n, pow_two, Nat.mul_assoc] using hcount
    exact (Nat.mul_le_mul_right x hb).trans (Nat.le_of_mul_le_mul_left h' (by omega))
  change x ≤ ((2*n).primesLE \ x.primesLE).card
  exact le_trans (show x ≤ (2*n).primesLE.card - x.primesLE.card by omega)
    (Nat.sub_le_iff_le_add.mpr card_le_card_sdiff_add_card)

end Weighted
