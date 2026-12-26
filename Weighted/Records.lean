/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Weighted.Mass
import Weighted.First

namespace Weighted
open Finset

open scoped Classical

variable {a J m L B k j : ℕ} {P S : Finset ℕ}

/-- A record supplies two prime factors per position on average in every
short backward interval, enough to retain one wherever needed. -/
def rich (P : Finset ℕ) (B k : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j < B → 2*j ≤ ∑ i ∈ range j, factors P (k-i)

theorem rich_record (h : rich P B k) (hpk : B ≤ k) (hP : ∀ p ∈ P, B ≤ p)
    (S : Finset ℕ) : ∀ j, 1 ≤ j → j < B → j ≤ ∑ i ∈ range j, quota k P S i := by
  intro j hj hj'
  have hu : (∑ i ∈ range j, factors P (k-i)) ≤
      ∑ i ∈ range j, (quota k P S i + 1) := by
    refine sum_le_sum (fun i hi => ?_)
    have hij := mem_range.mp hi
    have hc : factors P (k-i) ≤ (group k P i).card := by
      apply card_le_card
      intro p hp
      obtain ⟨hp0,hd⟩ := mem_filter.mp hp
      have ha := hP p hp0
      have he : i%p = k%p := (Nat.modEq_iff_dvd' (by omega : i ≤ k)).mpr hd
      rw [Nat.mod_eq_of_lt (by omega : i < p)] at he
      exact mem_group.mpr ⟨hp0,he.symm⟩
    unfold quota
    split <;> omega
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one] at hu
  have := h j hj hj'
  omega

theorem factors_bound (hL : 1 < L) (hp : ∀ p ∈ P, p.Prime ∧ L ≤ p)
    (hk : 0 < k) (hk' : k < L^(m+1)) : factors P k ≤ m := by
  let A := P.filter (· ∣ k)
  have he : (∏ p ∈ A, p) ∣ k := by
    apply prod_primes_dvd
    · exact fun p h => Nat.prime_iff.mp (hp p (mem_filter.mp h).1).1
    · exact fun p h => (mem_filter.mp h).2
  have hl : L^A.card ≤ k := by
    calc
      _ = ∏ _p ∈ A, L := (prod_const L).symm
      _ ≤ ∏ p ∈ A, p := prod_le_prod fun p h => (hp p (mem_filter.mp h).1).2
      _ ≤ k := Nat.le_of_dvd hk he
  have hm := (Nat.pow_lt_pow_iff_right hL).mp (hl.trans_lt hk')
  exact Nat.le_of_lt_succ hm

private theorem reverse_sum (f : ℕ → ℕ) (h : j ≤ J) :
    (∑ i ∈ range j, f (a+J-1-i)) = ∑ n ∈ Ico (a+(J-j)) (a+J), f n := by
  refine sum_bij (fun i _ => a+J-1-i) ?_ ?_ ?_ ?_
  · intro i hi
    have := mem_range.mp hi
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · intro i hi l hl he
    have := mem_range.mp hi
    have := mem_range.mp hl
    omega
  · intro n hn
    obtain ⟨hn1,hn2⟩ := mem_Ico.mp hn
    exact ⟨a+J-1-n, mem_range.mpr (by omega), by omega⟩
  · intros; rfl

/-- Greedy suffix decomposition. Each nonrecord removes a suffix of average
less than two, and each record costs at most m. -/
private theorem record_cost (B : ℕ) (ha : ∀ u ∈ Ico a (a+J), factors P u ≤ m) :
    ∑ u ∈ Ico a (a+J), factors P u ≤
      2*J + m*(((Ico a (a+J)).filter (rich P B)).card+B) := by
  induction J using Nat.strong_induction_on with
  | ind J ih =>
    by_cases h : J ≤ B
    · have hsum : ∑ u ∈ Ico a (a+J), factors P u ≤ J*m := by
        simpa [smul_eq_mul] using sum_le_card_nsmul (Ico a (a+J)) (factors P) m ha
      rw [mul_comm J] at hsum
      exact hsum.trans ((Nat.mul_le_mul_left m (by omega)).trans (Nat.le_add_left _ _))
    let k := a+J-1
    by_cases hg : rich P B k
    · have hj : J-1 < J := by omega
      have ha' : ∀ u ∈ Ico a (a+(J-1)), factors P u ≤ m := by
        intro u hu
        obtain ⟨h1,h2⟩ := mem_Ico.mp hu
        exact ha u (mem_Ico.mpr ⟨h1, by omega⟩)
      have ht := ih _ hj ha'
      have hkm : k ∈ Ico a (a+J) := mem_Ico.mpr ⟨by omega, by omega⟩
      have hh := ha k hkm
      have he : Ico a (a+J) = insert k (Ico a (a+(J-1))) := by
        ext u
        simp only [mem_Ico,mem_insert]
        omega
      have hkout : k ∉ Ico a (a+(J-1)) := by simp only [mem_Ico]; omega
      have hkout' : k ∉ ((Ico a (a+(J-1))).filter (rich P B)) := fun e =>
        hkout (mem_filter.mp e).1
      rw [he, sum_insert hkout, filter_insert, ite_eq_left hg,
        card_insert_of_notMem hkout']
      rw [show ∀ x : ℕ, x+1+B = x+B+1 by intro; omega, Nat.mul_add m (_+B) 1, mul_one]
      omega
    · unfold rich at hg
      push Not at hg
      obtain ⟨j,hj,hj',hs⟩ := hg
      have hsub : Ico a (a+(J-j)) ⊆ Ico a (a+J) := by
        intro u hu
        obtain ⟨h1,h2⟩ := mem_Ico.mp hu
        exact mem_Ico.mpr ⟨h1,by omega⟩
      have ht := ih (J-j) (by omega) (fun u hu => ha u (hsub hu))
      have hcard := card_le_card (filter_subset_filter (rich P B) hsub)
      have hr := Nat.mul_le_mul_left m (Nat.add_le_add_right hcard B)
      unfold k at hs
      rw [reverse_sum _ (by omega : j ≤ J)] at hs
      rw [← sum_Ico_consecutive _ (by omega : a ≤ a+(J-j)) (by omega : a+(J-j) ≤ a+J)]
      omega

theorem record_count (hx : 16 ≤ L) (hj : L^(16^24) ∣ J) (ha : 0 < a)
    (hsize : a+J ≤ L^(m+1)) (hB : 2*m*B ≤ J) :
    J ≤ 2*m*(((Ico a (a+J)).filter (rich (band L (L^(16^24))) B)).card) := by
  have hs := block_mass hx hj ha
  have hmax : ∀ u ∈ Ico a (a+J), factors (band L (L^(16^24))) u ≤ m := by
    intro u hu
    obtain ⟨hu1,hu2⟩ := mem_Ico.mp hu
    exact factors_bound (by omega : 1 < L)
      (fun p hp => ⟨(mem_band.mp hp).1,(mem_band.mp hp).2.1.le⟩)
      (ha.trans_le hu1) (hu2.trans_le hsize)
  have ht := record_cost B hmax
  rw [Nat.mul_add] at ht
  rw [Nat.mul_assoc] at hB ⊢
  omega

end Weighted
