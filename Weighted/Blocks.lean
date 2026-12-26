/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Weighted.Records

namespace Weighted
open Finset

open scoped Classical

variable {P p J L N q B M m : ℕ}

def suitable (A : Finset ℕ) (B p J k : ℕ) : Prop :=
  rich A B k ∧ J ≤ k%p ∧ k%p < 2*J

private def place (q p J t : ℕ) := p*(q/p+t+1)+J

private theorem place_low (q t J : ℕ) (hp : 0 < p) : q < place q p J t := by
  have he := Nat.lt_mul_div_succ q hp
  have hf := Nat.mul_le_mul_left p (show q/p+1 ≤ q/p+t+1 by omega)
  unfold place
  omega

private theorem place_high (h : 2*J ≤ p) (hM : p*(P+1) ≤ M) {t : ℕ}
    (ht : t < P) (q : ℕ) : place q p J t + J ≤ q+M := by
  have he := Nat.mul_div_le q p
  have hf := Nat.mul_le_mul_left p (show t+1 ≤ P by omega)
  rw [Nat.mul_add p P,mul_one] at hM
  unfold place
  rw [Nat.add_assoc (q/p), Nat.mul_add]
  omega

private theorem place_disjoint (h : 2*J ≤ p) {t u : ℕ}
    (ht : t < u) (q : ℕ) : place q p J t + J ≤ place q p J u := by
  have he := Nat.mul_le_mul_left p (show q/p+t+1+1 ≤ q/p+u+1 by omega)
  rw [Nat.mul_add p (q/p+t+1),mul_one] at he
  unfold place
  omega

private theorem place_residue (h : 2*J ≤ p) {k t : ℕ}
    (hk : k ∈ Ico (place q p J t) (place q p J t + J)) : J ≤ k%p ∧ k%p < 2*J := by
  obtain ⟨hl,hh⟩ := mem_Ico.mp hk
  unfold place at hl hh
  let a := q/p+t+1
  let b := k-p*a
  have hlo : J ≤ b := by unfold b a; omega
  have hhi : b < 2*J := by unfold b a; omega
  have he : k = p*a+b := by unfold b a; omega
  have he' : k%p = b := by
    calc
      _ = (p*a+b)%p := congrArg (· % p) he
      _ = _ := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hhi.trans_le h)]
  rw [he']
  exact ⟨hlo,hhi⟩

/-- Each starting prime q yields many eligible endpoints k in the next M
positions. Only short residue blocks with k mod p in [J,2J) are used. -/
theorem row_count (hp : 0 < p) (hj : 2*J ≤ p) (hM : p*(P+1) ≤ M)
    (hx : 16 ≤ L) (hd : L^(16^24) ∣ J) (hb : 2*m*B ≤ J)
    (hq : q+M ≤ N) (hn : N ≤ L^(m+1)) :
    P*J ≤ 2*m*((range N).filter (fun k =>
      suitable (band L (L^(16^24))) B p J k ∧ q < k ∧ k < q+M)).card := by
  let A := band L (L^(16^24))
  let C := fun t => (Ico (place q p J t) (place q p J t + J)).filter (rich A B)
  have hc : ∀ t ∈ range P, J ≤ 2*m*(C t).card := by
    intro t ht
    have hu := place_high hj hM (mem_range.mp ht) q
    exact record_count hx hd (Nat.zero_lt_of_lt (place_low q t J hp))
      (hu.trans (hq.trans hn)) hb
  have hdis : (↑(range P) : Set ℕ).PairwiseDisjoint C := by
    intro t _ u _ hne
    refine disjoint_left.mpr (fun k ht hu => ?_)
    obtain ⟨ht1,ht2⟩ := mem_Ico.mp (mem_filter.mp ht).1
    obtain ⟨hu1,hu2⟩ := mem_Ico.mp (mem_filter.mp hu).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have he := place_disjoint hj hlt q
      omega
    · have he := place_disjoint hj hgt q
      omega
  have hs : P*J ≤ 2*m*((range P).biUnion C).card := by
    rw [card_biUnion hdis, mul_sum]
    simpa [smul_eq_mul] using sum_le_sum hc
  refine hs.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro k hk
  obtain ⟨t,ht,htk⟩ := mem_biUnion.mp hk
  obtain ⟨hi,hr⟩ := mem_filter.mp htk
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  have hkl := (place_low q t J hp).trans_le hl
  have hku := hu.trans_le (place_high hj hM (mem_range.mp ht) q)
  exact mem_filter.mpr ⟨mem_range.mpr (hku.trans_le hq),
    ⟨hr, place_residue hj hi⟩, hkl,hku⟩

end Weighted
