/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Weighted.Blocks
import Weighted.Lift

namespace Weighted
open Finset

open scoped Classical

variable {Q E : Finset ℕ} {P p J L N q B M m C : ℕ}

private theorem short_bound {S : Finset ℕ} {k : ℕ} (h : ∀ q ∈ S, q < k ∧ k < q+M) :
    S.card ≤ M := by
  rw [← card_range M]
  refine card_le_card_of_injOn (fun q => k-q) ?_ ?_
  · intro q hq
    have := h q hq
    exact mem_range.mpr (by change k-q < M; omega)
  · intro r hr s hs he
    have := h r hr
    have := h s hs
    change k-r=k-s at he
    omega

/-- Count the (q,k) pairs both ways. A sparse exceptional set E is
permitted. The prime q is assigned its class only after k is fixed. -/
theorem pick_endpoint (hp : 0 < p) (hj : 2*J ≤ p) (hM : p*(P+1) ≤ M)
    (hx : 16 ≤ L) (hd : L^(16^24) ∣ J) (hb : 2*m*B ≤ J)
    (hq : ∀ q ∈ Q, q+M ≤ N ∧ 2*J ≤ q%p)
    (hn : N ≤ L^(m+1)) (hc : 0 < C)
    (hgap : 2*m*(N*(p*C)+ E.card*M) < Q.card*(P*J)) :
    ∃ (k a : ℕ) (Q' : Finset ℕ), k < N ∧ k ∉ E ∧
      suitable (band L (L^(16^24))) B p J k ∧ k%p < a ∧ a < p ∧
      Q' ⊆ Q ∧ C ≤ Q'.card ∧ ∀ q ∈ Q', q < k ∧ k < q+M ∧ q%p = a := by
  let R := fun k q => suitable (band L (L^(16^24))) B p J k ∧ q < k ∧ k < q+M
  let V := fun k => Q.filter (R k)
  have hlo : Q.card*(P*J) ≤ 2*m*(∑ k ∈ range N, (V k).card) := by
    have hl := sum_le_sum (s := Q) (fun q h =>
      row_count hp hj hM hx hd hb (hq q h).1 hn)
    rw [sum_const, smul_eq_mul, ← mul_sum] at hl
    have he : (∑ q ∈ Q, ((range N).filter (fun k => R k q)).card) =
        ∑ k ∈ range N, (V k).card := by
      unfold V
      simp only [card_filter]
      rw [sum_comm]
    rw [← he]
    exact hl
  have hex : ∃ k ∈ range N, k ∉ E ∧ p*C ≤ (V k).card := by
    by_contra! hno
    have hu : ∑ k ∈ range N, (V k).card ≤
        ∑ k ∈ range N, (p*C+(if k ∈ E then 1 else 0)*M) := by
      apply sum_le_sum
      intro k hk
      by_cases he : k ∈ E
      · rw [ite_eq_left he, one_mul]
        exact le_trans (short_bound (k := k) (fun q h => (mem_filter.mp h).2.2))
          (Nat.le_add_left _ _)
      · rw [ite_eq_right he, zero_mul, add_zero]
        exact (hno k hk he).le
    rw [sum_add_distrib, sum_const, smul_eq_mul, card_range, ← sum_mul,
      ← card_filter] at hu
    have he : ((range N).filter (fun k => k ∈ E)).card ≤ E.card :=
      card_le_card (fun _ h => (mem_filter.mp h).2)
    have hfinal := hu.trans (Nat.add_le_add_left (Nat.mul_le_mul_right M he) _)
    exact (not_le.mpr hgap) (hlo.trans (Nat.mul_le_mul_left _ hfinal))
  obtain ⟨k,hk,hout,hcount⟩ := hex
  obtain ⟨a,ha,hf⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := V k) (t := range p) (f := fun q => q%p)
    (fun q _ => mem_range.mpr (Nat.mod_lt _ hp)) (nonempty_range_iff.mpr hp.ne')
    (by simpa only [card_range] using hcount : (range p).card*C ≤ (V k).card)
  let W := (V k).filter (fun q => q%p = a)
  obtain ⟨q,hq'⟩ := card_pos.mp (show 0 < W.card from hc.trans_le hf)
  obtain ⟨hqv,heq⟩ := mem_filter.mp hq'
  obtain ⟨hqQ,hs,_⟩ := mem_filter.mp hqv
  have htag := hs.2.2.trans_le (hq q hqQ).2
  refine ⟨k,a,W,mem_range.mp hk,hout,hs,htag.trans_eq heq,mem_range.mp ha,
    ?_,hf,?_⟩
  · intro r hr
    exact (mem_filter.mp (mem_filter.mp hr).1).1
  · intro r hr
    obtain ⟨hrv,her⟩ := mem_filter.mp hr
    obtain ⟨_,_,hrk,hkr⟩ := mem_filter.mp hrv
    exact ⟨hrk,hkr,her⟩

theorem top_count (h : ∀ q ∈ Q, q < N) (hp : 0 < p)
    (hw : (N+p)*(2*J)*2 ≤ p*Q.card) :
    Q.card ≤ 2*(Q.filter (fun q => 2*J ≤ q%p)).card := by
  let S := Q.filter (fun q => q%p < 2*J)
  have hu : p*S.card ≤ (N+p)*(2*J) := class_upper S fun q hq =>
    ⟨h q (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
  have hc : S.card*2 ≤ Q.card := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right 2 hu).trans hw
  have he : Q.card = S.card + (Q.filter (fun q => 2*J ≤ q%p)).card := by
    simpa [S,not_lt] using (card_filter_add_card_filter_not
      (s := Q) (fun q => q%p < 2*J)).symm
  omega

end Weighted
