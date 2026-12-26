/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted as a research, proof and verification tool.
-/
import Weighted.Congruence

namespace Weighted
open Finset

variable {P : Finset ℕ} {W T N p q : ℕ}

def share (W p x : ℕ) := if x % p < W then p else 0
def total (P : Finset ℕ) (W x : ℕ) := ∑ p ∈ P, share W p x

private theorem sum_share (W p N : ℕ) :
    (∑ x ∈ range N, share W p x) = p * ((range N).filter (fun x => x%p<W)).card := by
  rw [card_filter,mul_sum]
  exact sum_congr rfl fun x _ => by simp [share, mul_ite]

private theorem product_share (W p q N : ℕ) :
    (∑ x ∈ range N, share W p x * share W q x) =
      (p*q)*((range N).filter (fun x => x%p<W ∧ x%q<W)).card := by
  rw [card_filter,mul_sum]
  exact sum_congr rfl fun x _ => by
    unfold share
    by_cases h : x%p<W <;> by_cases h' : x%q<W <;> simp [h,h']

theorem first_moment (h : ∀ p ∈ P, p.Prime ∧ W ≤ p ∧ p ≤ T) (N : ℕ) :
    N*(P.card*W) ≤ (∑ x ∈ range N, total P W x) + T*(P.card*W) := by
  have he : ∑ _p ∈ P, N*W ≤ ∑ p ∈ P, ((∑ x ∈ range N, share W p x)+T*W) := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hp0,hl,hr⟩ := h p hp
    rw [sum_share]
    exact (class_lower hp0.pos hl N).trans (Nat.add_le_add_left (Nat.mul_le_mul_right W hr) _)
  rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, sum_comm] at he
  rw [Nat.mul_left_comm P.card N, Nat.mul_left_comm P.card T] at he
  exact he

private theorem pair_moment (hp : p.Prime ∧ W ≤ p ∧ p ≤ T)
    (hq : q.Prime ∧ W ≤ q ∧ q ≤ T) (N : ℕ) :
    (∑ x ∈ range N, share W p x * share W q x) ≤
      (N+T*T)*(W*W) + if p=q then T*((N+T)*W) else 0 := by
  rw [product_share]
  by_cases he : p=q
  · subst q
    simp only [and_self, Nat.mul_assoc]
    have hu := class_upper (p := p) (W := W) (N := N)
      ((range N).filter (fun x => x%p<W)) (fun x hx =>
        ⟨mem_range.mp (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
    exact le_trans (Nat.mul_le_mul hp.2.2 (hu.trans
      (Nat.mul_le_mul_right W (Nat.add_le_add_left hp.2.2 N)))) (Nat.le_add_left _ _)
  · rw [ite_eq_right he, add_zero]
    exact (pair_upper ((Nat.coprime_primes hp.1 hq.1).mpr he) W N).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul hp.2.2 hq.2.2) N))

theorem second_moment (h : ∀ p ∈ P, p.Prime ∧ W ≤ p ∧ p ≤ T) (N : ℕ) :
    (∑ x ∈ range N, total P W x * total P W x) ≤
      (N+T*T)*(P.card*W)^2 + T*(N+T)*(P.card*W) := by
  have he : (∑ x ∈ range N, total P W x * total P W x) =
      ∑ p ∈ P, ∑ q ∈ P, ∑ x ∈ range N, share W p x * share W q x := by
    unfold total
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun q _ => sum_congr rfl fun x _ => mul_comm _ _
  rw [he]
  refine (sum_le_sum (s := P) (fun p hp => sum_le_sum
    (s := P) (fun q hq => pair_moment (h p hp) (h q hq) N))).trans ?_
  have hi : ∀ p ∈ P, (∑ q ∈ P, ((N+T*T)*(W*W) +
      if p=q then T*((N+T)*W) else 0)) = P.card*((N+T*T)*(W*W)) + T*((N+T)*W) := by
    intro p hp
    simp [sum_add_distrib,hp]
  rw [sum_const_nat hi]
  exact le_of_eq (by ring)

def sparse (P : Finset ℕ) (W N : ℕ) : Finset ℕ :=
  (range N).filter (fun x => 2 * total P W x < P.card * W)

private theorem dev (x y : ℕ) :
    (if 2*x < y then 1 else 0) * y^2 + 8*y*x ≤ 4*(x*x) + 4*y^2 := by
  split
  · case isTrue h =>
      have : 0 ≤ (y:ℤ)-2*x := by omega
      have hh := mul_nonneg this (show 0 ≤ (3:ℤ)*y-2*x by omega)
      zify
      nlinarith
  · have hh := sq_nonneg ((x:ℤ)-y)
    zify
    nlinarith

theorem variance_bound (h : ∀ p ∈ P, p.Prime ∧ W ≤ p ∧ p ≤ T) (N : ℕ) :
    (sparse P W N).card * (P.card*W)^2 ≤
      (4*T*T+8*T)*(P.card*W)^2 + 4*T*(N+T)*(P.card*W) := by
  let M := P.card * W
  have he := sum_le_sum (s := range N) (fun x _ => dev (total P W x) M)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum, sum_const,
    card_range, smul_eq_mul, ← card_filter] at he
  have h1 := Nat.mul_le_mul_left (8*M) (first_moment h N)
  have h2 := Nat.mul_le_mul_left 4 (second_moment h N)
  unfold sparse
  unfold M at *
  linarith

/-- The exceptional count is uniform when the interval is long enough
to dominate the square of the maximum modulus times W. -/
theorem sparse_count {u : ℕ} (h : ∀ p ∈ P, p.Prime ∧ W ≤ p ∧ p ≤ T)
    (hp : 0 < P.card) (hw : 0 < W) (ht : 0 < T)
    (hb : T ≤ u * P.card) (hs : T*T*W ≤ N) :
    (sparse P W N).card * W ≤ (12 + 8*u) * N := by
  let M := P.card * W
  have hm : 0 < M := Nat.mul_pos hp hw
  have htt := Nat.le_mul_of_pos_left T ht
  have htn : T ≤ N := htt.trans ((Nat.le_mul_of_pos_right _ hw).trans hs)
  have hc : (4*T*T+8*T)*W ≤ 12*N := by
    calc
      _ ≤ (12*(T*T))*W := Nat.mul_le_mul_right _ (by nlinarith)
      _ = 12*(T*T*W) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 12 hs
  have he : T*W ≤ u*M := by
    unfold M
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right W hb
  apply Nat.le_of_mul_le_mul_right _ (show 0 < M^2 by positivity)
  calc
    _ = (sparse P W N).card * M^2 * W := by ring
    _ ≤ ((4*T*T+8*T)*M^2 + 4*T*(N+T)*M)*W :=
      Nat.mul_le_mul_right W (variance_bound h N)
    _ = ((4*T*T+8*T)*W)*M^2 + 4*(T*W)*(N+T)*M := by ring
    _ ≤ (12*N)*M^2 + 4*(u*M)*(2*N)*M := by gcongr; omega
    _ = _ := by ring

/-- At every other point a large number of moduli pass the cut. -/
theorem nonsparse_count {x C u : ℕ} (hx : x < N) (hn : x ∉ sparse P W N)
    (h : ∀ p ∈ P, p ≤ T) (hp : 0 < P.card) (hu : 0 < u)
    (hb : T ≤ u*P.card) (hC : 2*u*C ≤ W) :
    C ≤ (P.filter (fun p => x%p<W)).card := by
  have hw : P.card * W ≤ 2*total P W x := by
    exact le_of_not_gt (fun e => hn (mem_filter.mpr ⟨mem_range.mpr hx,e⟩))
  have hs : total P W x ≤ (P.filter (fun p => x%p<W)).card * T := by
    unfold total share
    rw [← sum_filter]
    simpa [smul_eq_mul] using sum_le_card_nsmul (P.filter (fun p => x%p<W)) id T
      (fun p hp => h p (mem_filter.mp hp).1)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < P.card*(2*u) by positivity)
  calc
    _ = P.card*(2*u*C) := by ring
    _ ≤ P.card*W := Nat.mul_le_mul_left _ hC
    _ ≤ _ := hw
    _ ≤ 2*((P.filter (fun p => x%p<W)).card * (u*P.card)) :=
      Nat.mul_le_mul_left _ (hs.trans (Nat.mul_le_mul_left _ hb))
    _ = _ := by ring

end Weighted
