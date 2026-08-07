import Mathlib
import LeanCode.LeadLag
import LeanCode.SigBridge
import LeanCode.CharProof

/-!
# Corollary A.9.1 for time-augmented discrete paths

This file proves the finite-dimensional Vandermonde version of Corollary A.9.1 used in
RETHINK §4.4.  Prepending a strictly increasing time coordinate removes the tree-like
ambiguity for a discrete path: the coefficients of the words `time^m · coordinate` recover
all increments.  Since signatures are translation invariant, an initial point is still
needed to recover the path itself.
-/

namespace LeanCode

open scoped BigOperators Matrix

variable {d N : ℕ}

/-- The word consisting of `m` copies of the (prepended) time coordinate. -/
def a91TimeWord (d m : ℕ) : FreeMonoid (Fin (d + 1)) :=
  FreeMonoid.ofList (List.replicate m 0)

/-- The word `time^m · i`, where the old coordinate `i` is embedded as `i.succ`. -/
def a91TimeLetterWord (m : ℕ) (i : Fin d) : FreeMonoid (Fin (d + 1)) :=
  FreeMonoid.ofList (List.replicate m 0 ++ [i.succ])

@[simp] theorem timeAugAt_incr_zero (τ : Fin (N + 1) → ℝ) (X : DiscretePath d N)
    (k : Fin N) :
    (timeAugAt τ X).incr k 0 = τ k.succ - τ k.castSucc := by
  simp [timeAugAt, DiscretePath.incr, Fin.cons_zero]

private theorem a91_partialProd_succ (X : DiscretePath d N) (M : ℕ)
    {m : ℕ} (hm : m < N) :
    X.partialProd (m + 1) M =
      X.partialProd m M * segExp (X.incr (⟨m, hm⟩ : Fin N)) M := by
  simp only [DiscretePath.partialProd, List.map_take]
  rw [List.prod_take_succ _ _ (by simpa using hm)]
  congr 1
  simp

/-- The elementary binomial convolution used for a pure time word. -/
private theorem a91_sum_time (a δ : ℝ) (j : ℕ) :
    ∑ r ∈ Finset.range (j + 1),
        a ^ r / (r.factorial : ℝ) *
          (δ ^ (j - r) / ((j - r).factorial : ℝ)) =
      (a + δ) ^ j / (j.factorial : ℝ) :=
  sum_div_factorial_binomial a δ j

/-- Coefficient of a pure time word in the first `k` segment exponentials:
`⟨time^j, partialProd k⟩ = (τ_k - τ_0)^j / j!`.

This is the induction base for the `time^m · i` calculation.  The induction step is Chen
convolution followed by the factorial/binomial identity from the A.12 proof. -/
theorem timeAug_partialProd_timeWord (X : DiscretePath d N)
    (τ : Fin (N + 1) → ℝ) (k M j : ℕ) (hk : k ≤ N) (hj : j ≤ M) :
    (timeAugAt τ X).partialProd k M (a91TimeWord d j) =
      (τ ⟨k, by omega⟩ - τ 0) ^ j / (j.factorial : ℝ) := by
  classical
  induction k generalizing M j with
  | zero =>
      by_cases h0 : j = 0
      · subst j
        simp [DiscretePath.partialProd, a91TimeWord, MonoidAlgebra.one_def]
      · have hw : FreeMonoid.ofList (List.replicate j (0 : Fin (d + 1))) ≠ 1 := by
          intro h
          have := congrArg FreeMonoid.length h
          simp [FreeMonoid.length, h0] at this
        simp [DiscretePath.partialProd, a91TimeWord, MonoidAlgebra.one_def, hw, h0]
  | succ k ih =>
      have hkN : k < N := by omega
      rw [a91_partialProd_succ (timeAugAt τ X) M hkN]
      rw [coeff_mul_split]
      simp only [a91TimeWord, FreeMonoid.toList_ofList, List.length_replicate]
      calc
        (∑ r ∈ Finset.range (j + 1),
            (timeAugAt τ X).partialProd k M
                (FreeMonoid.ofList ((List.replicate j 0).take r)) *
              segExp ((timeAugAt τ X).incr ⟨k, hkN⟩) M
                (FreeMonoid.ofList ((List.replicate j 0).drop r))) =
            ∑ r ∈ Finset.range (j + 1),
              (τ ⟨k, by omega⟩ - τ 0) ^ r / (r.factorial : ℝ) *
                ((τ ⟨k + 1, by omega⟩ - τ ⟨k, by omega⟩) ^ (j - r) /
                  ((j - r).factorial : ℝ)) := by
              apply Finset.sum_congr rfl
              intro r hr
              have hrj : r ≤ j := by
                simpa only [Finset.mem_range, Nat.lt_succ_iff] using hr
              rw [show (List.replicate j (0 : Fin (d + 1))).take r =
                    List.replicate r 0 by simp [List.take_replicate, hrj]]
              rw [show (List.replicate j (0 : Fin (d + 1))).drop r =
                    List.replicate (j - r) 0 by simp [List.drop_replicate]]
              change
                (timeAugAt τ X).partialProd k M (a91TimeWord d r) *
                    segExp ((timeAugAt τ X).incr ⟨k, hkN⟩) M
                      (a91TimeWord d (j - r)) = _
              rw [ih M r (by omega) (hrj.trans hj)]
              have hseg :
                  segExp ((timeAugAt τ X).incr ⟨k, hkN⟩) M
                      (a91TimeWord d (j - r)) =
                    (τ ⟨k + 1, by omega⟩ - τ ⟨k, by omega⟩) ^ (j - r) /
                      ((j - r).factorial : ℝ) := by
                rw [segExp_coeff]
                · simp [a91TimeWord, timeAugAt_incr_zero]
                · simp [a91TimeWord]
                  omega
              rw [hseg]
        _ = ((τ ⟨k, by omega⟩ - τ 0) +
                (τ ⟨k + 1, by omega⟩ - τ ⟨k, by omega⟩)) ^ j /
              (j.factorial : ℝ) :=
            a91_sum_time _ _ j
        _ = (τ ⟨k + 1, by omega⟩ - τ 0) ^ j / (j.factorial : ℝ) := by
            congr 1
            ring

/-- The second binomial convolution, with the last factorial shifted by one. -/
private theorem a91_sum_time_letter (a δ : ℝ) (m : ℕ) (hδ : δ ≠ 0) :
    ∑ r ∈ Finset.range (m + 1),
        a ^ r / (r.factorial : ℝ) *
          (δ ^ (m - r) / ((m - r + 1).factorial : ℝ)) =
      ((a + δ) ^ (m + 1) - a ^ (m + 1)) /
        (((m + 1).factorial : ℝ) * δ) := by
  have hbin := sum_div_factorial_binomial a δ (m + 1)
  rw [Finset.sum_range_succ] at hbin
  have hfac : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
  have hmul :
      δ * (∑ r ∈ Finset.range (m + 1),
          a ^ r / (r.factorial : ℝ) *
            (δ ^ (m - r) / ((m - r + 1).factorial : ℝ))) =
        ∑ r ∈ Finset.range (m + 1),
          a ^ r / (r.factorial : ℝ) *
            (δ ^ (m + 1 - r) / ((m + 1 - r).factorial : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hrm : r ≤ m := by
      simpa only [Finset.mem_range, Nat.lt_succ_iff] using hr
    rw [show m + 1 - r = m - r + 1 by omega, pow_succ]
    ring
  simp at hbin
  let S : ℝ := ∑ r ∈ Finset.range (m + 1),
    a ^ r / (r.factorial : ℝ) *
      (δ ^ (m + 1 - r) / ((m + 1 - r).factorial : ℝ))
  have hbinS :
      S + a ^ (m + 1) / ((m + 1).factorial : ℝ) =
        (a + δ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    simpa [S] using hbin
  have hmulS :
      δ * (∑ r ∈ Finset.range (m + 1),
          a ^ r / (r.factorial : ℝ) *
            (δ ^ (m - r) / ((m - r + 1).factorial : ℝ))) = S := by
    simpa [S] using hmul
  apply (eq_div_iff (mul_ne_zero hfac hδ)).2
  calc
    (∑ r ∈ Finset.range (m + 1),
        a ^ r / (r.factorial : ℝ) *
          (δ ^ (m - r) / ((m - r + 1).factorial : ℝ))) *
          (((m + 1).factorial : ℝ) * δ) =
        ((m + 1).factorial : ℝ) *
          (δ * (∑ r ∈ Finset.range (m + 1),
            a ^ r / (r.factorial : ℝ) *
              (δ ^ (m - r) / ((m - r + 1).factorial : ℝ)))) := by ring
    _ = ((m + 1).factorial : ℝ) * S := by rw [hmulS]
    _ = (a + δ) ^ (m + 1) - a ^ (m + 1) := by
      field_simp at hbinS
      linarith

/-- One Chen-product step for the word `time^m · i`. -/
private theorem timeAug_partialProd_timeLetter_succ
    (X : DiscretePath d N) (τ : Fin (N + 1) → ℝ)
    (hτ : StrictMono τ) (k m : ℕ) (hk : k < N) (i : Fin d) :
    (timeAugAt τ X).partialProd (k + 1) (m + 1) (a91TimeLetterWord m i) =
      (timeAugAt τ X).partialProd k (m + 1) (a91TimeLetterWord m i) +
        X.incr ⟨k, hk⟩ i *
          ((τ ⟨k + 1, by omega⟩ - τ 0) ^ (m + 1) -
              (τ ⟨k, by omega⟩ - τ 0) ^ (m + 1)) /
            (((m + 1).factorial : ℝ) *
              (τ ⟨k + 1, by omega⟩ - τ ⟨k, by omega⟩)) := by
  classical
  rw [a91_partialProd_succ (timeAugAt τ X) (m + 1) hk]
  rw [coeff_mul_split]
  simp only [a91TimeLetterWord, FreeMonoid.toList_ofList, List.length_append,
    List.length_replicate, List.length_singleton]
  rw [show m + 1 + 1 = (m + 1) + 1 by omega, Finset.sum_range_succ]
  have hlast :
      (timeAugAt τ X).partialProd k (m + 1)
          (FreeMonoid.ofList ((List.replicate m 0 ++ [i.succ]).take (m + 1))) *
        segExp ((timeAugAt τ X).incr ⟨k, hk⟩) (m + 1)
          (FreeMonoid.ofList ((List.replicate m 0 ++ [i.succ]).drop (m + 1))) =
        (timeAugAt τ X).partialProd k (m + 1) (a91TimeLetterWord m i) := by
    rw [show (List.replicate m (0 : Fin (d + 1)) ++ [i.succ]).take (m + 1) =
        List.replicate m 0 ++ [i.succ] by simp]
    rw [show (List.replicate m (0 : Fin (d + 1)) ++ [i.succ]).drop (m + 1) =
        [] by simp]
    rw [segExp_coeff]
    · simp [a91TimeLetterWord]
    · simp
  rw [hlast]
  have hδ :
      τ ⟨k + 1, by omega⟩ - τ ⟨k, by omega⟩ ≠ 0 := by
    have hidx :
        (⟨k, by omega⟩ : Fin (N + 1)) < ⟨k + 1, by omega⟩ :=
      Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
    have := hτ hidx
    linarith
  have hsum :
      (∑ r ∈ Finset.range (m + 1),
          (timeAugAt τ X).partialProd k (m + 1)
              (FreeMonoid.ofList ((List.replicate m 0 ++ [i.succ]).take r)) *
            segExp ((timeAugAt τ X).incr ⟨k, hk⟩) (m + 1)
              (FreeMonoid.ofList ((List.replicate m 0 ++ [i.succ]).drop r))) =
        X.incr ⟨k, hk⟩ i *
          ((τ ⟨k + 1, by omega⟩ - τ 0) ^ (m + 1) -
              (τ ⟨k, by omega⟩ - τ 0) ^ (m + 1)) /
            (((m + 1).factorial : ℝ) *
              (τ ⟨k + 1, by omega⟩ - τ ⟨k, by omega⟩)) := by
    calc
      _ = ∑ r ∈ Finset.range (m + 1),
          (τ ⟨k, by omega⟩ - τ 0) ^ r / (r.factorial : ℝ) *
            (((τ ⟨k + 1, by omega⟩ - τ ⟨k, by omega⟩) ^ (m - r) *
                X.incr ⟨k, hk⟩ i) /
              ((m - r + 1).factorial : ℝ)) := by
          apply Finset.sum_congr rfl
          intro r hr
          have hrm : r ≤ m := by
            simpa only [Finset.mem_range, Nat.lt_succ_iff] using hr
          rw [show (List.replicate m (0 : Fin (d + 1)) ++ [i.succ]).take r =
              List.replicate r 0 by simp [List.take_append_of_le_length, hrm]]
          rw [show (List.replicate m (0 : Fin (d + 1)) ++ [i.succ]).drop r =
              List.replicate (m - r) 0 ++ [i.succ] by
                simp [List.drop_append_of_le_length, hrm]]
          change
            (timeAugAt τ X).partialProd k (m + 1) (a91TimeWord d r) *
                segExp ((timeAugAt τ X).incr ⟨k, hk⟩) (m + 1)
                  (a91TimeLetterWord (m - r) i) = _
          rw [timeAug_partialProd_timeWord X τ k (m + 1) r (by omega) (by omega)]
          have hseg :
              segExp ((timeAugAt τ X).incr ⟨k, hk⟩) (m + 1)
                  (a91TimeLetterWord (m - r) i) =
                ((τ ⟨k + 1, by omega⟩ - τ ⟨k, by omega⟩) ^ (m - r) *
                    X.incr ⟨k, hk⟩ i) /
                  ((m - r + 1).factorial : ℝ) := by
            rw [segExp_coeff]
            · simp [a91TimeLetterWord, timeAugAt_incr_zero, timeAugAt_incr_succ]
            · simp [a91TimeLetterWord]
          rw [hseg]
      _ = X.incr ⟨k, hk⟩ i *
          (∑ r ∈ Finset.range (m + 1),
            (τ ⟨k, by omega⟩ - τ 0) ^ r / (r.factorial : ℝ) *
              ((τ ⟨k + 1, by omega⟩ - τ ⟨k, by omega⟩) ^ (m - r) /
                ((m - r + 1).factorial : ℝ))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r hr
          ring
      _ = _ := by
          rw [a91_sum_time_letter _ _ m hδ]
          ring
  change
    (∑ r ∈ Finset.range (m + 1),
        (timeAugAt τ X).partialProd k (m + 1)
            (FreeMonoid.ofList ((List.replicate m 0 ++ [i.succ]).take r)) *
          segExp ((timeAugAt τ X).incr ⟨k, hk⟩) (m + 1)
            (FreeMonoid.ofList ((List.replicate m 0 ++ [i.succ]).drop r))) +
      (timeAugAt τ X).partialProd k (m + 1) (a91TimeLetterWord m i) =
        (timeAugAt τ X).partialProd k (m + 1) (a91TimeLetterWord m i) + _
  rw [hsum]
  exact add_comm _ _

/-- Closed form for `time^m · i` after the first `k` segments. -/
private theorem timeAug_partialProd_timeLetter
    (X : DiscretePath d N) (τ : Fin (N + 1) → ℝ)
    (hτ : StrictMono τ) (m : ℕ) (i : Fin d) (k : ℕ) (hk : k ≤ N) :
    (timeAugAt τ X).partialProd k (m + 1) (a91TimeLetterWord m i) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin N => (q : ℕ) < k),
        X.incr q i *
          ((τ q.succ - τ 0) ^ (m + 1) -
              (τ q.castSucc - τ 0) ^ (m + 1)) /
            (((m + 1).factorial : ℝ) * (τ q.succ - τ q.castSucc)) := by
  classical
  induction k with
  | zero =>
      simp [DiscretePath.partialProd, a91TimeLetterWord, MonoidAlgebra.one_def]
  | succ k ih =>
      have hkN : k < N := by omega
      rw [timeAug_partialProd_timeLetter_succ X τ hτ k m hkN i]
      rw [ih (by omega)]
      let qk : Fin N := ⟨k, hkN⟩
      have hnot :
          qk ∉ Finset.univ.filter (fun q : Fin N => (q : ℕ) < k) := by
        simp [qk]
      have hfilter :
          Finset.univ.filter (fun q : Fin N => (q : ℕ) < k + 1) =
            insert qk (Finset.univ.filter (fun q : Fin N => (q : ℕ) < k)) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hq
          by_cases hlt : (q : ℕ) < k
          · exact Or.inr hlt
          · left
            apply Fin.ext
            simp [qk]
            omega
        · rintro (rfl | hq)
          · simp [qk]
          · omega
      rw [hfilter, Finset.sum_insert hnot]
      change
        (∑ q ∈ Finset.univ.filter (fun q : Fin N => (q : ℕ) < k),
            X.incr q i *
              ((τ q.succ - τ 0) ^ (m + 1) -
                  (τ q.castSucc - τ 0) ^ (m + 1)) /
                (((m + 1).factorial : ℝ) * (τ q.succ - τ q.castSucc))) +
            X.incr qk i *
              ((τ qk.succ - τ 0) ^ (m + 1) -
                  (τ qk.castSucc - τ 0) ^ (m + 1)) /
                (((m + 1).factorial : ℝ) * (τ qk.succ - τ qk.castSucc)) =
          X.incr qk i *
              ((τ qk.succ - τ 0) ^ (m + 1) -
                  (τ qk.castSucc - τ 0) ^ (m + 1)) /
                (((m + 1).factorial : ℝ) * (τ qk.succ - τ qk.castSucc)) +
            ∑ q ∈ Finset.univ.filter (fun q : Fin N => (q : ℕ) < k),
              X.incr q i *
                ((τ q.succ - τ 0) ^ (m + 1) -
                    (τ q.castSucc - τ 0) ^ (m + 1)) /
                  (((m + 1).factorial : ℝ) * (τ q.succ - τ q.castSucc))
      exact add_comm _ _

/-- **V1 (Corollary A.9.1, discrete coefficient formula).**
For every `m` (in particular for `m < N`), the time-augmented signature coefficient of
`time^m · i` is the weighted moment of the coordinate increments. -/
theorem timeAug_sig_timeWord_letter (X : DiscretePath d N)
    (τ : Fin (N + 1) → ℝ) (hτ : StrictMono τ) (m : ℕ) (i : Fin d) :
    sigFull (timeAugAt τ X) (a91TimeLetterWord m i) =
      ∑ q : Fin N, X.incr q i *
        ((τ q.succ - τ 0) ^ (m + 1) -
            (τ q.castSucc - τ 0) ^ (m + 1)) /
          (((m + 1).factorial : ℝ) * (τ q.succ - τ q.castSucc)) := by
  classical
  have hp := timeAug_partialProd_timeLetter X τ hτ m i N le_rfl
  have hfilter :
      Finset.univ.filter (fun q : Fin N => (q : ℕ) < N) = Finset.univ := by
    ext q
    simp
  rw [hfilter] at hp
  have hlen :
      FreeMonoid.length (a91TimeLetterWord m i) = m + 1 := by
    simp [a91TimeLetterWord, FreeMonoid.length]
  have htake : (List.finRange N).take N = List.finRange N :=
    (List.take_eq_self_iff (List.finRange N)).2 (by simp)
  calc
    sigFull (timeAugAt τ X) (a91TimeLetterWord m i) =
        (timeAugAt τ X).partialProd N (m + 1) (a91TimeLetterWord m i) := by
          rw [sigFull, hlen]
          simp only [sigTrunc, DiscretePath.partialProd, htake]
    _ = _ := hp

/-- The moment-difference matrix used to recover the `N` weighted increments. -/
noncomputable def a91W (τ : Fin (N + 1) → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun m q =>
    (τ q.succ - τ 0) ^ ((m : ℕ) + 1) -
      (τ q.castSucc - τ 0) ^ ((m : ℕ) + 1)

private noncomputable def a91M (τ : Fin (N + 1) → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun m q => (τ q.succ - τ 0) ^ ((m : ℕ) + 1)

/-- Unit upper-bidiagonal matrix implementing adjacent column differences. -/
private def a91D (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun r q => if r = q then 1 else if (r : ℕ) + 1 = (q : ℕ) then -1 else 0

private theorem a91W_eq_mul (τ : Fin (N + 1) → ℝ) :
    a91W τ = a91M τ * a91D N := by
  classical
  ext m q
  cases N with
  | zero => exact Fin.elim0 q
  | succ n =>
      refine Fin.cases ?_ (fun p => ?_) q
      · rw [Matrix.mul_apply]
        have hDzero : ∀ x : Fin (n + 1),
            a91D (n + 1) x 0 = if x = 0 then 1 else 0 := by
          intro x
          simp [a91D]
        simp_rw [hDzero]
        simp [a91W, a91M]
      · rw [Matrix.mul_apply]
        have hDsucc : ∀ x : Fin (n + 1),
            a91D (n + 1) x p.succ =
              (if x = p.succ then 1 else 0) -
                (if x = p.castSucc then 1 else 0) := by
          intro x
          by_cases hxq : x = p.succ
          · subst x
            simp [a91D, Fin.ext_iff]
          · by_cases hxp : x = p.castSucc
            · subst x
              simp [a91D, Fin.ext_iff]
            · simp only [a91D, if_neg hxq]
              have hpred : ¬((x : ℕ) + 1 = (p.succ : ℕ)) := by
                intro h
                apply hxp
                apply Fin.ext
                simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢
                omega
              have hval : ¬(x : ℕ) = (p : ℕ) := by
                intro h
                apply hxp
                apply Fin.ext
                simpa using h
              simp [hxp, hval]
        simp_rw [hDsucc, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
        simp [a91W, a91M]

private theorem a91D_det (N : ℕ) : (a91D N).det = 1 := by
  classical
  have hupper : (a91D N).BlockTriangular id := by
    intro r q hqr
    change q < r at hqr
    simp only [a91D, if_neg hqr.ne.symm]
    rw [if_neg]
    omega
  rw [Matrix.det_of_upperTriangular hupper]
  simp [a91D]

private theorem a91M_det_ne_zero (τ : Fin (N + 1) → ℝ) (hτ : StrictMono τ) :
    (a91M τ).det ≠ 0 := by
  classical
  let b : Fin N → ℝ := fun q => τ q.succ - τ 0
  have hb_inj : Function.Injective b := by
    intro q r hqr
    apply Fin.succ_injective
    apply hτ.injective
    dsimp [b] at hqr
    linarith
  have hb_ne : ∀ q, b q ≠ 0 := by
    intro q
    have hidx : (0 : Fin (N + 1)) < q.succ :=
      Fin.mk_lt_mk.mpr (Nat.zero_lt_succ q)
    have hpos := hτ hidx
    dsimp [b]
    linarith
  have hV : (Matrix.vandermonde b).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hb_inj
  have hprod : (∏ q : Fin N, b q) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun q _ => hb_ne q)
  have hM :
      a91M τ =
        Matrix.of (fun m q => b q * (Matrix.vandermonde b).transpose m q) := by
    ext m q
    simp [a91M, b, Matrix.vandermonde, pow_succ']
  rw [hM, Matrix.det_mul_row, Matrix.det_transpose]
  exact mul_ne_zero hprod hV

/-- **V2 (Vandermonde invertibility).**  The moment-difference matrix is nonsingular.

The proof factors `W = M D`.  Here `D` is unit upper-bidiagonal, while `M` is the transpose
Vandermonde matrix on the positive, pairwise-distinct nodes `τ_{q+1}-τ_0`, with one such
node factored from each column. -/
theorem a91W_det_ne_zero (τ : Fin (N + 1) → ℝ) (hτ : StrictMono τ) :
    (a91W τ).det ≠ 0 := by
  rw [a91W_eq_mul, Matrix.det_mul, a91D_det, mul_one]
  exact a91M_det_ne_zero τ hτ

/-- **Finite-order identification (audit 2026-08-07, U1; dual review 2026-08-07).**
Only the `N·d` coefficients `time^m · i` (`m < N`, `i < d`) of the time-augmented
signature are needed to pin down every increment.  Scope: this is the fixed-grid
DISCRETE analogue of Cor A.9.1 — identification within the class of `N`-segment paths
on one common strictly increasing clock `τ`; "sharper than the full signature" is a
comparison inside that class.  The continuous Cor A.9.1 is not represented in Lean
(nothing is claimed across different `N` or different grids — where node-set injectivity
would in fact fail, e.g. by inserting a collinear midpoint). -/
theorem timeAug_sig_determines_incr_ofWords
    (X Y : DiscretePath d N) (τ : Fin (N + 1) → ℝ) (hτ : StrictMono τ)
    (h : ∀ (m : Fin N) (i : Fin d),
      sigFull (timeAugAt τ X) (a91TimeLetterWord (m : ℕ) i)
        = sigFull (timeAugAt τ Y) (a91TimeLetterWord (m : ℕ) i)) :
    ∀ q i, X.incr q i = Y.incr q i := by
  classical
  intro q i
  let v : Fin N → ℝ := fun r =>
    (X.incr r i - Y.incr r i) / (τ r.succ - τ r.castSucc)
  have hδ : ∀ r : Fin N, τ r.succ - τ r.castSucc ≠ 0 := by
    intro r
    have hr := hτ r.castSucc_lt_succ
    linarith
  have hmul : a91W τ *ᵥ v = 0 := by
    funext m
    change (∑ r : Fin N, a91W τ m r * v r) = 0
    have hc := h m i
    rw [timeAug_sig_timeWord_letter X τ hτ (m : ℕ) i,
      timeAug_sig_timeWord_letter Y τ hτ (m : ℕ) i] at hc
    have hfac : (((m : ℕ) + 1).factorial : ℝ) ≠ 0 := by positivity
    calc
      (∑ r : Fin N, a91W τ m r * v r) =
          (((m : ℕ) + 1).factorial : ℝ) *
            ((∑ r : Fin N, X.incr r i *
                ((τ r.succ - τ 0) ^ ((m : ℕ) + 1) -
                    (τ r.castSucc - τ 0) ^ ((m : ℕ) + 1)) /
                  ((((m : ℕ) + 1).factorial : ℝ) *
                    (τ r.succ - τ r.castSucc))) -
              ∑ r : Fin N, Y.incr r i *
                ((τ r.succ - τ 0) ^ ((m : ℕ) + 1) -
                    (τ r.castSucc - τ 0) ^ ((m : ℕ) + 1)) /
                  ((((m : ℕ) + 1).factorial : ℝ) *
                    (τ r.succ - τ r.castSucc))) := by
            rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro r hr
            dsimp [a91W, v]
            field_simp [hfac, hδ r]
      _ = 0 := by rw [hc, sub_self, mul_zero]
  have hv : v = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero (a91W_det_ne_zero τ hτ) hmul
  have hvq := congrFun hv q
  dsimp [v] at hvq
  have hnum : X.incr q i - Y.incr q i = 0 := by
    rcases (div_eq_zero_iff.mp hvq) with hzero | hzero
    · exact hzero
    · exact (hδ q hzero).elim
  exact sub_eq_zero.mp hnum

/-- **V3, increment form.** Equality of the time-augmented signature determines every
coordinate increment.  No initial-point hypothesis occurs here: this is precisely the
translation-invariant content of the signature. -/
theorem timeAug_sig_determines_incr
    (X Y : DiscretePath d N) (τ : Fin (N + 1) → ℝ) (hτ : StrictMono τ)
    (h : ∀ w, sigFull (timeAugAt τ X) w = sigFull (timeAugAt τ Y) w) :
    ∀ q i, X.incr q i = Y.incr q i := by
  exact fun q i => timeAug_sig_determines_incr_ofWords X Y τ hτ
    (fun m i => h (a91TimeLetterWord (m : ℕ) i)) q i

/-- **Identification modulo translation (audit 2026-08-07, U1; dual review 2026-08-07).**
Without a common initial point, equal time-augmented signatures force the paths to agree
up to a constant spatial translation — the HARD direction of Cor A.9.1's "up to
translations" (fixed-grid discrete analogue).  The easy converse (translating `X` leaves
the time-augmented signature unchanged) is `timeAug_sigFull_translate` below; together
they make the signature-equality fibre exactly one translation orbit. -/
theorem timeAug_sig_determines_translate
    (X Y : DiscretePath d N) (τ : Fin (N + 1) → ℝ) (hτ : StrictMono τ)
    (h : ∀ w, sigFull (timeAugAt τ X) w = sigFull (timeAugAt τ Y) w) :
    ∃ c : Fin d → ℝ, Y = X.translate c := by
  let c : Fin d → ℝ := fun i => Y.pts 0 i - X.pts 0 i
  refine ⟨c, ?_⟩
  have hincr := timeAug_sig_determines_incr X Y τ hτ h
  have hpts : ∀ k : Fin (N + 1), Y.pts k = (X.translate c).pts k := by
    intro k
    induction k using Fin.induction with
    | zero =>
        funext i
        simp [DiscretePath.translate, c]
    | succ q ih =>
        funext i
        have hqi := hincr q i
        have hi := congrFun ih i
        simp only [DiscretePath.incr] at hqi
        simp only [DiscretePath.translate] at hi ⊢
        linarith
  have hp : Y.pts = (X.translate c).pts := funext hpts
  exact congrArg (@DiscretePath.mk d N) hp

/-- **Translation invariance of the time-augmented signature (dual review 2026-08-07).**
The easy converse to `timeAug_sig_determines_translate`: spatially translating the path
leaves the time-augmented signature unchanged, so the signature-equality fibre is exactly
one translation orbit. -/
theorem timeAug_sigFull_translate (X : DiscretePath d N) (τ : Fin (N + 1) → ℝ)
    (c : Fin d → ℝ) :
    sigFull (timeAugAt τ (X.translate c)) = sigFull (timeAugAt τ X) := by
  have hpath :
      timeAugAt τ (X.translate c) =
        (timeAugAt τ X).translate (Fin.cons 0 c) := by
    have hpts :
        (timeAugAt τ (X.translate c)).pts =
          ((timeAugAt τ X).translate (Fin.cons 0 c)).pts := by
      funext k i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [timeAugAt, DiscretePath.translate]
      · simp [timeAugAt, DiscretePath.translate]
    exact congrArg (@DiscretePath.mk (d + 1) N) hpts
  rw [hpath]
  exact sigFull_translate (timeAugAt τ X) (Fin.cons 0 c)

/-- **Proposition A.9 / Corollary A.9.1 (discrete time-augmented form; RETHINK §4.4).**
The time-augmented full signature determines a discrete path once its initial point is fixed.
Without `h0` the strongest possible conclusion is the preceding increment theorem—uniqueness
only up to translation, the dual face of `sigFull_translate`. -/
theorem timeAug_sig_determines
    (X Y : DiscretePath d N) (τ : Fin (N + 1) → ℝ) (hτ : StrictMono τ)
    (h0 : X.pts 0 = Y.pts 0)
    (h : ∀ w, sigFull (timeAugAt τ X) w = sigFull (timeAugAt τ Y) w) :
    X = Y := by
  have hincr := timeAug_sig_determines_incr X Y τ hτ h
  have hpts : ∀ k : Fin (N + 1), X.pts k = Y.pts k := by
    intro k
    induction k using Fin.induction with
    | zero => exact h0
    | succ q ih =>
        funext i
        have hqi := hincr q i
        have hi := congrFun ih i
        simp only [DiscretePath.incr] at hqi
        linarith
  have hp : X.pts = Y.pts := funext hpts
  cases X
  cases Y
  cases hp
  rfl

end LeanCode
