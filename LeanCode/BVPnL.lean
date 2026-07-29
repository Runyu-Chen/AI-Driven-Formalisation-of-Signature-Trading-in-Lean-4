import LeanCode.BVBridge
import LeanCode.PnL

/-!
# Continuous-time bounded-variation PnL

This file is the continuous-BV companion layer of Theorem 2.11.  For a continuous
bounded-variation market path, the strategy
`ξ_t = ⟨ℓ, X^{<∞}_{0,t}⟩` has a genuine Lebesgue–Stieltjes PnL, and that PnL is the
same-alphabet snoc functional `⟨ℓ·a, X_{0,T}⟩`.  This is the BV reading of
Example A.3(2) and Definition 2.9.

There is no Hoff/Itô correction in this layer: quadratic variation vanishes for continuous
BV paths, so Itô, Stratonovich, and Riemann–Stieltjes integration coincide.  The correction
belongs to the discrete layer (`sigPnL`, `PnL.lean`) and the stochastic citation boundary.
The difference between the two layers is `½·Q + Adj` at level two (the numerical touchstone
`check_D3.py` P2 agrees with `hoff_secondWord`); the accompanying P1 test compares
4000-step Riemann–Stieltjes sums with exact signatures in all six cases.
-/

namespace LeanCode

open Set MeasureTheory

variable {d dA : ℕ}

/-- Concatenation-by-a-letter operator `ℓ ↦ ℓ·a` on the SAME alphabet — the BV/Stratonovich
analogue of `shiftOp` (no lead-lag doubling: for continuous BV paths quadratic variation
vanishes, so Itô = Stratonovich = Riemann–Stieltjes and no Hoff correction is needed). -/
noncomputable def snocOp (a : Fin d) (l : SigDual d) : SigDual d :=
  Finsupp.mapDomain (· * FreeMonoid.of a) l

/-- **Def 2.7, BV continuous-time reading**: signature trading strategy
`ξ_t = ⟨ℓ, X^{<∞}_{0,t}⟩` on a continuous BV market path. -/
noncomputable def BVPathOn.sigStrategyBV (X : BVPathOn d) (l : SigDual d) (t : ℝ) : ℝ :=
  pairL l (X.sigBV 0 t)

/-- **Def 2.9, BV continuous-time reading**: PnL as a genuine Lebesgue–Stieltjes integral
`V_T = ∑_m ∫₀^T ξ^m_t dX^{A m}_t` (positive minus negative Jordan part). -/
noncomputable def BVPathOn.bvPnL (X : BVPathOn d) (l : Fin dA → SigDual d)
    (A : Fin dA → Fin d) : ℝ :=
  ∑ m : Fin dA,
    ((∫ t in Set.Ioc 0 X.T, X.sigStrategyBV (l m) t ∂(X.muPos (A m)))
      - ∫ t in Set.Ioc 0 X.T, X.sigStrategyBV (l m) t ∂(X.muNeg (A m)))

theorem pairL_snocOp (a : Fin d) (l : SigDual d) (Y : FreeMonoid (Fin d) → ℝ) :
    pairL (snocOp a l) Y = pairL l (fun w => Y (w * FreeMonoid.of a)) :=
  pairL_mapDomain _ l Y

/-- The continuous-time strategy is a continuous function of time. -/
theorem BVPathOn.sigStrategyBV_continuous (X : BVPathOn d) (l : SigDual d) :
    Continuous (X.sigStrategyBV l) := by
  classical
  apply continuous_finsetSum
  intro w hw
  exact continuous_const.mul
    (X.sigBVRev_continuous 0 (FreeMonoid.toList w).reverse)

/-- Single-asset BV PnL identity: `∫₀^T ⟨ℓ, X_{0,t}⟩ dX^a_t = ⟨ℓ·a, X_{0,T}⟩`. -/
theorem BVPathOn.integral_sigStrategyBV (X : BVPathOn d) (l : SigDual d) (a : Fin d) :
    (∫ t in Set.Ioc 0 X.T, X.sigStrategyBV l t ∂(X.muPos a))
      - (∫ t in Set.Ioc 0 X.T, X.sigStrategyBV l t ∂(X.muNeg a))
      = pairL (snocOp a l) (X.sigBV 0 X.T) := by
  classical
  rw [pairL_snocOp]
  simp only [BVPathOn.sigStrategyBV, pairL, Finsupp.sum]
  rw [integral_finsetSum]
  · rw [integral_finsetSum]
    · simp_rw [MeasureTheory.integral_const_mul]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro w hw
      rw [← mul_sub, ← X.sigBV_snoc]
    · intro w hw
      simpa only [BVPathOn.sigBV] using
        (X.sigBVRev_integrableOn_muNeg 0 (FreeMonoid.toList w).reverse 0 X.T a).const_mul
          (l w)
  · intro w hw
    simpa only [BVPathOn.sigBV] using
      (X.sigBVRev_integrableOn_muPos 0 (FreeMonoid.toList w).reverse 0 X.T a).const_mul
        (l w)

/-- **BV continuous-time PnL identity (Thm 2.11's frictionless BV companion)**: the genuine
Lebesgue–Stieltjes PnL of a signature trading strategy on a continuous BV market path is the
same-alphabet snoc functional on the full path signature.  No Hoff shift appears: for BV
paths Itô = Stratonovich, and the Itô-correction content of Thm 2.11 lives in the discrete
layer (`sigPnL_eq_hoffSig`) and the mesh→0 citation boundary (PHASE_D.md §4).  The two
layers differ by exactly the Hoff correction (½·Q + Adj at level two; numeric touchstone
check_D3.py P2, matching `hoff_secondWord`). -/
theorem BVPathOn.bvPnL_eq_sigBV (X : BVPathOn d) (l : Fin dA → SigDual d)
    (A : Fin dA → Fin d) :
    X.bvPnL l A = ∑ m : Fin dA, pairL (snocOp (A m) (l m)) (X.sigBV 0 X.T) := by
  simp [BVPathOn.bvPnL, BVPathOn.integral_sigStrategyBV]

/-- Welded anchor: on the piecewise-linear bundle of a discrete path the BV PnL is the
same-alphabet snoc functional on the DISCRETE full signature.  Contrast `sigPnL`
(the delayed/Itô discrete PnL): they differ by the Hoff correction. -/
theorem DiscretePath.bvPnL_toBVPathOn {N : ℕ} (Z : DiscretePath d N)
    (l : Fin dA → SigDual d) (A : Fin dA → Fin d) :
    Z.toBVPathOn.bvPnL l A
      = ∑ m : Fin dA, pairL (snocOp (A m) (l m)) (sigFull Z) := by
  rw [Z.toBVPathOn.bvPnL_eq_sigBV]
  apply Finset.sum_congr rfl
  intro m hm
  apply congrArg (pairL (snocOp (A m) (l m)))
  funext w
  change Z.toBVPathOn.sigBV 0 (N : ℝ) w = sigFull Z w
  rw [Z.sigBV_toBVPathOn (Nat.cast_nonneg N)]
  exact Z.sigInt_eq_sigFull w

/-- **The Hoff lead-lag market lift is a geometric p-rough path** (Remark A.4 applied to
the Hoff transform of the market factor path) — the paper's "embedding the market factor
process as a geometric rough path via the signature" (§2.2), machine-checked: the Hoff
lead-lag path is itself a discrete path, so its truncated signature lies in
`GeomRoughPathOn`. -/
theorem hoffLift_mem_geomRoughPathOn {q N : ℕ} (Z : DiscretePath q (N + 1))
    {p : ℝ} (hp : 1 ≤ p) (s : Set ℝ) :
    (fun a b => (hoffLeadLag Z).sigIntTrunc ⌊p⌋₊ a b) ∈ GeomRoughPathOn p s :=
  (hoffLeadLag Z).sigIntTrunc_mem_geomRoughPathOn hp s

example :
    let Z : DiscretePath 1 2 := ⟨fun k _ => ![0, 1, 3] k⟩
    Z.toBVPathOn.bvPnL (fun _ : Fin 1 => Finsupp.single (FreeMonoid.of 0) 1) (fun _ => 0)
      = 9 / 2 := by
  dsimp only
  rw [DiscretePath.bvPnL_toBVPathOn]
  simp only [Finset.univ_unique, Finset.sum_singleton, pairL_snocOp,
    pairL_single, one_mul]
  change sigCoeff (⟨fun k _ => ![0, 1, 3] k⟩ : DiscretePath 1 2) 2
      (FreeMonoid.of 0 * FreeMonoid.of 0) = 9 / 2
  rw [sig_levelTwo _ 2 (by omega)]
  norm_num [DiscretePath.incr, Fin.sum_univ_succ, Finset.univ_unique, Fin.succ,
    Fin.castSucc, Fin.castAdd, Fin.castLE, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_fin_one, Matrix.cons_val]

end LeanCode
