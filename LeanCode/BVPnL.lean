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
BV paths, so — classically, for continuous BV integrators — Itô, Stratonovich, and
Riemann–Stieltjes integration coincide (what is machine-checked here is the
Lebesgue–Stieltjes/Jordan identity; the library has no Itô-integral object, so the
coincidence itself is a classical interpretation, not a Lean theorem).  The correction
belongs to the discrete layer (`sigPnL`, `PnL.lean`) and the stochastic citation boundary.

Comparison with the delayed/Itô layer (dual review 2026-07-29 — scope narrowed): NO uniform
difference formula `bvPnL − sigPnL` is claimed or proved in this file.  For a SINGLE-LETTER
strategy `ℓ = [i]` traded on `j` the level-two comparison is
`bvPnL − sigPnL = ½·Q^{ij} + Adj^{ij}` (matching `hoff_secondWord`); for the empty-word
(constant) strategy the difference is the FIRST increment `δ₀` (the Hoff "δ₀ is never
traded" boundary effect); higher-order words differ in more complex ways.  Numerical
touchstones: `check_D3.py` (orchestrator; P1 = 4000-step Riemann–Stieltjes vs exact
signatures, P2 = the single-letter gap identity) and `fable_check_D3.py` (independent
reviewer implementation) — both archived in `backup/review-2026-07-29/` of the thesis
docs repo.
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
`ξ_t = ⟨ℓ, X^{<∞}_{0,t}⟩` on a continuous BV market path.  Domain-contract echo
(`sigBV`, BVSignature.lean): the paper semantics live on `t ∈ [0, T]`; outside, this
totalization is the stopped-path value (a Lean convenience, not paper content). -/
noncomputable def BVPathOn.sigStrategyBV (X : BVPathOn d) (l : SigDual d) (t : ℝ) : ℝ :=
  pairL l (X.sigBV 0 t)

/-- **Def 2.9, BV continuous-time reading**: PnL as a genuine Lebesgue–Stieltjes integral
`V_T = ∑_m ∫₀^T ξ^m_t dX^{A m}_t` (positive minus negative Jordan part).
NOTE (review 2026-07-29): the arbitrary coordinate map `A` is a generalisation beyond the
paper (any coordinate may be "traded"); the paper's Def 2.9 is the `A = assetCoord`
specialisation, as for `sigPnL` (PnL.lean). -/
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
layers are NOT equal and no uniform difference formula is claimed; see the file docstring
for the scoped comparisons (single-letter `½Q + Adj`, empty-word `δ₀`). -/
theorem BVPathOn.bvPnL_eq_sigBV (X : BVPathOn d) (l : Fin dA → SigDual d)
    (A : Fin dA → Fin d) :
    X.bvPnL l A = ∑ m : Fin dA, pairL (snocOp (A m) (l m)) (X.sigBV 0 X.T) := by
  simp [BVPathOn.bvPnL, BVPathOn.integral_sigStrategyBV]

/-- Welded anchor: on the piecewise-linear bundle of a discrete path the BV PnL is the
same-alphabet snoc functional on the DISCRETE full signature.  Contrast `sigPnL`
(the delayed/Itô discrete PnL): the two are NOT equal, and no uniform difference formula
is claimed — see the file docstring for the level-two (`½Q + Adj`) and empty-word (`δ₀`)
comparisons. -/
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

/-- **The Hoff lead-lag market lift is a geometric p-rough path** — the direct instance of
R11 (`sigIntTrunc_mem_geomRoughPathOn`, Remark A.4) for the discrete Hoff PL path: it is
itself a discrete path, so its truncated signature lies in `GeomRoughPathOn`.  This is the
**discrete-route reading** of the paper's lift language — it machine-checks the sentence
after Def 2.9, "our asset price data via the Hoff lead-lag process, now regarded as a
geometric rough path"; the §2.2 lift of a general *continuous stochastic* market process
is NOT what is checked here (dual review 2026-07-29). -/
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
