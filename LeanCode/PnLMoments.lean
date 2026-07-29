import LeanCode.PnL
import LeanCode.ExpectedSig
import LeanCode.CharProof
import Mathlib.Probability.Moments.Variance

namespace LeanCode

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {d e q N : ℕ}

/-- **(2.3) 的对象:Hoff lead-lag 期望签名** E(Ẑ^LL)。 -/
noncomputable def expectedHoffSig (P : Measure (DiscretePath q (N + 1)))
    (w : FreeMonoid (Fin (q + q))) : ℝ :=
  ∫ Z, sigFull (hoffLeadLag Z) w ∂P

theorem append_addNat (u v : Fin q → ℝ) (i₀ : Fin q) :
    Fin.append u v (i₀.addNat q) = v i₀ := by
  have h : i₀.addNat q = Fin.natAdd q i₀ := by ext; simp [Nat.add_comm]
  rw [h, Fin.append_right]

theorem measurable_pts_hoff :
    Measurable fun Z : DiscretePath q (N + 1) => (hoffLeadLag Z).pts := by
  refine measurable_pi_lambda _ fun m => measurable_pi_lambda _ fun i => ?_
  refine Fin.addCases (fun i₀ => ?_) (fun i₀ => ?_) i
  · simpa [hoffLeadLag_pts, Fin.append_left] using
      measurable_pts_apply (d := q) (N := N + 1) ⟨m.val / 2, by omega⟩ i₀
  · simpa [hoffLeadLag_pts, Fin.append_right, append_addNat] using
      measurable_pts_apply (d := q) (N := N + 1) ⟨m.val / 2 + 1 + m.val % 2, by omega⟩ i₀

theorem measurable_hoffLeadLag :
    Measurable (hoffLeadLag : DiscretePath q (N + 1) → DiscretePath (q + q) (2 * N)) := by
  refine measurable_iff_comap_le.mpr ?_
  refine le_trans (le_of_eq ?_) (measurable_iff_comap_le.mp measurable_pts_hoff)
  show MeasurableSpace.comap hoffLeadLag
      (MeasurableSpace.comap DiscretePath.pts inferInstance) = _
  rw [show (fun Z : DiscretePath q (N + 1) => (hoffLeadLag Z).pts)
        = DiscretePath.pts ∘ hoffLeadLag from rfl,
      MeasurableSpace.comap_comp]

theorem measurable_sigFull_hoff (w : FreeMonoid (Fin (q + q))) :
    Measurable fun Z : DiscretePath q (N + 1) => sigFull (hoffLeadLag Z) w :=
  (measurable_sigFull_coeff w).comp measurable_hoffLeadLag

/-- A finite word functional commutes with coefficientwise integration. -/
theorem integral_pairL (P : Measure (DiscretePath q (N + 1)))
    (a : SigDual (q + q))
    (F : DiscretePath q (N + 1) → FreeMonoid (Fin (q + q)) → ℝ)
    (hint : ∀ w, Integrable (fun Z => F Z w) P) :
    ∫ Z, pairL a (F Z) ∂P = pairL a (fun w => ∫ Z, F Z w ∂P) := by
  classical
  simp only [pairL, Finsupp.sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro w hw
    exact MeasureTheory.integral_const_mul (a w) (fun Z => F Z w)
  · intro w hw
    exact (hint w).const_mul (a w)

theorem measurable_sigPnL (l : Fin d → SigDual q) (A : Fin d → Fin q) :
    Measurable fun Z : DiscretePath q (N + 1) => sigPnL l A Z := by
  classical
  simp only [sigPnL_eq_hoffSig]
  exact Finset.measurable_sum _ fun m _ => by
    simp only [pairL, Finsupp.sum]
    exact Finset.measurable_sum _ fun w _ =>
      measurable_const.mul (measurable_sigFull_hoff w)

theorem integrable_sigPnL (P : Measure (DiscretePath q (N + 1)))
    (hint : ∀ w, Integrable (fun Z => sigFull (hoffLeadLag Z) w) P)
    (l : Fin d → SigDual q) (A : Fin d → Fin q) :
    Integrable (fun Z => sigPnL l A Z) P := by
  classical
  simp only [sigPnL_eq_hoffSig]
  exact integrable_finsetSum _ fun m _ => by
    simp only [pairL, Finsupp.sum]
    exact integrable_finsetSum _ fun w _ =>
      (hint w).const_mul ((shiftOp (A m) (l m)) w)

/-- **Discrete Thm 2.11, expectation form (paper's (2.3))**: the expected PnL is a linear
functional on the expected Hoff lead-lag signature.
`hint` (every-word integrability = the full expected Hoff signature exists coefficientwise)
is the natural discrete reading of the paper's implicit moment assumption behind writing
`E(Ẑ^{LL,<∞})`; it is a SUFFICIENT condition, stronger than minimal (a given finitely
supported `ℓ` only needs the finitely many words it reads) — review note 2026-07-29. -/
theorem expected_sigPnL (P : Measure (DiscretePath q (N + 1))) [IsProbabilityMeasure P]
    (hint : ∀ w, Integrable (fun Z => sigFull (hoffLeadLag Z) w) P)
    (l : Fin d → SigDual q) (A : Fin d → Fin q) :
    ∫ Z, sigPnL l A Z ∂P
      = ∑ m : Fin d, pairL (shiftOp (A m) (l m)) (expectedHoffSig P) := by
  classical
  simp only [sigPnL_eq_hoffSig]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [integral_pairL P (shiftOp (A m) (l m))
      (fun Z => sigFull (hoffLeadLag Z)) hint]
    rfl
  · intro m hm
    simp only [pairL, Finsupp.sum]
    exact integrable_finsetSum _ fun w _ =>
      (hint w).const_mul ((shiftOp (A m) (l m)) w)

/-- Pointwise shuffle expansion of the squared PnL — Lem A.8 (`sig_isSigChar`) applied to
the Hoff path (which is itself a discrete path). -/
theorem sigPnL_sq (l : Fin d → SigDual q) (A : Fin d → Fin q)
    (Z : DiscretePath q (N + 1)) :
    (sigPnL l A Z) ^ 2
      = ∑ m : Fin d, ∑ n : Fin d,
          pairL (shuffleAlg (shiftOp (A m) (l m)) (shiftOp (A n) (l n)))
            (sigFull (hoffLeadLag Z)) := by
  rw [sigPnL_eq_hoffSig, pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  exact pairL_shuffleAlg (sig_isSigChar (hoffLeadLag Z))
    (shiftOp (A m) (l m)) (shiftOp (A n) (l n))

/-- **Discrete Lem 2.12 (Variance of the sig-trading PnL)** — paper's double-sum form,
verbatim: `Var = ∑_{m,n} [⟨ℓ_m f(m) ⧢ ℓ_n f(n), E S⟩ −
⟨ℓ_m f(m), E S⟩⟨ℓ_n f(n), E S⟩]`. -/
theorem variance_sigPnL (P : Measure (DiscretePath q (N + 1))) [IsProbabilityMeasure P]
    (hint : ∀ w, Integrable (fun Z => sigFull (hoffLeadLag Z) w) P)
    (l : Fin d → SigDual q) (A : Fin d → Fin q) :
    variance (fun Z => sigPnL l A Z) P
      = ∑ m : Fin d, ∑ n : Fin d,
          (pairL (shuffleAlg (shiftOp (A m) (l m)) (shiftOp (A n) (l n)))
              (expectedHoffSig P)
            - pairL (shiftOp (A m) (l m)) (expectedHoffSig P)
              * pairL (shiftOp (A n) (l n)) (expectedHoffSig P)) := by
  classical
  have hVmeas := measurable_sigPnL (N := N) l A
  have hpairInt (a : SigDual (q + q)) :
      Integrable (fun Z : DiscretePath q (N + 1) =>
        pairL a (sigFull (hoffLeadLag Z))) P := by
    simp only [pairL, Finsupp.sum]
    exact integrable_finsetSum _ fun w _ => (hint w).const_mul (a w)
  have hV2int : Integrable (fun Z => (sigPnL l A Z) ^ 2) P := by
    simp only [sigPnL_sq]
    exact integrable_finsetSum _ fun m _ =>
      integrable_finsetSum _ fun n _ =>
        hpairInt
          (shuffleAlg (shiftOp (A m) (l m)) (shiftOp (A n) (l n)))
  have hL2 : MemLp (fun Z => sigPnL l A Z) 2 P :=
    (memLp_two_iff_integrable_sq hVmeas.aestronglyMeasurable).mpr hV2int
  have hEV2 :
      ∫ Z, (sigPnL l A Z) ^ 2 ∂P
        = ∑ m : Fin d, ∑ n : Fin d,
            pairL (shuffleAlg (shiftOp (A m) (l m)) (shiftOp (A n) (l n)))
              (expectedHoffSig P) := by
    simp only [sigPnL_sq]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro m hm
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro n hn
        rw [integral_pairL P
          (shuffleAlg (shiftOp (A m) (l m)) (shiftOp (A n) (l n)))
          (fun Z => sigFull (hoffLeadLag Z)) hint]
        rfl
      · intro n hn
        exact hpairInt
          (shuffleAlg (shiftOp (A m) (l m)) (shiftOp (A n) (l n)))
    · intro m hm
      exact integrable_finsetSum _ fun n _ =>
        hpairInt
          (shuffleAlg (shiftOp (A m) (l m)) (shiftOp (A n) (l n)))
  rw [ProbabilityTheory.variance_eq_sub hL2]
  simp only [Pi.pow_apply]
  rw [hEV2, expected_sigPnL P hint l A, pow_two, Finset.sum_mul_sum]
  simp only [Finset.sum_sub_distrib]

@[simp] theorem expectedHoffSig_dirac (X : DiscretePath q (N + 1))
    (w : FreeMonoid (Fin (q + q))) :
    expectedHoffSig (Measure.dirac X) w = sigFull (hoffLeadLag X) w := by
  exact integral_dirac' _ _ (measurable_sigFull_hoff w).stronglyMeasurable

/-- Sanity: under a Dirac law the paper's variance formula collapses to `0` — exactly the
shuffle character property. -/
example (X : DiscretePath q (N + 1)) (l : Fin d → SigDual q) (A : Fin d → Fin q) :
    variance (fun Z => sigPnL l A Z) (Measure.dirac X) = 0 := by
  classical
  have hint : ∀ w, Integrable
      (fun Z : DiscretePath q (N + 1) => sigFull (hoffLeadLag Z) w)
      (Measure.dirac X) := by
    intro w
    exact integrable_dirac' (measurable_sigFull_hoff w).stronglyMeasurable (by simp)
  rw [variance_sigPnL (Measure.dirac X) hint l A]
  apply Finset.sum_eq_zero
  intro m hm
  apply Finset.sum_eq_zero
  intro n hn
  have hES : expectedHoffSig (Measure.dirac X) = sigFull (hoffLeadLag X) := by
    funext w
    exact expectedHoffSig_dirac X w
  rw [hES, ← pairL_shuffleAlg (sig_isSigChar (hoffLeadLag X))]
  exact sub_self _

/-- (2.3) in Def 2.6 **coordinate & path-law packaging**: the law is the pushforward of `P`
under `ω ↦ marketFactorAt (τ ω) (X ω) (F ω)`, and assets occupy `assetCoord e`.  This carries
Def 2.6's construction `Ẑ = (t, X, f)` and its induced path-space distribution — which is all
that (2.3)–(2.5) depend on.  NOT formalised here (review note 2026-07-29): the filtration
structure `F^X ⊆ F^Z`, adaptedness/predictability, `Z₀ = (0,1,1)`, and a deterministic
increasing time grid — these belong to the stochastic citation boundary (`PHASE_D.md` §4);
discrete predictability itself is structural in `sigStrategy` (prefix dependence only). -/
theorem expected_sigPnL_marketFactor {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → Fin (N + 1 + 1) → ℝ)
    (X : Ω → DiscretePath d (N + 1)) (F : Ω → DiscretePath e (N + 1))
    (hmarket : AEMeasurable (fun ω => marketFactorAt (τ ω) (X ω) (F ω)) P)
    (hint : ∀ w, Integrable
      (fun Z : DiscretePath (d + e + 1) (N + 1) => sigFull (hoffLeadLag Z) w)
      (P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω)))
    (l : Fin d → SigDual (d + e + 1)) :
    ∫ Z, sigPnL l (assetCoord e) Z
        ∂(P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω))
      = ∑ m : Fin d,
          pairL (shiftOp (assetCoord e m) (l m))
            (expectedHoffSig
              (P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω))) := by
  letI : IsProbabilityMeasure
      (P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω)) :=
    Measure.isProbabilityMeasure_map hmarket
  exact expected_sigPnL _ hint l (assetCoord e)

/-- Lemma 2.12 in Def 2.6 **coordinate & path-law packaging**, with the same induced market
law (same scope note as `expected_sigPnL_marketFactor`). -/
theorem variance_sigPnL_marketFactor {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → Fin (N + 1 + 1) → ℝ)
    (X : Ω → DiscretePath d (N + 1)) (F : Ω → DiscretePath e (N + 1))
    (hmarket : AEMeasurable (fun ω => marketFactorAt (τ ω) (X ω) (F ω)) P)
    (hint : ∀ w, Integrable
      (fun Z : DiscretePath (d + e + 1) (N + 1) => sigFull (hoffLeadLag Z) w)
      (P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω)))
    (l : Fin d → SigDual (d + e + 1)) :
    variance (fun Z => sigPnL l (assetCoord e) Z)
        (P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω))
      = ∑ m : Fin d, ∑ n : Fin d,
          (pairL
              (shuffleAlg
                (shiftOp (assetCoord e m) (l m))
                (shiftOp (assetCoord e n) (l n)))
              (expectedHoffSig
                (P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω)))
            - pairL (shiftOp (assetCoord e m) (l m))
                (expectedHoffSig
                  (P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω)))
              * pairL (shiftOp (assetCoord e n) (l n))
                (expectedHoffSig
                  (P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω)))) := by
  letI : IsProbabilityMeasure
      (P.map fun ω => marketFactorAt (τ ω) (X ω) (F ω)) :=
    Measure.isProbabilityMeasure_map hmarket
  exact variance_sigPnL _ hint l (assetCoord e)

end LeanCode
