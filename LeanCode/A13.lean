import LeanCode.A91
import LeanCode.CharProof
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Theorem A.13, discrete version: universal approximation by signature functionals

This file proves the finite-dimensional discrete mirror of the citation-boundary axiom
`sig_universalApprox` (which remains unchanged in `Signature.lean`).  Label correction
(audit 2026-08-07): that axiom is NOT a continuous-path statement — it too quantifies over
families of `DiscretePath d N`; it differs from the theorem below by taking an abstract
compact parameter space and a factorization hypothesis instead of our concrete path-space
topology.  The continuous-path A.13 of [LLN13] itself has no Lean object.  The approximation family
uses the time-augmented signature: an unaugmented signature is translation invariant and does
not separate discrete paths.  We therefore work on a compact set of paths with one common
initial point and use the fixed strictly increasing clock `τ k = k`.

The precise obligation boundary is: fixed segment count `N`, common initial point (uniqueness
only holds up to translation without it), and time augmentation.  Within that boundary the
result below is a proof, not a literature axiom.
-/

namespace LeanCode

open Set
open scoped BigOperators

variable {d N : ℕ}

attribute [local instance] Classical.propDecidable

/-- A finite linear functional of the time-augmented full signature, with node clock
`τ k = k`. -/
noncomputable def sigFunctional (ℓ : FreeMonoid (Fin (d + 1)) →₀ ℝ)
    (X : DiscretePath d N) : ℝ :=
  pairL ℓ (sigFull (timeAugAt (fun k => (k : ℝ)) X))

private theorem a13_coeff_finsetSum {e : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → TensorAlg e) (w : FreeMonoid (Fin e)) :
    (∑ i ∈ s, A i) w = ∑ i ∈ s, A i w :=
  Finsupp.finsetSum_apply s A w

private theorem a13_coeff_smul {e : ℕ} (c : ℝ) (A : TensorAlg e)
    (w : FreeMonoid (Fin e)) :
    (c • A) w = c * A w :=
  Finsupp.smul_apply c A w

private theorem a13_letterSum_apply {e : ℕ} (v : Fin e → ℝ)
    (w : FreeMonoid (Fin e)) :
    letterSum v w = ∑ i, if FreeMonoid.of i = w then v i else 0 := by
  classical
  rw [letterSum, a13_coeff_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [MonoidAlgebra.single_apply]

private theorem a13_segExp_apply {e : ℕ} (v : Fin e → ℝ) (M : ℕ)
    (w : FreeMonoid (Fin e)) :
    segExp v M w =
      ∑ n ∈ Finset.range (M + 1), (n.factorial : ℝ)⁻¹ * (letterSum v ^ n) w := by
  rw [segExp, a13_coeff_finsetSum]
  apply Finset.sum_congr rfl
  intro n _
  rw [a13_coeff_smul]

private theorem a13_coeff_mul_split {e : ℕ} (A B : TensorAlg e)
    (w : FreeMonoid (Fin e)) :
    (A * B) w = ∑ k ∈ Finset.range ((FreeMonoid.toList w).length + 1),
      A (FreeMonoid.ofList ((FreeMonoid.toList w).take k)) *
        B (FreeMonoid.ofList ((FreeMonoid.toList w).drop k)) := by
  classical
  let L := FreeMonoid.toList w
  let f : ℕ → FreeMonoid (Fin e) × FreeMonoid (Fin e) := fun k =>
    (FreeMonoid.ofList (L.take k), FreeMonoid.ofList (L.drop k))
  let S := (Finset.range (L.length + 1)).image f
  have hf : ∀ k₁ ∈ Finset.range (L.length + 1), ∀ k₂ ∈ Finset.range (L.length + 1),
      f k₁ = f k₂ → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ h
    have ht := congrArg (fun p => (FreeMonoid.toList p.1).length) h
    simp only [f, FreeMonoid.toList_ofList, List.length_take] at ht
    simp only [Finset.mem_range] at hk₁ hk₂
    omega
  have hs : ∀ p, p ∈ S ↔ p.1 * p.2 = w := by
    intro p
    constructor
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
      apply FreeMonoid.toList.injective
      simp [f, L, List.take_append_drop]
    · intro hp
      have hlist : FreeMonoid.toList p.1 ++ FreeMonoid.toList p.2 = L := by
        simpa [L, FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hp
      let k := (FreeMonoid.toList p.1).length
      have hk : k ∈ Finset.range (L.length + 1) := by
        simp only [Finset.mem_range, k]
        rw [← hlist, List.length_append]
        omega
      apply Finset.mem_image.mpr
      refine ⟨k, hk, ?_⟩
      apply Prod.ext
      · apply FreeMonoid.toList.injective
        simp only [f, FreeMonoid.toList_ofList, k]
        rw [← hlist, List.take_left]
      · apply FreeMonoid.toList.injective
        simp only [f, FreeMonoid.toList_ofList, k]
        rw [← hlist, List.drop_left]
  rw [MonoidAlgebra.mul_apply_antidiagonal A B w S (fun {_} => hs _)]
  rw [Finset.sum_image hf]

private theorem continuous_timeAug_incr_apply
    (k : Fin N) (i : Fin (d + 1)) :
    Continuous fun p : Fin (N + 1) → Fin d → ℝ =>
      (timeAugAt (fun q => (q : ℝ)) (DiscretePath.mk p)).incr k i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [timeAugAt_incr_zero]
    exact continuous_const
  · simpa [timeAugAt, DiscretePath.incr, Fin.cons_succ] using
      ((continuous_apply j).comp (continuous_apply k.succ)).sub
        ((continuous_apply j).comp (continuous_apply k.castSucc))

private theorem continuous_a13_coeff_mul
    (A B : (Fin (N + 1) → Fin d → ℝ) → TensorAlg (d + 1))
    (hA : ∀ u, Continuous fun p => A p u)
    (hB : ∀ u, Continuous fun p => B p u)
    (w : FreeMonoid (Fin (d + 1))) :
    Continuous fun p => (A p * B p) w := by
  simp_rw [a13_coeff_mul_split]
  exact continuous_finsetSum _ fun k _ =>
    (hA (FreeMonoid.ofList ((FreeMonoid.toList w).take k))).mul
      (hB (FreeMonoid.ofList ((FreeMonoid.toList w).drop k)))

private theorem continuous_a13_letterSum_coeff
    (k : Fin N) (w : FreeMonoid (Fin (d + 1))) :
    Continuous fun p : Fin (N + 1) → Fin d → ℝ =>
      letterSum ((timeAugAt (fun q => (q : ℝ)) (DiscretePath.mk p)).incr k) w := by
  classical
  simp_rw [a13_letterSum_apply]
  exact continuous_finsetSum _ fun i _ => by
    by_cases hiw : FreeMonoid.of i = w
    · simpa only [if_pos hiw] using continuous_timeAug_incr_apply (d := d) k i
    · simp only [if_neg hiw]
      exact continuous_const

private theorem continuous_a13_letterSum_pow_coeff (k : Fin N) :
    ∀ (n : ℕ) (w : FreeMonoid (Fin (d + 1))),
      Continuous fun p : Fin (N + 1) → Fin d → ℝ =>
        (letterSum ((timeAugAt (fun q => (q : ℝ)) (DiscretePath.mk p)).incr k) ^ n) w
  | 0, w => by
      simp only [pow_zero]
      exact continuous_const
  | n + 1, w => by
      simp only [pow_succ]
      exact continuous_a13_coeff_mul
        (fun p => letterSum
          ((timeAugAt (fun q => (q : ℝ)) (DiscretePath.mk p)).incr k) ^ n)
        (fun p => letterSum
          ((timeAugAt (fun q => (q : ℝ)) (DiscretePath.mk p)).incr k))
        (continuous_a13_letterSum_pow_coeff k n)
        (continuous_a13_letterSum_coeff k) w

private theorem continuous_a13_segExp_coeff (k : Fin N) (M : ℕ)
    (w : FreeMonoid (Fin (d + 1))) :
    Continuous fun p : Fin (N + 1) → Fin d → ℝ =>
      segExp ((timeAugAt (fun q => (q : ℝ)) (DiscretePath.mk p)).incr k) M w := by
  simp_rw [a13_segExp_apply]
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul (continuous_a13_letterSum_pow_coeff k n w)

private theorem continuous_a13_segExp_list_prod_coeff
    (L : List (Fin N)) (M : ℕ) :
    ∀ w : FreeMonoid (Fin (d + 1)),
      Continuous fun p : Fin (N + 1) → Fin d → ℝ =>
        (L.map fun k =>
          segExp ((timeAugAt (fun q => (q : ℝ)) (DiscretePath.mk p)).incr k) M).prod w := by
  induction L with
  | nil =>
      intro w
      simp only [List.map_nil, List.prod_nil]
      exact continuous_const
  | cons k L ih =>
      intro w
      simp only [List.map_cons, List.prod_cons]
      exact continuous_a13_coeff_mul
        (fun p => segExp
          ((timeAugAt (fun q => (q : ℝ)) (DiscretePath.mk p)).incr k) M)
        (fun p => (L.map fun j =>
          segExp ((timeAugAt (fun q => (q : ℝ)) (DiscretePath.mk p)).incr j) M).prod)
        (continuous_a13_segExp_coeff k M) ih w

/-- Every coefficient of the time-augmented signature is continuous in the finitely many
node values. -/
theorem continuous_sigFull_timeAug_coeff (w : FreeMonoid (Fin (d + 1))) :
    Continuous fun p : Fin (N + 1) → Fin d → ℝ =>
      sigFull (timeAugAt (fun k => (k : ℝ)) ⟨p⟩) w := by
  simpa only [sigFull, sigTrunc] using
    continuous_a13_segExp_list_prod_coeff (d := d) (List.finRange N)
      (FreeMonoid.length w) w

private theorem pairL_add (ℓ₁ ℓ₂ : SigDual d) (S : FreeMonoid (Fin d) → ℝ) :
    pairL (ℓ₁ + ℓ₂) S = pairL ℓ₁ S + pairL ℓ₂ S := by
  simpa [pairL, Finsupp.linearCombination_apply] using
    map_add (Finsupp.linearCombination ℝ S) ℓ₁ ℓ₂

/-- A finite signature functional is continuous in the node values. -/
theorem continuous_sigFunctional (ℓ : FreeMonoid (Fin (d + 1)) →₀ ℝ) :
    Continuous fun p : Fin (N + 1) → Fin d → ℝ =>
      sigFunctional ℓ (DiscretePath.mk p) := by
  classical
  simpa [sigFunctional, pairL, Finsupp.sum] using
    continuous_finsetSum ℓ.support fun w _ =>
      continuous_const.mul (continuous_sigFull_timeAug_coeff (N := N) w)

/-- The continuous function on `K` represented by a finite time-augmented signature
functional. -/
noncomputable def sigContinuousMap
    (K : Set (Fin (N + 1) → Fin d → ℝ))
    (ℓ : FreeMonoid (Fin (d + 1)) →₀ ℝ) : C(↥K, ℝ) :=
  ⟨fun x => sigFunctional ℓ (DiscretePath.mk (x : Fin (N + 1) → Fin d → ℝ)),
    (continuous_sigFunctional ℓ).comp continuous_subtype_val⟩

/-- The time-augmented signature functionals form a real subalgebra of `C(K, ℝ)`.
Multiplicative closure is exactly the proved shuffle identity A.8 (`lemA8_sig`). -/
noncomputable def sigSubalgebra
    (K : Set (Fin (N + 1) → Fin d → ℝ)) : Subalgebra ℝ C(↥K, ℝ) where
  carrier := {f | ∃ ℓ, f = sigContinuousMap K ℓ}
  mul_mem' := by
    rintro f g ⟨ℓ₁, rfl⟩ ⟨ℓ₂, rfl⟩
    refine ⟨shuffleAlg ℓ₁ ℓ₂, ?_⟩
    ext x
    simpa only [ContinuousMap.mul_apply, sigContinuousMap, ContinuousMap.coe_mk,
      sigFunctional] using
      lemA8_sig
        (timeAugAt (fun k => (k : ℝ))
          (DiscretePath.mk (x : Fin (N + 1) → Fin d → ℝ))) ℓ₁ ℓ₂
  add_mem' := by
    rintro f g ⟨ℓ₁, rfl⟩ ⟨ℓ₂, rfl⟩
    refine ⟨ℓ₁ + ℓ₂, ?_⟩
    ext x
    simpa only [ContinuousMap.add_apply, sigContinuousMap, ContinuousMap.coe_mk,
      sigFunctional] using
      (pairL_add ℓ₁ ℓ₂
        (sigFull (timeAugAt (fun k => (k : ℝ))
          (DiscretePath.mk (x : Fin (N + 1) → Fin d → ℝ))))).symm
  algebraMap_mem' := by
    intro c
    refine ⟨Finsupp.single 1 c, ?_⟩
    ext x
    simp only [algebraMap_apply, smul_eq_mul, mul_one, sigContinuousMap,
      ContinuousMap.coe_mk, sigFunctional, pairL_single, sig_unital_full]

/-- On a set of node arrays with a common initial point, the time-augmented signature
functionals separate points.  The separating word is obtained by contraposition from
`timeAug_sig_determines`. -/
theorem sigSubalgebra_separatesPoints
    (K : Set (Fin (N + 1) → Fin d → ℝ)) (x₀ : Fin d → ℝ)
    (hK : ∀ p ∈ K, p 0 = x₀) :
    (sigSubalgebra K).SeparatesPoints := by
  intro x y hxy
  let X : DiscretePath d N := DiscretePath.mk (x : Fin (N + 1) → Fin d → ℝ)
  let Y : DiscretePath d N := DiscretePath.mk (y : Fin (N + 1) → Fin d → ℝ)
  have hXY : X ≠ Y := by
    intro h
    apply hxy
    apply Subtype.ext
    exact congrArg DiscretePath.pts h
  have hτ : StrictMono (fun k : Fin (N + 1) => (k : ℝ)) := by
    intro a b hab
    change (a.val : ℝ) < (b.val : ℝ)
    exact_mod_cast hab
  have hstart : X.pts 0 = Y.pts 0 := by
    change (x : Fin (N + 1) → Fin d → ℝ) 0 =
      (y : Fin (N + 1) → Fin d → ℝ) 0
    rw [hK (x : Fin (N + 1) → Fin d → ℝ) x.property,
      hK (y : Fin (N + 1) → Fin d → ℝ) y.property]
  have hnall :
      ¬ ∀ w, sigFull (timeAugAt (fun k => (k : ℝ)) X) w =
        sigFull (timeAugAt (fun k => (k : ℝ)) Y) w := by
    intro hs
    exact hXY (timeAug_sig_determines X Y (fun k => (k : ℝ)) hτ hstart hs)
  push Not at hnall
  obtain ⟨w, hw⟩ := hnall
  refine ⟨fun z => sigContinuousMap K (Finsupp.single w 1) z, ?_, ?_⟩
  · refine ⟨sigContinuousMap K (Finsupp.single w 1), ?_, rfl⟩
    exact ⟨Finsupp.single w 1, rfl⟩
  · simpa [sigContinuousMap, sigFunctional, X, Y] using hw

/-- **Theorem A.13 (discrete version, proved).** On a compact family of `N`-segment
discrete paths with a common initial point, every continuous real functional is uniformly
approximated by a finite linear functional of the full time-augmented signature.

The continuous-path A.13 remains the cited axiom `sig_universalApprox` and is not modified
here.  This theorem is its axiom-free finite-dimensional mirror; its exact obligation boundary
is the common initial point (signatures otherwise determine paths only up to translation), time
augmentation, and fixed segment count `N`. -/
theorem discrete_universalApprox
    (K : Set (Fin (N + 1) → Fin d → ℝ)) (hK : IsCompact K) (x₀ : Fin d → ℝ)
    (h0 : ∀ p ∈ K, p 0 = x₀) (φ : C(↥K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : FreeMonoid (Fin (d + 1)) →₀ ℝ, ∀ x : ↥K,
      |φ x - sigFunctional ℓ ⟨(x : Fin (N + 1) → Fin d → ℝ)⟩| < ε := by
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  obtain ⟨g, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      (sigSubalgebra K) (sigSubalgebra_separatesPoints K x₀ h0)
      (fun x => φ x) φ.continuous ε hε
  have hgmem := g.property
  change ∃ ℓ, (g : C(↥K, ℝ)) = sigContinuousMap K ℓ at hgmem
  obtain ⟨ℓ, hℓ⟩ := hgmem
  refine ⟨ℓ, fun x => ?_⟩
  have hℓx := DFunLike.congr_fun hℓ x
  rw [abs_sub_comm]
  simpa only [hℓx, sigContinuousMap, ContinuousMap.coe_mk, Real.norm_eq_abs] using hg x

end LeanCode
