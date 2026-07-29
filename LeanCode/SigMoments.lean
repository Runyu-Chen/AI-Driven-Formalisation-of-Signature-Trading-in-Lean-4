import LeanCode.PnLMoments

namespace LeanCode

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {d q M N : ℕ}

/-- Truncated word index `W^M`: words of length ≤ M (paper's Example 2.1 index set). -/
def TWord (q M : ℕ) := {w : FreeMonoid (Fin q) // (FreeMonoid.toList w).length ≤ M}

noncomputable instance : Fintype (TWord q M) := by
  classical
  apply Fintype.subtype ((Finset.range (M + 1)).biUnion
    (fun k => (Finset.univ : Finset (List.Vector (Fin q) k)).image
      (fun v => (FreeMonoid.ofList v.toList : FreeMonoid (Fin q)))))
  intro w
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨k, hk, v, rfl⟩
    simp [FreeMonoid.toList_ofList, v.toList_length]
    omega
  · intro hw
    refine ⟨(FreeMonoid.toList w).length, by omega,
      ⟨FreeMonoid.toList w, rfl⟩, ?_⟩
    simp [List.Vector.toList]

noncomputable instance : DecidableEq (TWord q M) := by
  classical
  intro a b
  exact decidable_of_iff (a.val = b.val) Subtype.ext_iff.symm

/-- Assemble a coefficient vector into per-asset functionals:
`ℓ_m = ∑_{w ∈ W^M} x_{(m,w)} · e_w` (truncated signature trading strategy, Thm 3.1). -/
noncomputable def assemble (x : Fin d × TWord q M → ℝ) (m : Fin d) : SigDual q :=
  ∑ w : TWord q M, Finsupp.single w.val (x (m, w))

/-- **(3.2) Signature PnL attribution vector** `μ^sig_{(m,w)} = ⟨wf(m), E(Ẑ^LL)⟩`. -/
noncomputable def sigMean (P : Measure (DiscretePath q (N + 1))) (A : Fin d → Fin q)
    (i : Fin d × TWord q M) : ℝ :=
  expectedHoffSig P (shiftWord q (A i.1) i.2.val)

/-- **(3.3) Signature PnL covariance matrix**
`Σ^sig_{(m,w),(n,v)} = ⟨wf(m) ⧢ vf(n), E(Ẑ^LL)⟩ − μ^sig_{(m,w)}·μ^sig_{(n,v)}`. -/
noncomputable def sigCov (P : Measure (DiscretePath q (N + 1))) (A : Fin d → Fin q) :
    Matrix (Fin d × TWord q M) (Fin d × TWord q M) ℝ :=
  fun i j =>
    pairL (shuffleSingle (shiftWord q (A i.1) i.2.val) (shiftWord q (A j.1) j.2.val))
      (expectedHoffSig P)
    - sigMean P A i * sigMean P A j

/-- Coefficient readout: `⟨assemble x m, e_w⟩ = x (m, w)`. -/
theorem assemble_apply (x : Fin d × TWord q M → ℝ) (m : Fin d) (w : TWord q M) :
    assemble x m w.val = x (m, w) := by
  classical
  simp only [assemble, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single w]
  · simp
  · intro w' _ hw'
    have hval : w'.val ≠ w.val := fun h => hw' (Subtype.ext h)
    simp [hval]
  · simp

theorem pairL_finset_sum {ι : Type*} (s : Finset ι) (f : ι → SigDual q)
    (Y : FreeMonoid (Fin q) → ℝ) :
    pairL (∑ i ∈ s, f i) Y = ∑ i ∈ s, pairL (f i) Y := by
  classical
  simp only [pairL]
  exact (Finsupp.sum_finsetSum_index (fun _ => by simp)
    (fun _ _ _ => by ring)).symm

theorem shiftOp_finset_sum {ι : Type*} (a : Fin q) (s : Finset ι) (f : ι → SigDual q) :
    shiftOp a (∑ i ∈ s, f i) = ∑ i ∈ s, shiftOp a (f i) := by
  exact Finsupp.mapDomain_finsetSum

theorem shiftOp_single (a : Fin q) (w : FreeMonoid (Fin q)) (c : ℝ) :
    shiftOp a (Finsupp.single w c) = Finsupp.single (shiftWord q a w) c := by
  exact Finsupp.mapDomain_single

/-- **Connection C1**: the expected PnL of the assembled strategy is `μ^sig ⬝ᵥ x`. -/
theorem expected_sigPnL_assemble (P : Measure (DiscretePath q (N + 1)))
    [IsProbabilityMeasure P]
    (hint : ∀ w, Integrable (fun Z => sigFull (hoffLeadLag Z) w) P)
    (A : Fin d → Fin q) (x : Fin d × TWord q M → ℝ) :
    ∫ Z, sigPnL (assemble x) A Z ∂P = sigMean P A ⬝ᵥ x := by
  classical
  rw [expected_sigPnL P hint (assemble x) A]
  simp only [assemble, shiftOp_finset_sum, shiftOp_single, pairL_finset_sum,
    pairL_single, dotProduct, Fintype.sum_prod_type, sigMean]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- Pointwise: on ANY discrete-path signature the shuffle pairing is symmetric —
the character property factorises both sides into the same product. -/
theorem pairL_shuffleSingle_symm_sig {n' : ℕ} (Y : DiscretePath (q + q) n')
    (u v : FreeMonoid (Fin (q + q))) :
    pairL (shuffleSingle u v) (sigFull Y) = pairL (shuffleSingle v u) (sigFull Y) := by
  rw [sig_isSigChar Y u v, sig_isSigChar Y v u, mul_comm]

theorem sigCov_isSymm (P : Measure (DiscretePath q (N + 1))) [IsProbabilityMeasure P]
    (hint : ∀ w, Integrable (fun Z => sigFull (hoffLeadLag Z) w) P)
    (A : Fin d → Fin q) : (sigCov P A (M := M)).IsSymm := by
  classical
  have hshuffle (u v : FreeMonoid (Fin (q + q))) :
      pairL (shuffleSingle u v) (expectedHoffSig P) =
        pairL (shuffleSingle v u) (expectedHoffSig P) := by
    calc
      pairL (shuffleSingle u v) (expectedHoffSig P) =
          ∫ Z, pairL (shuffleSingle u v) (sigFull (hoffLeadLag Z)) ∂P := by
            exact (integral_pairL P (shuffleSingle u v)
              (fun Z => sigFull (hoffLeadLag Z)) hint).symm
      _ = ∫ Z, pairL (shuffleSingle v u) (sigFull (hoffLeadLag Z)) ∂P := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun Z =>
              pairL_shuffleSingle_symm_sig (hoffLeadLag Z) u v
      _ = pairL (shuffleSingle v u) (expectedHoffSig P) := by
            exact integral_pairL P (shuffleSingle v u)
              (fun Z => sigFull (hoffLeadLag Z)) hint
  apply Matrix.ext
  intro i j
  simp only [Matrix.transpose_apply, sigCov]
  rw [hshuffle]
  ring

theorem shuffleAlg_single_single {r : ℕ} (u v : FreeMonoid (Fin r)) (c c' : ℝ) :
    shuffleAlg (Finsupp.single u c) (Finsupp.single v c') =
      (c * c') • shuffleSingle u v := by
  classical
  simp [shuffleAlg, Finsupp.sum_single_index]

theorem shuffleAlg_add_left (a b c : SigDual q) :
    shuffleAlg (a + b) c = shuffleAlg a c + shuffleAlg b c := by
  classical
  simp only [shuffleAlg]
  apply Finsupp.sum_add_index'
  · intro u
    simp
  · intro u ca cb
    simp_rw [add_mul, add_smul]
    exact Finsupp.sum_add

theorem shuffleAlg_add_right (a b c : SigDual q) :
    shuffleAlg a (b + c) = shuffleAlg a b + shuffleAlg a c := by
  classical
  simp only [shuffleAlg]
  rw [← Finsupp.sum_add]
  apply Finsupp.sum_congr
  intro u _
  apply Finsupp.sum_add_index'
  · intro v
    simp
  · intro v cb cc
    simp [mul_add, add_smul]

theorem shuffleAlg_sum_left {ι : Type*} (s : Finset ι) (f : ι → SigDual q)
    (b : SigDual q) :
    shuffleAlg (∑ i ∈ s, f i) b = ∑ i ∈ s, shuffleAlg (f i) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shuffleAlg]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, shuffleAlg_add_left, ih]

theorem shuffleAlg_sum_right {ι : Type*} (a : SigDual q) (s : Finset ι)
    (f : ι → SigDual q) :
    shuffleAlg a (∑ i ∈ s, f i) = ∑ i ∈ s, shuffleAlg a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shuffleAlg]
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, shuffleAlg_add_right, ih]

theorem pairL_shuffleAlg_single_sums {ι κ : Type*}
    (s : Finset ι) (t : Finset κ)
    (u : ι → FreeMonoid (Fin q)) (v : κ → FreeMonoid (Fin q))
    (c : ι → ℝ) (c' : κ → ℝ) (Y : FreeMonoid (Fin q) → ℝ) :
    pairL
        (shuffleAlg
          (∑ i ∈ s, Finsupp.single (u i) (c i))
          (∑ j ∈ t, Finsupp.single (v j) (c' j)))
        Y =
      ∑ i ∈ s, ∑ j ∈ t,
        (c i * c' j) * pairL (shuffleSingle (u i) (v j)) Y := by
  classical
  rw [shuffleAlg_sum_left, pairL_finset_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [shuffleAlg_sum_right, pairL_finset_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [shuffleAlg_single_single, pairL_smul]

/-- **Connection C2**: the variance of the assembled strategy is the quadratic form of
`Σ^sig`. -/
theorem variance_sigPnL_assemble (P : Measure (DiscretePath q (N + 1)))
    [IsProbabilityMeasure P]
    (hint : ∀ w, Integrable (fun Z => sigFull (hoffLeadLag Z) w) P)
    (A : Fin d → Fin q) (x : Fin d × TWord q M → ℝ) :
    variance (fun Z => sigPnL (assemble x) A Z) P
      = x ⬝ᵥ (sigCov P A).mulVec x := by
  classical
  have hshift (m : Fin d) :
      shiftOp (A m) (assemble x m) =
        ∑ w : TWord q M,
          Finsupp.single (shiftWord q (A m) w.val) (x (m, w)) := by
    simp only [assemble, shiftOp_finset_sum, shiftOp_single]
  have hlinear (m : Fin d) :
      pairL (shiftOp (A m) (assemble x m)) (expectedHoffSig P) =
        ∑ w : TWord q M, x (m, w) * sigMean P A (m, w) := by
    rw [hshift, pairL_finset_sum]
    simp only [pairL_single, sigMean]
  have hshuffle (m n : Fin d) :
      pairL
          (shuffleAlg (shiftOp (A m) (assemble x m))
            (shiftOp (A n) (assemble x n)))
          (expectedHoffSig P) =
        ∑ w : TWord q M, ∑ v : TWord q M,
          (x (m, w) * x (n, v)) *
            pairL
              (shuffleSingle (shiftWord q (A m) w.val)
                (shiftWord q (A n) v.val))
              (expectedHoffSig P) := by
    rw [hshift, hshift]
    exact pairL_shuffleAlg_single_sums Finset.univ Finset.univ
      (fun w : TWord q M => shiftWord q (A m) w.val)
      (fun v : TWord q M => shiftWord q (A n) v.val)
      (fun w => x (m, w)) (fun v => x (n, v)) (expectedHoffSig P)
  calc
    variance (fun Z => sigPnL (assemble x) A Z) P =
        ∑ m : Fin d, ∑ n : Fin d,
          (pairL
              (shuffleAlg (shiftOp (A m) (assemble x m))
                (shiftOp (A n) (assemble x n)))
              (expectedHoffSig P)
            - pairL (shiftOp (A m) (assemble x m)) (expectedHoffSig P)
              * pairL (shiftOp (A n) (assemble x n)) (expectedHoffSig P)) :=
      variance_sigPnL P hint (assemble x) A
    _ = ∑ m : Fin d, ∑ n : Fin d,
          ∑ w : TWord q M, ∑ v : TWord q M,
            x (m, w) * x (n, v) *
              (pairL
                  (shuffleSingle (shiftWord q (A m) w.val)
                    (shiftWord q (A n) v.val))
                  (expectedHoffSig P)
                - sigMean P A (m, w) * sigMean P A (n, v)) := by
      apply Finset.sum_congr rfl
      intro m _
      apply Finset.sum_congr rfl
      intro n _
      rw [hshuffle, hlinear, hlinear, Finset.sum_mul_sum]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro w _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = x ⬝ᵥ (sigCov P A).mulVec x := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Finset.mul_sum, sigCov]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro w _
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro v _
      ring

/-- **Σ^sig is positive semidefinite** — a THEOREM, not an assumption: the quadratic form
is a variance (C2), and variances are nonnegative.  (The paper only ever *assumes*
invertibility; semidefiniteness comes for free from probability.) -/
theorem sigCov_posSemidef (P : Measure (DiscretePath q (N + 1))) [IsProbabilityMeasure P]
    (hint : ∀ w, Integrable (fun Z => sigFull (hoffLeadLag Z) w) P)
    (A : Fin d → Fin q) : (sigCov P A (M := M)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.isHermitian_iff_isSymm.mpr (sigCov_isSymm P hint A)
  · intro x
    simp only [star_trivial]
    rw [← variance_sigPnL_assemble P hint A x]
    exact variance_nonneg _ _

/-- Under a Dirac law the covariance matrix vanishes — exactly the character property:
`⟨u ⧢ v, S⟩ = S(u)·S(v)` pointwise, so the shuffle term equals the product term. -/
@[simp] theorem sigCov_dirac (X : DiscretePath q (N + 1)) (A : Fin d → Fin q) :
    sigCov (Measure.dirac X) A (M := M) = 0 := by
  classical
  have hES : expectedHoffSig (Measure.dirac X) = sigFull (hoffLeadLag X) := by
    funext w
    exact expectedHoffSig_dirac X w
  apply Matrix.ext
  intro i j
  simp only [sigCov, sigMean, Matrix.zero_apply]
  rw [hES, sig_isSigChar]
  ring

/-- **Coverage certificate** (dual review 2026-07-30): every functional tuple supported on
words of length ≤ M — i.e. every element of the paper's truncated space `T^(M)` — is in the
range of `assemble`.  Together with `assemble_apply` (injective readout) this pins the
quantifier equivalence: Lean's "∀ coefficient vector x" = the paper's
"∀ ℓ₁, …, ℓ_d ∈ T^(M)". -/
theorem assemble_surjective (l : Fin d → SigDual q)
    (hl : ∀ m u, M < (FreeMonoid.toList u).length → l m u = 0) :
    ∃ x : Fin d × TWord q M → ℝ, ∀ m, assemble x m = l m := by
  classical
  refine ⟨fun p => l p.1 p.2.val, ?_⟩
  intro m
  apply Finsupp.ext
  intro u
  by_cases hlen : (FreeMonoid.toList u).length ≤ M
  · let w : TWord q M := ⟨u, hlen⟩
    simpa [w] using
      (assemble_apply (x := fun p : Fin d × TWord q M => l p.1 p.2.val) m w)
  · have hgt : M < (FreeMonoid.toList u).length := by omega
    rw [hl m u hgt]
    simp only [assemble, Finsupp.finsetSum_apply, Finsupp.single_apply]
    apply Finset.sum_eq_zero
    intro w _
    have hne : w.val ≠ u := by
      intro heq
      have hlenEq :
          (FreeMonoid.toList w.val).length = (FreeMonoid.toList u).length :=
        congrArg (fun v => (FreeMonoid.toList v).length) heq
      have hw := w.property
      omega
    simp [hne]

end LeanCode
