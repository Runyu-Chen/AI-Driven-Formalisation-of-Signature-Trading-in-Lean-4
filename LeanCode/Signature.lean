import Mathlib
import LeanCode.WordTensor
import LeanCode.Shuffle

/-!
# Phase B (analytic layer) — discrete path & its signature (B1–B3)

Definitions only (the "skeleton"; see `PHASE_B.md`). The geometric/PL signature is defined
via **Chen's identity**: the signature of a piecewise-linear path is the (ordered) product
of the *tensor exponentials* of its segment increments. Using the genuine iterated-integral
(piecewise-linear) branch — not raw iterated sums — is what makes the signature satisfy the
*shuffle* relation (`IsSigChar`), which is declared as an axiom downstream (Layer 2).

* `DiscretePath d N` — a path through `N+1` nodes (B1).
* `segExp` — truncated tensor exponential of one straight segment.
* `sigTrunc` / `sigCoeff` — the truncated signature `𝕏^{≤N}` and its coefficient functional
  (B2/B3).
-/

namespace LeanCode

open scoped BigOperators

variable {d N : ℕ}

/-- **B1.** A discrete path: its values at `N+1` nodes `t₀ < … < t_N`. The signature is
parametrisation-invariant, so only the node values are recorded. -/
structure DiscretePath (d N : ℕ) where
  pts : Fin (N + 1) → (Fin d → ℝ)

/-- Increment of the path across segment `k` (from node `k` to node `k+1`). -/
def DiscretePath.incr (X : DiscretePath d N) (k : Fin N) : Fin d → ℝ :=
  fun i => X.pts k.succ i - X.pts k.castSucc i

/-- Level-1 part of a vector `v ∈ ℝ^d` inside the tensor algebra: `∑ᵢ vᵢ · (letter i)`. -/
noncomputable def letterSum (v : Fin d → ℝ) : TensorAlg d :=
  ∑ i, MonoidAlgebra.single (FreeMonoid.of i) (v i)

/-- Truncated tensor exponential of one linear segment with increment `v`:
`exp_{≤M}(v) = ∑_{n=0}^M (1/n!) · v^{⊗n}` — the signature of a single straight segment. -/
noncomputable def segExp (v : Fin d → ℝ) (M : ℕ) : TensorAlg d :=
  ∑ n ∈ Finset.range (M + 1), ((n.factorial : ℝ)⁻¹) • (letterSum v) ^ n

/-- **B2/B3.** Truncated signature of a discrete path via Chen's identity: the product of the
segment exponentials, in path order. The coefficients of words of length `≤ M` are the
truncated path signature `𝕏^{≤M}`. -/
noncomputable def sigTrunc (X : DiscretePath d N) (M : ℕ) : TensorAlg d :=
  ((List.finRange N).map fun k => segExp (X.incr k) M).prod

/-- The signature coefficient functional `w ↦ 𝕏^w`, the input `X` to `IsSigChar` / `pairL`. -/
noncomputable def sigCoeff (X : DiscretePath d N) (M : ℕ) : FreeMonoid (Fin d) → ℝ :=
  fun w => sigTrunc X M w

/-- **Full-order signature coefficients** `w ↦ 𝕏^w` (no global truncation). Each word `w` reads
its coefficient at truncation level `|w|`, which already captures the genuine iterated-integral
value: `sigTrunc X M w` is constant for all `M ≥ |w|` (higher-degree factors of the per-segment
exponentials can only contribute words longer than `w`). This is the object on which the shuffle
/ character property is *true* (unlike the fixed-`M` truncation `sigCoeff X M`, whose product of
per-segment exponentials is **not** re-projected to total degree `≤ M`, so it only agrees with
the signature on words of length `≤ M`). -/
noncomputable def sigFull (X : DiscretePath d N) : FreeMonoid (Fin d) → ℝ :=
  fun w => sigTrunc X (FreeMonoid.length w) w

/-- Total `ℓ¹` 1-variation of a discrete path: `‖X‖₁ = ∑_k ∑_i |ΔXᵏᵢ|`. -/
def totalVar (X : DiscretePath d N) : ℝ :=
  ∑ k : Fin N, ∑ i : Fin d, |X.incr k i|

-- **B6 (Example A.3, level-1)** is now a *proved theorem* `sig_baseCase` (see below).

/-- **B7 (Lemma A.12, factorial decay).** Each signature coefficient decays factorially:
`|𝕏^w| ≤ ‖X‖₁^{|w|} / |w|!` (the `1/n!` is the volume of the order simplex). Combinatorial;
**stated as an axiom for now** (a clean proof needs tensor-level norms — provable, deferred). -/
axiom sig_factorial_bound (X : DiscretePath d N) (M : ℕ) (w : FreeMonoid (Fin d)) :
    |sigCoeff X M w| ≤ totalVar X ^ (FreeMonoid.toList w).length
      / ((FreeMonoid.toList w).length.factorial : ℝ)

/-- **B8 (Def A.11, expected signature).** Monte-Carlo / empirical expected signature over a
finite sample of paths: `𝔼[𝕏^w] ≈ (1/|s|) ∑_j 𝕏(Xⱼ)^w` (the form used in the paper's §4
numerics). A measure-theoretic `∫ · ∂μ` version can replace it once a `MeasurableSpace` on
paths is fixed. -/
noncomputable def expectedSig {ι : Type*} (s : Finset ι) (X : ι → DiscretePath d N)
    (M : ℕ) (w : FreeMonoid (Fin d)) : ℝ :=
  (s.card : ℝ)⁻¹ * ∑ j ∈ s, sigCoeff (X j) M w

/-! ## External (literature) results — declared as axioms

`A.13`, `A.9` are imported results in the paper ([LLN13], [HL10]); a Lean proof would go
through Stone–Weierstrass (subalgebra via A.8 + separation via A.9 + constants). We declare
them as axioms; see `PHASE_B.md` §6 for the would-be proof route. -/

/-- **B9 (Thm A.13, universal approximation [LLN13]).** Linear functionals of the (full-order)
signature are dense in continuous functions **that factor through the signature**: for a
continuous `φ` on a compact `K`, *provided the signature coordinates vary continuously with the
parameter* (`hcont`) and *`φ` is determined by the signature* (`hfac`), for any `ε>0` some
signature functional `ℓ` approximates `φ` uniformly.

**Both hypotheses are essential** (each was found to be needed by an independent Codex review):
- Without `hfac`: take `path` constant, `φ` non-constant — every signature functional is
  constant across `K` yet `φ` is not.
- Without `hcont`: take `path x` a single segment `0 → g(x)` with `g` injective but wild
  (e.g. `g(0)=0`, `g(x)=1/x`); then `hfac` holds yet `pairL ℓ (sigFull (path x))` is a fixed
  polynomial in `g(x)`, unbounded on the range of `g`, so it cannot approximate `φ`.
With both (+ compactness) this is genuine Stone–Weierstrass on the signature-image quotient.
The conclusion uses `sigFull`: `ℓ` is finitely supported so it already reads only finite order. -/
axiom sig_universalApprox {ι : Type*} [TopologicalSpace ι] {K : Set ι} (hK : IsCompact K)
    (path : ι → DiscretePath d N) (φ : ι → ℝ) (hφ : Continuous φ)
    (hcont : ∀ w, Continuous fun x => sigFull (path x) w)
    (hfac : ∀ x ∈ K, ∀ y ∈ K, sigFull (path x) = sigFull (path y) → φ x = φ y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : SigDual d, ∀ x ∈ K, |φ x - pairL ℓ (sigFull (path x))| < ε

/-! ### B10 (Prop A.9, point separation [HL10]) — honest rendering (R12, 2026-07-23)

The former treatment was an opaque axiom pair (`axiom TreeLikeEquiv : … → Prop` +
`axiom sig_separatesPoints : sigFull X = sigFull Y ↔ TreeLikeEquiv X Y`).  Review found it
carried near-zero formal content: the opaque predicate is realizable as signature equality,
making the axiom a tautology with no transmissible geometric meaning.  (An earlier audit
additionally suspected falsity "without translation"; the final review corrected this — under
[HL10]'s aligned-concatenation convention, translated paths ARE tree-like equivalent, so the
old axiom was opaque and unverified but not false on that basis.  The deletion is motivated by
content-vacuity alone.)  Both axioms are now DELETED.  Replacement: we *define* the
signature-kernel equivalence (`SigEquiv`, a formal surrogate — the identification with [HL10]
tree-like equivalence is cited, not formalized), and prove the machine-checked
translation-invariance component of Prop A.9 (`sigEquiv_translate`); the hard [HL10] uniqueness
theorem itself is no longer represented in Lean — rough-path machinery we deliberately do not
build.
Axiom-ledger effect: custom axioms **in Signature.lean** 5 → 3 (codebase total: 4, the fourth
being `geomRoughPath_shuffle` in SigBridge.lean, dual-reviewed true). -/

/-- Translation of a discrete path by a constant vector `c`. -/
def DiscretePath.translate (X : DiscretePath d N) (c : Fin d → ℝ) : DiscretePath d N where
  pts := fun k i => X.pts k i + c i

@[simp] theorem DiscretePath.incr_translate (X : DiscretePath d N) (c : Fin d → ℝ) :
    (X.translate c).incr = X.incr := by
  funext k i
  simp [DiscretePath.incr, DiscretePath.translate]

theorem sigTrunc_translate (X : DiscretePath d N) (c : Fin d → ℝ) (M : ℕ) :
    sigTrunc (X.translate c) M = sigTrunc X M := by
  simp [sigTrunc]

theorem sigFull_translate (X : DiscretePath d N) (c : Fin d → ℝ) :
    sigFull (X.translate c) = sigFull X := by
  funext w
  simp [sigFull, sigTrunc_translate]

/-- **Signature-kernel equivalence** (formal surrogate for Prop A.9's relation): the equivalence
the (full-order) signature induces on discrete paths.  By [HL10] (cited, not formalized) this
coincides, for the underlying continuous paths, with tree-like equivalence (which, under HL10's
aligned-concatenation convention, already absorbs translation). -/
def SigEquiv (X Y : DiscretePath d N) : Prop := sigFull X = sigFull Y

theorem sigEquiv_equivalence : Equivalence (@SigEquiv d N) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- **The machine-checked translation-invariance component of Prop A.9**: translations are
signature-equivalent (the signature only sees increments).  The paper's "unique up to tree-like
equivalence and translation" thus has its "translation" clause genuinely proved; the tree-like
directions remain cited-only. -/
theorem sigEquiv_translate (X : DiscretePath d N) (c : Fin d → ℝ) :
    SigEquiv X (X.translate c) :=
  (sigFull_translate X c).symm

/-! ## Layer 2 — closing the loop: Lemma A.8 for the genuine signature -/

/-- **Layer 2 (Chen's identity).** The genuine (geometric / piecewise-linear) **full-order**
signature `sigFull X` is a character of the shuffle algebra. Classically true on PL paths
(iterated integration by parts / group-likeness of tensor-exponential products), but a Lean
proof needs the shuffle Hopf-algebra machinery absent from Mathlib, so we axiomatize it.

**This statement is TRUE** (unlike the previous `IsSigChar (sigCoeff X M)`, which was *false* for
finite `M`: the truncated product fails shuffle at total degree `> M`). We state it on `sigFull`,
where each word is read at a high-enough truncation, so the shuffle identity genuinely holds. It
remains an axiom only because the Chen/shuffle identity is not yet mechanized — a machinery gap,
not a soundness gap. -/
axiom sig_isSigChar (X : DiscretePath d N) : IsSigChar (sigFull X)

/-- **Lemma A.8 for the genuine signature.** Pairing turns the shuffle product into ordinary
multiplication on the actual (full-order) path signature: `⟨ℓ₁,𝕏⟩·⟨ℓ₂,𝕏⟩ = ⟨ℓ₁⧢ℓ₂,𝕏⟩`.
Immediate from the algebraic skeleton `pairL_shuffleAlg` (proved, 0 axiom) applied to the (now
true) `sig_isSigChar`. -/
theorem lemA8_sig (X : DiscretePath d N) (l₁ l₂ : SigDual d) :
    pairL l₁ (sigFull X) * pairL l₂ (sigFull X)
      = pairL (shuffleAlg l₁ l₂) (sigFull X) :=
  pairL_shuffleAlg (sig_isSigChar X) l₁ l₂

/-! ### B6 (Example A.3, level-1) — proof of the discrete base case

`⟨i,𝕏⟩ = Xⁱ_T − Xⁱ₀`. Strategy: the coefficient at a single-letter word `[i]` in a
concatenation product `∏ segExp` equals `∑` of the per-factor `[i]`-coefficients (others
contribute their empty-word coefficient `1`); each `segExp` has `[i]`-coefficient `= incr`;
the sum telescopes. -/

variable {d : ℕ}

private lemma of_ne_one (i : Fin d) : (FreeMonoid.of i) ≠ (1 : FreeMonoid (Fin d)) := by
  intro h
  have := congrArg FreeMonoid.length h
  simp [FreeMonoid.length_of] at this

/-- Coefficient evaluation commutes with `Finset.sum` (term-mode bridges the
`MonoidAlgebra`/`Finsupp` def). -/
private lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → TensorAlg d)
    (w : FreeMonoid (Fin d)) : (∑ i ∈ s, f i) w = ∑ i ∈ s, (f i) w :=
  Finsupp.finsetSum_apply s f w

private lemma coeff_smul (c : ℝ) (a : TensorAlg d) (w : FreeMonoid (Fin d)) :
    (c • a) w = c * a w :=
  Finsupp.smul_apply c a w

/-- Empty-word coefficient is multiplicative (augmentation). -/
private lemma aug_mul (a b : TensorAlg d) :
    (a * b) (1 : FreeMonoid (Fin d)) = a 1 * b 1 := by
  rw [MonoidAlgebra.mul_apply_antidiagonal a b 1 {(1, 1)}]
  · simp
  · intro p
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl; simp
    · intro h
      have hl : (p.1 * p.2).length = 0 := by rw [h]; rfl
      rw [FreeMonoid.length_mul] at hl
      exact Prod.ext (FreeMonoid.length_eq_zero.mp (by omega))
                     (FreeMonoid.length_eq_zero.mp (by omega))

/-- Single-letter coefficient is a derivation (Leibniz). -/
private lemma delta_mul (a b : TensorAlg d) (i : Fin d) :
    (a * b) (FreeMonoid.of i)
      = a 1 * b (FreeMonoid.of i) + a (FreeMonoid.of i) * b 1 := by
  classical
  rw [MonoidAlgebra.mul_apply_antidiagonal a b (FreeMonoid.of i)
    {(1, FreeMonoid.of i), (FreeMonoid.of i, 1)}]
  · rw [Finset.sum_pair (by simp [Prod.ext_iff, (of_ne_one i).symm])]
  · intro p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl) <;> simp
    · intro h
      have hl : (p.1 * p.2).length = 1 := by rw [h, FreeMonoid.length_of]
      rw [FreeMonoid.length_mul] at hl
      by_cases hp : p.1.length = 0
      · have h1 : p.1 = 1 := FreeMonoid.length_eq_zero.mp hp
        left; rw [Prod.ext_iff]; refine ⟨h1, ?_⟩
        rw [h1, one_mul] at h; exact h
      · have h2 : p.2 = 1 := FreeMonoid.length_eq_zero.mp (by omega)
        right; rw [Prod.ext_iff]; refine ⟨?_, h2⟩
        rw [h2, mul_one] at h; exact h

private lemma aug_one : (1 : TensorAlg d) (1 : FreeMonoid (Fin d)) = 1 := by
  simp [MonoidAlgebra.one_def]

private lemma delta_one (i : Fin d) : (1 : TensorAlg d) (FreeMonoid.of i) = 0 := by
  simp [MonoidAlgebra.one_def, (of_ne_one i)]

private lemma aug_letterSum (v : Fin d → ℝ) :
    (letterSum v) (1 : FreeMonoid (Fin d)) = 0 := by
  rw [letterSum, coeff_sum]
  simp

private lemma delta_letterSum (v : Fin d → ℝ) (i : Fin d) :
    (letterSum v) (FreeMonoid.of i) = v i := by
  rw [letterSum, coeff_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [FreeMonoid.of_injective.eq_iff, hj]
  · simp

private lemma aug_pow (v : Fin d → ℝ) (n : ℕ) :
    ((letterSum v) ^ n) (1 : FreeMonoid (Fin d)) = if n = 0 then 1 else 0 := by
  induction n with
  | zero => simp [aug_one]
  | succ m _ => rw [pow_succ, aug_mul, aug_letterSum]; simp

private lemma delta_pow (v : Fin d → ℝ) (i : Fin d) (n : ℕ) :
    ((letterSum v) ^ n) (FreeMonoid.of i) = if n = 1 then v i else 0 := by
  induction n with
  | zero => simp [delta_one]
  | succ m ih =>
      rw [pow_succ, delta_mul, aug_pow, delta_letterSum, ih, aug_letterSum, mul_zero, add_zero]
      by_cases hm : m = 0 <;> simp [hm]

private lemma aug_segExp (v : Fin d → ℝ) (M : ℕ) :
    (segExp v M) (1 : FreeMonoid (Fin d)) = 1 := by
  rw [segExp, coeff_sum, Finset.sum_eq_single 0]
  · rw [coeff_smul, aug_pow]; simp
  · intro n _ hn; rw [coeff_smul, aug_pow]; simp [hn]
  · simp

private lemma delta_segExp (v : Fin d → ℝ) (M : ℕ) (i : Fin d) (hM : 1 ≤ M) :
    (segExp v M) (FreeMonoid.of i) = v i := by
  rw [segExp, coeff_sum, Finset.sum_eq_single 1]
  · rw [coeff_smul, delta_pow]; simp
  · intro n _ hn; rw [coeff_smul, delta_pow]; simp [hn]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma aug_prod (L : List (TensorAlg d)) (hL : ∀ a ∈ L, a 1 = 1) :
    L.prod (1 : FreeMonoid (Fin d)) = 1 := by
  induction L with
  | nil => simp [aug_one]
  | cons a t ih =>
      rw [List.prod_cons, aug_mul, hL a (by simp), ih (fun b hb => hL b (by simp [hb])), one_mul]

private lemma delta_prod (L : List (TensorAlg d)) (i : Fin d) (hL : ∀ a ∈ L, a 1 = 1) :
    L.prod (FreeMonoid.of i) = (L.map (fun a => a (FreeMonoid.of i))).sum := by
  induction L with
  | nil => simp [delta_one]
  | cons a t ih =>
      rw [List.prod_cons, delta_mul, hL a (by simp),
        aug_prod t (fun b hb => hL b (by simp [hb])),
        ih (fun b hb => hL b (by simp [hb])), List.map_cons, List.sum_cons]
      ring

/-! ### T1 (Phase C prerequisite) — level-2 signature machinery

Level-2 analogues of the `aug_*`/`delta_*` lemmas, for the word `[i,j] = of i * of j`. The
level-2 "derivation" is `γ_ij(A·B) = ε(A)γ_ij(B) + δ_i(A)δ_j(B) + γ_ij(A)ε(B)` (`gamma_mul`). -/

private lemma w2_ne_one (i j : Fin d) :
    FreeMonoid.of i * FreeMonoid.of j ≠ (1 : FreeMonoid (Fin d)) := by
  intro h
  have := congrArg FreeMonoid.length h
  simp [FreeMonoid.length_mul, FreeMonoid.length_of] at this

private lemma gamma_one (i j : Fin d) :
    (1 : TensorAlg d) (FreeMonoid.of i * FreeMonoid.of j) = 0 := by
  rw [MonoidAlgebra.one_def]
  exact Finsupp.single_eq_of_ne (w2_ne_one i j)

private lemma gamma_letterSum (v : Fin d → ℝ) (i j : Fin d) :
    (letterSum v) (FreeMonoid.of i * FreeMonoid.of j) = 0 := by
  rw [letterSum, coeff_sum]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  refine Finsupp.single_eq_of_ne ?_
  intro h
  have := congrArg FreeMonoid.length h
  simp [FreeMonoid.length_of, FreeMonoid.length_mul] at this

/-- Level-2 coefficient is a second-order derivation (Leibniz). -/
private lemma gamma_mul (a b : TensorAlg d) (i j : Fin d) :
    (a * b) (FreeMonoid.of i * FreeMonoid.of j)
      = a 1 * b (FreeMonoid.of i * FreeMonoid.of j)
        + a (FreeMonoid.of i) * b (FreeMonoid.of j)
        + a (FreeMonoid.of i * FreeMonoid.of j) * b 1 := by
  classical
  rw [MonoidAlgebra.mul_apply_antidiagonal a b (FreeMonoid.of i * FreeMonoid.of j)
    {(1, FreeMonoid.of i * FreeMonoid.of j), (FreeMonoid.of i, FreeMonoid.of j),
     (FreeMonoid.of i * FreeMonoid.of j, 1)}]
  · rw [Finset.sum_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
          exact ⟨fun h => (of_ne_one i).symm h.1, fun h => (w2_ne_one i j).symm h.1⟩),
        Finset.sum_insert (by
          simp only [Finset.mem_singleton, Prod.mk.injEq]
          intro h
          have := congrArg FreeMonoid.length h.1
          simp [FreeMonoid.length_of, FreeMonoid.length_mul] at this),
        Finset.sum_singleton]
    ring
  · intro p
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl) <;> simp
    · intro h
      have hl : (p.1 * p.2).length = 2 := by
        rw [h, FreeMonoid.length_mul, FreeMonoid.length_of, FreeMonoid.length_of]
      rw [FreeMonoid.length_mul] at hl
      by_cases hp0 : p.1.length = 0
      · left
        have h1 : p.1 = 1 := FreeMonoid.length_eq_zero.mp hp0
        rw [Prod.ext_iff]; refine ⟨h1, ?_⟩
        rw [h1, one_mul] at h; exact h
      · by_cases hp2 : p.2.length = 0
        · right; right
          have h2 : p.2 = 1 := FreeMonoid.length_eq_zero.mp hp2
          rw [Prod.ext_iff]; refine ⟨?_, h2⟩
          rw [h2, mul_one] at h; exact h
        · right; left
          have hp1 : p.1.length = 1 := by omega
          have hp21 : p.2.length = 1 := by omega
          obtain ⟨x, hx⟩ := FreeMonoid.length_eq_one.mp hp1
          obtain ⟨y, hy⟩ := FreeMonoid.length_eq_one.mp hp21
          rw [hx, hy] at h
          have hxy : x = i ∧ y = j := by
            have hli := congrArg FreeMonoid.toList h
            simpa [FreeMonoid.toList_mul, FreeMonoid.toList_of] using hli
          exact Prod.ext (by rw [hx, hxy.1]) (by rw [hy, hxy.2])

private lemma gamma_pow (v : Fin d → ℝ) (i j : Fin d) (n : ℕ) :
    ((letterSum v) ^ n) (FreeMonoid.of i * FreeMonoid.of j)
      = if n = 2 then v i * v j else 0 := by
  induction n with
  | zero => simp [gamma_one]
  | succ m ih =>
      rw [pow_succ, gamma_mul, aug_pow, delta_pow, gamma_letterSum, delta_letterSum,
        aug_letterSum, ih]
      simp only [mul_zero, add_zero, zero_add]
      by_cases hm : m = 1
      · rw [if_pos hm, if_pos (by omega)]
      · rw [if_neg hm, if_neg (by omega), zero_mul]

private lemma gamma_segExp (v : Fin d → ℝ) (M : ℕ) (i j : Fin d) (hM : 2 ≤ M) :
    (segExp v M) (FreeMonoid.of i * FreeMonoid.of j) = (1 / 2) * (v i * v j) := by
  rw [segExp, coeff_sum, Finset.sum_eq_single 2]
  · rw [coeff_smul, gamma_pow]; norm_num
  · intro n _ hn; rw [coeff_smul, gamma_pow]; simp [hn]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Cross term of the level-2 Leibniz product: `∑` over cons-positions of
`δ_i(head)·(∑ δ_j over tail)`. This collects the "`i` in an earlier factor, `j` in a later one"
contributions. -/
private def crossG (i j : Fin d) : List (TensorAlg d) → ℝ
  | [] => 0
  | a :: t => a (FreeMonoid.of i) * (t.map (fun b => b (FreeMonoid.of j))).sum + crossG i j t

/-- **Level-2 coefficient of a product** (Leibniz / telescoping): the `[i,j]`-coefficient of a
list product splits into the per-factor level-2 parts plus the cross term. -/
private lemma gamma_prod (L : List (TensorAlg d)) (i j : Fin d) (hL : ∀ a ∈ L, a 1 = 1) :
    L.prod (FreeMonoid.of i * FreeMonoid.of j)
      = (L.map (fun a => a (FreeMonoid.of i * FreeMonoid.of j))).sum + crossG i j L := by
  induction L with
  | nil => simp [crossG, gamma_one]
  | cons a t ih =>
      rw [List.prod_cons, gamma_mul, hL a (List.mem_cons_self ..),
        aug_prod t (fun b hb => hL b (List.mem_cons_of_mem a hb)),
        delta_prod t j (fun b hb => hL b (List.mem_cons_of_mem a hb)),
        ih (fun b hb => hL b (List.mem_cons_of_mem a hb))]
      simp only [crossG, List.map_cons, List.sum_cons]
      ring

/-- `crossG` over a mapped `finRange` is the ordered double sum `∑_{p<q} δ_i(g p)·δ_j(g q)`. -/
private lemma crossG_map_eq :
    ∀ (n : ℕ) (g : Fin n → TensorAlg d) (i j : Fin d),
      crossG i j (List.map g (List.finRange n))
        = ∑ p : Fin n, ∑ q : Fin n,
            (if p < q then (g p) (FreeMonoid.of i) * (g q) (FreeMonoid.of j) else 0) := by
  intro n
  induction n with
  | zero => intro g i j; simp [crossG]
  | succ n ih =>
      intro g i j
      rw [List.finRange_succ, List.map_cons, List.map_map, crossG,
        ih (g ∘ Fin.succ) i j]
      -- head tail-sum → Fin n sum
      have htail : (List.map (fun b => b (FreeMonoid.of j))
          (List.map (g ∘ Fin.succ) (List.finRange n))).sum
          = ∑ q : Fin n, (g q.succ) (FreeMonoid.of j) := by
        rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]; rfl
      rw [htail, Fin.sum_univ_succ]
      -- p = 0 row + p = succ rows
      congr 1
      · -- p = 0: ∑_q if 0 < q then (g 0)(i)*(g q)(j)
        rw [Finset.mul_sum, Fin.sum_univ_succ]
        simp only [Fin.succ_pos, if_true, Fin.not_lt_zero, if_false, zero_add]
      · -- p = succ p': ∑_{p'} ∑_q if p'.succ < q then ...
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [Fin.sum_univ_succ]
        simp only [Fin.not_lt_zero, if_false, zero_add, Fin.succ_lt_succ_iff,
          Function.comp_apply]

/-- **T1 (Phase C prerequisite): level-2 signature formula.** The `[i,j]`-coefficient of the
signature splits into the ordered cross sum `∑_{p<q} ΔXⁱ_p·ΔXʲ_q` (earlier `i`-increment, later
`j`-increment) plus the within-segment diagonal `∑_p ½·ΔXⁱ_p·ΔXʲ_p`. Equivalent to the paper's
`S^{ij} = ∑_k (Xⁱ_k − Xⁱ₀ + ½ΔXⁱ_k)·ΔXʲ_k` (the cross sum reindexes to the prefix `Xⁱ_k − Xⁱ₀`).
Requires `2 ≤ M`. Vetted by Codex (gpt-5.6-sol/max). -/
theorem sig_levelTwo (X : DiscretePath d N) (M : ℕ) (hM : 2 ≤ M) (i j : Fin d) :
    sigCoeff X M (FreeMonoid.of i * FreeMonoid.of j)
      = (∑ p : Fin N, ∑ q : Fin N, if p < q then X.incr p i * X.incr q j else 0)
        + ∑ p : Fin N, (1 / 2) * (X.incr p i * X.incr p j) := by
  rw [sigCoeff, sigTrunc,
    gamma_prod _ i j (fun a ha => by
      simp only [List.mem_map] at ha; obtain ⟨k, _, rfl⟩ := ha; exact aug_segExp _ _),
    crossG_map_eq, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn, add_comm]
  congr 1
  · refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
    rw [delta_segExp _ _ _ (by omega : 1 ≤ M), delta_segExp _ _ _ (by omega : 1 ≤ M)]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [Function.comp_apply]
    exact gamma_segExp _ _ _ _ hM

/-- **B6 (Example A.3, level-1).** First-level signature = total increment:
`⟨i, 𝕏⟩ = Xⁱ_T − Xⁱ₀` (requires `1 ≤ M` so the truncation keeps level 1). -/
theorem sig_baseCase (X : DiscretePath d N) (M : ℕ) (hM : 1 ≤ M) (i : Fin d) :
    sigCoeff X M (FreeMonoid.of i) = X.pts (Fin.last N) i - X.pts 0 i := by
  rw [sigCoeff, sigTrunc,
    delta_prod _ i (fun a ha => by
      simp only [List.mem_map] at ha
      obtain ⟨k, _, rfl⟩ := ha
      exact aug_segExp _ _),
    List.map_map]
  have hfun : ((fun a => a (FreeMonoid.of i)) ∘ fun k => segExp (X.incr k) M)
      = fun k => X.incr k i := by
    funext k; exact delta_segExp _ _ _ hM
  rw [hfun, ← List.ofFn_eq_map, List.sum_ofFn]
  -- goal: ∑ k : Fin N, X.incr k i = X.pts (Fin.last N) i - X.pts 0 i  (telescoping)
  let q : ℕ → ℝ := fun k => if h : k ≤ N then X.pts ⟨k, by omega⟩ i else 0
  have hincr : ∀ k : Fin N, X.incr k i = q (↑k + 1) - q ↑k := by
    intro k
    have hk1 : (↑k : ℕ) + 1 ≤ N := k.2
    have hk0 : (↑k : ℕ) ≤ N := le_of_lt k.2
    show X.pts k.succ i - X.pts k.castSucc i = q (↑k + 1) - q ↑k
    simp only [q, dif_pos hk1, dif_pos hk0]
    congr 2
  rw [Finset.sum_congr rfl (fun k _ => hincr k),
    Fin.sum_univ_eq_sum_range (fun k => q (k + 1) - q k) N, Finset.sum_range_sub q N]
  have hqN : q N = X.pts (Fin.last N) i := by
    simp only [q, dif_pos (le_refl N)]; congr 1
  have hq0 : q 0 = X.pts 0 i := by
    simp only [q, dif_pos (Nat.zero_le N)]; congr 1
  rw [hqN, hq0]

/-! ### Group-like structure of the genuine signature (= "rough-path signature")

The signature's algebraic rough-path structure is `IsGroupLike` (unital + character). We
**prove** the unital half here; multiplicativity stays the `sig_isSigChar` axiom (Chen). -/

/-- The genuine signature is **unital**: its empty-word coefficient is `1` (the augmentation
part of group-like). Proved via `aug_prod`/`aug_segExp`. -/
theorem sig_unital (X : DiscretePath d N) (M : ℕ) :
    sigCoeff X M (1 : FreeMonoid (Fin d)) = 1 := by
  show sigTrunc X M (1 : FreeMonoid (Fin d)) = 1
  rw [sigTrunc]
  exact aug_prod _ (fun a ha => by
    simp only [List.mem_map] at ha
    obtain ⟨k, _, rfl⟩ := ha
    exact aug_segExp _ _)

/-- **Full-order signature is unital**: `sigFull X ∅ = 1`. Since `sigFull X w = sigTrunc X |w| w`
and `|∅| = 0`, this is `sig_unital X 0`. -/
theorem sig_unital_full (X : DiscretePath d N) :
    sigFull X (1 : FreeMonoid (Fin d)) = 1 :=
  sig_unital X (FreeMonoid.length (1 : FreeMonoid (Fin d)))

/-- **Full-order level-1 signature = total increment** (Example A.3, n=1) for `sigFull`:
`⟨i, 𝕏⟩ = Xⁱ_T − Xⁱ₀`. Since `sigFull X (of i) = sigTrunc X 1 (of i)`, this is `sig_baseCase X 1`. -/
theorem sig_baseCase_full (X : DiscretePath d N) (i : Fin d) :
    sigFull X (FreeMonoid.of i) = X.pts (Fin.last N) i - X.pts 0 i := by
  show sigCoeff X (FreeMonoid.length (FreeMonoid.of i)) (FreeMonoid.of i) = _
  rw [FreeMonoid.length_of]
  exact sig_baseCase X 1 (le_refl 1) i

/-- **The genuine (full-order) signature is group-like** (= a rough-path signature): unital
(`sig_unital_full`, **proved**) together with the character property (`sig_isSigChar`, now a
**true** axiom / Chen's identity). So unitality is a theorem; only multiplicativity is axiomatized. -/
theorem sig_isGroupLike (X : DiscretePath d N) : IsGroupLike (sigFull X) :=
  ⟨sig_unital_full X, sig_isSigChar X⟩

/-! ## Part D — Analytic rough-path scaffolding (A.4–A.7)

**Skeleton definitions with explicit "degree" markers.** None of these is a deep theorem; each
states *how far* the formalization goes: definition-only / algebraic-shadow / cited-not-stated.
See `PHASE_B.md` Part D. Kept deliberately conservative after the false-axiom episode. -/

/-- **A.4 (p-variation), discrete/node version.** `‖X‖_p = (∑_k ‖ΔX_k‖^p)^{1/p}` taken over the
path's own nodes (`‖·‖` = ℓ¹ norm on ℝ^d). **Degree: definition only.** The paper's `‖X‖_p` is a
`sup` over *all* partitions of a continuous path; on a fixed discrete node set we use the node
partition. **These claims assume `p ≥ 1` and the same ℓ¹ norm over the full node interval; the code
does not restrict `p`.** For `p = 1` the node sum is the genuine total variation of the PL path (see
`pVar_one_eq_totalVar` — which, note, only proves *equality of two discrete formulas*, not the
partition-`sup` characterisation); for `p > 1` it is only the node-partition value (a lower bound for
the true partition-`sup`). For `0 < p < 1` a non-constant continuous PL path has *infinite* true
p-variation, so this discrete formula is **not** the paper's `‖·‖_p` there. Superseded by the genuine
partition-supremum pVariationOn (RoughPath.lean, R2); kept as the node-partition closed formula. -/
noncomputable def pVar (p : ℝ) (X : DiscretePath d N) : ℝ :=
  (∑ k : Fin N, (∑ i, |X.incr k i|) ^ p) ^ p⁻¹

/-- **Degree marker (proved).** `pVar 1 = totalVar`: the 1-variation coincides with the ℓ¹ node
total variation already used in `sig_factorial_bound`. -/
theorem pVar_one_eq_totalVar (X : DiscretePath d N) : pVar 1 X = totalVar X := by
  simp [pVar, totalVar, Real.rpow_one]

/-! A.5 is now genuinely formalized as `CpVarOn` in `RoughPath.lean` (R3). -/

/-- **DEPRECATED shadow** (kept for compatibility): the genuine Def A.6 space is
`GeomRoughPathOn` (SigBridge.lean, R8); the genuine Remark A.4 is
`sigIntTrunc_mem_geomRoughPathOn` (R11); the rehomed A.8 lives in
`geomRoughPath_shuffle` (R10). This predicate only records the algebraic group-like property. -/
def IsGeomRoughPathSig (X : FreeMonoid (Fin d) → ℝ) : Prop := IsGroupLike X

/-- **DEPRECATED shadow** (kept for compatibility): the genuine Def A.6 space is
`GeomRoughPathOn` (SigBridge.lean, R8); the genuine Remark A.4 is
`sigIntTrunc_mem_geomRoughPathOn` (R11); the rehomed A.8 lives in
`geomRoughPath_shuffle` (R10). This predicate only records the algebraic group-like property. -/
theorem sigFull_isGeomRoughPathSig (X : DiscretePath d N) :
    IsGeomRoughPathSig (sigFull X) := sig_isGroupLike X

/-! ### A.7 (Extension Theorem, [LCL07] Thm 3.7) — cited, NOT formalized

For `p > 1`, a truncated signature of order `⌊p⌋` extends **uniquely** to a full signature **of
finite p-variation**. **Degree: cited only — no Lean object emitted (not even a placeholder).** A
faithful statement needs the extension to be *the unique one of finite p-variation*, which requires a
p-variation predicate on the `T((ℝ^d))`-valued path — machinery not present here. A naive "low levels
⇒ all levels" axiom would be **false** (e.g. two `d = 2` paths with equal level-1 but different Lévy
area), so we emit nothing rather than risk another false axiom.

Caveat on the "`p = 1` is trivial" intuition: only the **existence** side is trivial in our setting
(`sigFull` is manifestly *an* extension of its own truncation); the **uniqueness** — the actual
content of A.7 — is neither formalized nor made trivial here.

**Update (R9, 2026-07-23)**: with the genuine `GeomRoughPathOn`/`roughDist` machinery in place
(SigBridge.lean, R8) an axiomatization WAS attempted — and withdrawn after dual review produced
concrete falsifications (sup-sum p-variation is jump-blind at exponents `p/k < 1`, so uniqueness
fails even with interval domains and Chen multiplicativity; zero-padding trivializes existence).
The missing ingredient is precisely **control machinery** (superadditive `ω`, continuous, zero on
the diagonal, with `‖Ψᵏ‖ ≤ ω^{k/p}` domination). See the R9 record in SigBridge.lean. A.7 remains
cited-only by the iron rule: no axiom unless literally true as quantified. -/

end LeanCode
