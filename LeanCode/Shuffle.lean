import Mathlib
import LeanCode.WordTensor

/-!
# Appendix A.8 — Shuffle product on the word algebra & ⟨ℓ,𝕏⟩-multiplicativity

Algebraic layer of Phase B (see `PHASE_B.md`). We prove **Lemma A.8** as a *conditional*
statement: for any signature coefficients `X : FreeMonoid (Fin d) → ℝ` that form a
**character** (`IsSigChar`), the pairing `⟨·, X⟩` turns the shuffle product into ordinary
multiplication. No paths / integrals here — this is pure algebra (0 sorry / 0 axiom).

* `SigDual d` — linear functionals on the tensor algebra = finite formal sums of words
  (`FreeMonoid (Fin d) →₀ ℝ`, definitionally `TensorAlg d`; we use the `Finsupp` form so the
  `Finsupp` API applies cleanly).
* `pairL ℓ X` — linear pairing `⟨ℓ, X⟩ = ∑_w ℓ(w)·X(w)` (B4).
* `shuffleSingle` / `shuffleAlg` — shuffle product lifted to the word algebra (bilinear).
* `IsSigChar X` — `X` is a character of the shuffle algebra.
* `pairL_shuffleAlg` — **Lemma A.8**: `⟨ℓ₁,X⟩·⟨ℓ₂,X⟩ = ⟨ℓ₁⧢ℓ₂,X⟩` under `IsSigChar`.
-/

namespace LeanCode

variable {d : ℕ}

/-- Linear functionals on the tensor algebra: finite formal sums of words.
Definitionally equal to `TensorAlg d`; stated via `Finsupp` for a clean API. -/
abbrev SigDual (d : ℕ) := FreeMonoid (Fin d) →₀ ℝ

/-- **B4.** Linear pairing `⟨ℓ, X⟩ = ∑_w ℓ(w)·X(w)` of a functional `ℓ` with signature
coefficients `X`. -/
noncomputable def pairL (l : SigDual d) (X : FreeMonoid (Fin d) → ℝ) : ℝ :=
  l.sum fun w c => c * X w

@[simp] lemma pairL_single (w : FreeMonoid (Fin d)) (c : ℝ)
    (X : FreeMonoid (Fin d) → ℝ) : pairL (Finsupp.single w c) X = c * X w := by
  simp [pairL]

lemma pairL_smul (c : ℝ) (l : SigDual d) (X : FreeMonoid (Fin d) → ℝ) :
    pairL (c • l) X = c * pairL l X := by
  rw [pairL, pairL, Finsupp.sum_smul_index (fun i => by ring), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun i _ => ?_
  ring

/-- `pairL` (being linear) commutes with a `Finsupp.sum`. -/
lemma pairL_finsuppSum {ι M : Type*} [Zero M] (s : ι →₀ M) (g : ι → M → SigDual d)
    (X : FreeMonoid (Fin d) → ℝ) :
    pairL (s.sum g) X = s.sum fun i a => pairL (g i a) X := by
  simp only [pairL, Finsupp.sum]
  exact map_sum (Finsupp.linearCombination ℝ X) _ _

/-- The shuffle product of two basis words, as an algebra element:
`single u 1 ⧢ single v 1 = ∑_{w ∈ shuffle u v} single w 1`. -/
noncomputable def shuffleSingle (u v : FreeMonoid (Fin d)) : SigDual d :=
  ((shuffle (FreeMonoid.toList u) (FreeMonoid.toList v)).map
    fun w => Finsupp.single (FreeMonoid.ofList w) (1 : ℝ)).sum

/-- **Def A.3 (algebra level).** Bilinear extension of the shuffle product to the whole
word algebra: `ℓ₁ ⧢ ℓ₂ = ∑_{u,v} ℓ₁(u)·ℓ₂(v)·(single u 1 ⧢ single v 1)`. -/
noncomputable def shuffleAlg (a b : SigDual d) : SigDual d :=
  a.sum fun u ca => b.sum fun v cb => (ca * cb) • shuffleSingle u v

/-- **`IsSigChar X`** — `X` is a *character* of the shuffle algebra: the shuffle-sum of
coefficients factors as a product. This is the analytic input to Lemma A.8 (it holds for
the genuine signature — **proved axiom-free** in `CharProof.lean` (U1, shuffle-bialgebra route)).

Naming note (review 2026-07-16, sol minor; recorded 2026-07-29): the predicate is
**non-unital** — it does not require `X 1 = 1`, so e.g. the zero function satisfies it.
Unitality is tracked separately (`IsGroupLike`); genuine signatures satisfy both. -/
def IsSigChar (X : FreeMonoid (Fin d) → ℝ) : Prop :=
  ∀ u v : FreeMonoid (Fin d), pairL (shuffleSingle u v) X = X u * X v

/-- **`IsGroupLike X`** — `X` is *group-like*: the algebraic characterization of a geometric
rough-path **signature**. It is **unital** at the empty word (`X ∅ = 1`) and a **character** of
the shuffle algebra (`IsSigChar`). We use this in place of the analytic rough-path space:
"`X` is a rough-path signature" is formalized as `IsGroupLike X` (the algebraic shadow of a
geometric rough path; no Hölder / p-variation machinery needed). -/
def IsGroupLike (X : FreeMonoid (Fin d) → ℝ) : Prop :=
  X 1 = 1 ∧ IsSigChar X

/-- A group-like functional is in particular a character, so Lemma A.8 applies to it. -/
lemma IsGroupLike.isSigChar {X : FreeMonoid (Fin d) → ℝ} (h : IsGroupLike X) :
    IsSigChar X := h.2

/-- **Lemma A.8 (algebraic skeleton).** If `X` is a character then pairing turns the
shuffle product into multiplication: `⟨ℓ₁,X⟩·⟨ℓ₂,X⟩ = ⟨ℓ₁⧢ℓ₂,X⟩`. -/
theorem pairL_shuffleAlg {X : FreeMonoid (Fin d) → ℝ} (hX : IsSigChar X)
    (l₁ l₂ : SigDual d) :
    pairL l₁ X * pairL l₂ X = pairL (shuffleAlg l₁ l₂) X := by
  -- Both sides reduce to the same double sum `∑_{u,v} (ℓ₁ u · X u)·(ℓ₂ v · X v)`.
  have hA : pairL (shuffleAlg l₁ l₂) X
      = l₁.sum fun u ca => l₂.sum fun v cb => (ca * X u) * (cb * X v) := by
    rw [shuffleAlg, pairL_finsuppSum]
    refine Finsupp.sum_congr ?_; intro u _
    rw [pairL_finsuppSum]
    refine Finsupp.sum_congr ?_; intro v _
    rw [pairL_smul, hX u v]; ring
  have hB : pairL l₁ X * pairL l₂ X
      = l₁.sum fun u ca => l₂.sum fun v cb => (ca * X u) * (cb * X v) := by
    rw [pairL, pairL, Finsupp.sum_mul]
    refine Finsupp.sum_congr ?_; intro u _
    rw [Finsupp.mul_sum]
  rw [hA, hB]

end LeanCode
