import LeanCode.TruncChen

/-!
# Thm A.7 (Lyons extension) — control machinery and the faithful axiom

[LCL07] Thm 3.7, two honest weakenings (both TRUE-preserving): constants are
existentially quantified (no hard-coded β_p factorials), and extension is ONE level,
anchored at the base level `⌊p⌋` (`⌊p⌋ → ⌊p⌋+1`).  NOTE (audit 2026-08-07): as stated the
axiom canNOT be iterated to higher levels — its hypotheses are fixed at level `⌊p⌋`, so it
does not apply to its own output; a ∀-level version would need the base level as a free
parameter `n ≥ ⌊p⌋`.  This is a scope reduction relative to [LCL07] Thm 3.7 (which extends
to all orders) and must be reported as such.  Statement passed
adversarial pre-review 2026-07-29 (archived: backup/review-2026-07-28/
fable_prereview_A7.txt): the R9 killers (two-point domains; jump perturbations) are
structurally excluded (interval domain; continuous diagonal-vanishing control — removing
`cont` revives a one-parameter family of jump extensions, so it is load-bearing);
the levelwise ℓ∞ word norm is exactly multiplicative (a cross norm), stronger than the
compatibility [LCL07] needs; uniqueness is stated ON THE SIMPLEX (the global-function ∃!
variant is REFUTABLE in-system — two explicit witnesses — and must never be restored).
-/

namespace LeanCode

open Set

/-- **Control on `[0,T]`** ([LCL07] Def 3.9 shape): nonnegative, vanishing on the
diagonal, superadditive, jointly continuous on the ordered simplex.
`diag` is derivable from `nonneg + superadd` (kept for convenience — pre-review note:
redundant but harmless). -/
structure IsControlOn (ω : ℝ → ℝ → ℝ) (T : ℝ) : Prop where
  nonneg    : ∀ ⦃s t⦄, 0 ≤ s → s ≤ t → t ≤ T → 0 ≤ ω s t
  diag      : ∀ ⦃s⦄, 0 ≤ s → s ≤ T → ω s s = 0
  superadd  : ∀ ⦃s u t⦄, 0 ≤ s → s ≤ u → u ≤ t → t ≤ T →
    ω s u + ω u t ≤ ω s t
  cont      : ContinuousOn (fun q : ℝ × ℝ => ω q.1 q.2)
                {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ T}

/-- Levelwise p-variation domination by a control (levels `1..Nlev`). -/
def DominatedBy {d : ℕ} (p : ℝ) (Nlev : ℕ) (Φ : ℝ → ℝ → TensorAlg d)
    (ω : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ ⦃s t⦄, 0 ≤ s → s ≤ t → t ≤ T → ∀ k, 1 ≤ k → k ≤ Nlev →
    levelENorm k (Φ s t) ≤ ENNReal.ofReal ((ω s t) ^ ((k : ℝ) / p))

/-- **Thm A.7 ([LCL07] Thm 3.7), one-step, faithful axiomatization.**
Existence of an extension to level `⌊p⌋+1`, unique ON THE SIMPLEX among controlled
multiplicative extensions.  (Ψ's unit clause is derivable from projection + `hone`;
kept for downstream convenience — pre-review note.) -/
axiom lyons_extension {d : ℕ} {p : ℝ} (hp : 1 < p) {T : ℝ} (hT : 0 ≤ T)
    (Φ : ℝ → ℝ → TensorAlg d) (ω : ℝ → ℝ → ℝ)
    (hω : IsControlOn ω T)
    (hmult : IsMultFunctionalOn ⌊p⌋₊ Φ (Set.Icc 0 T))
    (hsupp : ∀ ⦃s t⦄, 0 ≤ s → s ≤ t → t ≤ T → Φ s t ∈ truncSubmodule d ⌊p⌋₊)
    (hone  : ∀ ⦃s t⦄, 0 ≤ s → s ≤ t → t ≤ T → Φ s t 1 = 1)
    (hdom  : DominatedBy p ⌊p⌋₊ Φ ω T) :
    ∃ Ψ : ℝ → ℝ → TensorAlg d,
      ((∀ ⦃s t⦄, 0 ≤ s → s ≤ t → t ≤ T → truncProj ⌊p⌋₊ (Ψ s t) = Φ s t) ∧
       IsMultFunctionalOn (⌊p⌋₊ + 1) Ψ (Set.Icc 0 T) ∧
       (∀ ⦃s t⦄, 0 ≤ s → s ≤ t → t ≤ T →
         Ψ s t ∈ truncSubmodule d (⌊p⌋₊ + 1)) ∧
       (∀ ⦃s t⦄, 0 ≤ s → s ≤ t → t ≤ T → Ψ s t 1 = 1) ∧
       ∃ C : ℝ, 0 ≤ C ∧
         DominatedBy p (⌊p⌋₊ + 1) Ψ (fun s t => C * ω s t) T) ∧
      ∀ Ψ' : ℝ → ℝ → TensorAlg d,
        ((∀ ⦃s t⦄, 0 ≤ s → s ≤ t → t ≤ T →
          truncProj ⌊p⌋₊ (Ψ' s t) = Φ s t) ∧
         IsMultFunctionalOn (⌊p⌋₊ + 1) Ψ' (Set.Icc 0 T) ∧
         (∀ ⦃s t⦄, 0 ≤ s → s ≤ t → t ≤ T →
           Ψ' s t ∈ truncSubmodule d (⌊p⌋₊ + 1)) ∧
         (∀ ⦃s t⦄, 0 ≤ s → s ≤ t → t ≤ T → Ψ' s t 1 = 1) ∧
         ∃ C : ℝ, 0 ≤ C ∧
           DominatedBy p (⌊p⌋₊ + 1) Ψ' (fun s t => C * ω s t) T) →
        ∀ ⦃s t⦄, 0 ≤ s → s ≤ t → t ≤ T → Ψ' s t = Ψ s t

/-- Nonnegative scalar multiples of a control are controls. -/
theorem IsControlOn.smul {ω : ℝ → ℝ → ℝ} {T : ℝ} (hω : IsControlOn ω T)
    {K : ℝ} (hK : 0 ≤ K) : IsControlOn (fun s t => K * ω s t) T := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t hs hst ht
    exact mul_nonneg hK (hω.nonneg hs hst ht)
  · intro s hs ht
    rw [hω.diag hs ht, mul_zero]
  · intro s u t hs hsu hut ht
    simpa [mul_add] using mul_le_mul_of_nonneg_left (hω.superadd hs hsu hut ht) hK
  · exact continuousOn_const.mul hω.cont

/-- A finite constant in front of the control can be absorbed by rescaling the control. -/
theorem dominatedBy_rescale {d : ℕ} {p : ℝ} (hp : 1 < p) {Nlev : ℕ}
    (hN : 1 ≤ Nlev)
    {Φ : ℝ → ℝ → TensorAlg d} {ω : ℝ → ℝ → ℝ} {T B : ℝ} (hB : 0 ≤ B)
    (h : ∀ ⦃s t⦄, 0 ≤ s → s ≤ t → t ≤ T → ∀ k, 1 ≤ k → k ≤ Nlev →
      levelENorm k (Φ s t) ≤ ENNReal.ofReal (B * (ω s t) ^ ((k : ℝ) / p)))
    (hω : IsControlOn ω T) :
    ∃ K : ℝ, 0 ≤ K ∧ DominatedBy p Nlev Φ (fun s t => K * ω s t) T := by
  let A : ℝ := max 1 B
  let K : ℝ := A ^ p
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hA1 : 1 ≤ A := le_max_left _ _
  have hAB : B ≤ A := le_max_right _ _
  have hA0 : 0 ≤ A := hB.trans hAB
  have hK0 : 0 ≤ K := Real.rpow_nonneg hA0 p
  refine ⟨K, hK0, ?_⟩
  intro s t hs hst ht k hk hkN
  apply (h hs hst ht k hk hkN).trans
  apply ENNReal.ofReal_le_ofReal
  have hω0 : 0 ≤ ω s t := hω.nonneg hs hst ht
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have hkp0 : 0 ≤ (k : ℝ) / p := div_nonneg hk0 hp0.le
  have hAk : A ≤ A ^ (k : ℝ) := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    calc
      A = A ^ (1 : ℝ) := (Real.rpow_one A).symm
      _ ≤ A ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 hkR
  have hBKpow : B ≤ K ^ ((k : ℝ) / p) := by
    calc
      B ≤ A := hAB
      _ ≤ A ^ (k : ℝ) := hAk
      _ = K ^ ((k : ℝ) / p) := by
        dsimp only [K]
        rw [← Real.rpow_mul hA0]
        congr 1
        field_simp
  calc
    B * (ω s t) ^ ((k : ℝ) / p)
        ≤ (K ^ ((k : ℝ) / p)) * (ω s t) ^ ((k : ℝ) / p) :=
      mul_le_mul_of_nonneg_right hBKpow (Real.rpow_nonneg hω0 _)
    _ = (K * ω s t) ^ ((k : ℝ) / p) := by
      rw [Real.mul_rpow hK0 hω0]

/-- The nonconstant one-dimensional path consisting of the single segment from `0` to `1`.
It is used below as a small, explicit consistency check for the A.7 hypotheses. -/
def a7UnitSegment : DiscretePath 1 1 where
  pts j _ := (j : ℕ)

private theorem a7UnitSegment_sigInt_single {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    a7UnitSegment.sigInt s t (FreeMonoid.of (0 : Fin 1)) = t - s := by
  rw [show FreeMonoid.of (0 : Fin 1) = 1 * FreeMonoid.of (0 : Fin 1) by simp,
    DiscretePath.sigInt_snoc]
  simp only [DiscretePath.sigInt_nil, one_mul]
  calc
    (∫ u in s..t, a7UnitSegment.interpDeriv u 0) = ∫ _u in s..t, (1 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards
        [MeasureTheory.Measure.ae_ne MeasureTheory.volume (1 : ℝ)] with u hu_one
      intro hu
      rw [Set.uIoc_of_le hst] at hu
      have hu0 : 0 ≤ u := hs.trans hu.1.le
      have hu1 : u < 1 := lt_of_le_of_ne (hu.2.trans ht) hu_one
      simp [DiscretePath.interpDeriv, a7UnitSegment, DiscretePath.incr, hu0, hu1]
    _ = t - s := by simp

/-- A fully proved, nonconstant concrete instance of all A.7 input hypotheses.

This is the permitted small-instance form of the anti-vacuity anchor: dimension one, one
linear segment, `p = 3/2`, `T = 1`, and the explicit control `ω(s,t) = t-s`. -/
theorem sigIntTrunc_satisfies_A7_hypotheses :
    ∃ ω : ℝ → ℝ → ℝ,
      IsControlOn ω 1 ∧
      IsMultFunctionalOn ⌊(3 / 2 : ℝ)⌋₊
        (fun s t => a7UnitSegment.sigIntTrunc ⌊(3 / 2 : ℝ)⌋₊ s t) (Set.Icc 0 1) ∧
      (∀ ⦃s t⦄, 0 ≤ s → s ≤ t → t ≤ 1 →
        a7UnitSegment.sigIntTrunc ⌊(3 / 2 : ℝ)⌋₊ s t ∈
          truncSubmodule 1 ⌊(3 / 2 : ℝ)⌋₊) ∧
      (∀ ⦃s t⦄, 0 ≤ s → s ≤ t → t ≤ 1 →
        a7UnitSegment.sigIntTrunc ⌊(3 / 2 : ℝ)⌋₊ s t 1 = 1) ∧
      DominatedBy (3 / 2 : ℝ) ⌊(3 / 2 : ℝ)⌋₊
        (fun s t => a7UnitSegment.sigIntTrunc ⌊(3 / 2 : ℝ)⌋₊ s t) ω 1 := by
  have hpFloor : ⌊(3 / 2 : ℝ)⌋₊ = 1 := by norm_num
  rw [hpFloor]
  refine ⟨fun s t => t - s, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro s t hs hst ht
      linarith
    · intro s hs ht
      ring
    · intro s u t hs hsu hut ht
      linarith
    · exact (continuous_snd.sub continuous_fst).continuousOn
  · exact a7UnitSegment.sigIntTrunc_isMultFunctionalOn 1 (Set.Icc 0 1)
  · intro s t hs hst ht
    exact a7UnitSegment.sigIntTrunc_mem_trunc 1 s t
  · intro s t hs hst ht
    exact a7UnitSegment.sigIntTrunc_empty 1 s t
  · intro s t hs hst ht k hk hk1
    have hk_eq : k = 1 := by omega
    subst k
    unfold levelENorm
    refine iSup_le fun w => ?_
    rcases FreeMonoid.length_eq_one.mp w.2 with ⟨i, hi⟩
    have hi0 : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    rw [hi, DiscretePath.sigIntTrunc_apply, if_pos (by simp),
      a7UnitSegment_sigInt_single hs hst ht]
    rw [Real.enorm_eq_ofReal (sub_nonneg.mpr hst)]
    apply ENNReal.ofReal_le_ofReal
    simp only [sub_eq_add_neg, Nat.cast_one]
    have hexp : (1 : ℝ) / (3 / 2 : ℝ) ≤ 1 := by norm_num
    exact Real.self_le_rpow_of_le_one (x := t + -s)
      (y := (1 : ℝ) / (3 / 2 : ℝ)) (sub_nonneg.mpr hst) (by linarith) hexp

end LeanCode
