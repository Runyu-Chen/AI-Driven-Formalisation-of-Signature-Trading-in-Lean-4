import LeanCode.RoughPath
import LeanCode.BVBridge

namespace LeanCode

open scoped BigOperators

variable {d N : ℕ}

attribute [local instance] Classical.propDecidable

/-- Coefficient evaluation commutes with a doubly written finite sum. -/
private lemma coeff_finsetSum {ι : Type*} (s : Finset ι) (f : ι → TensorAlg d)
    (w : FreeMonoid (Fin d)) : (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w :=
  Finsupp.finsetSum_apply s f w

/-- Coefficient evaluation commutes with scalar multiplication. -/
private lemma coeff_smul (c : ℝ) (a : TensorAlg d) (w : FreeMonoid (Fin d)) :
    (c • a) w = c * a w :=
  Finsupp.smul_apply c a w

/-- A `letterSum` coefficient, expressed on the list underlying the free monoid. -/
private lemma letterSum_apply (v : Fin d → ℝ) (w : FreeMonoid (Fin d)) :
    letterSum v w =
      match FreeMonoid.toList w with
      | [i] => v i
      | _ => 0 := by
  classical
  rw [letterSum, coeff_finsetSum]
  rcases h : FreeMonoid.toList w with _ | ⟨i, L⟩
  · have hw : w = 1 := FreeMonoid.toList.injective (by simpa using h)
    subst w
    simp
  · rcases L with _ | ⟨j, L⟩
    · have hw : w = FreeMonoid.of i := FreeMonoid.toList.injective (by simpa using h)
      subst w
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [FreeMonoid.of_injective.eq_iff, hji]
      · simp
    · apply Finset.sum_eq_zero
      intro x _
      rw [MonoidAlgebra.single_apply, if_neg]
      intro hx
      have := congrArg FreeMonoid.toList hx
      simp [h] at this

private lemma letterSum_apply_of_length_ne_one (v : Fin d → ℝ)
    (w : FreeMonoid (Fin d)) (hw : (FreeMonoid.toList w).length ≠ 1) :
    letterSum v w = 0 := by
  rw [letterSum_apply]
  rcases h : FreeMonoid.toList w with _ | ⟨i, L⟩
  · rfl
  · rcases L with _ | ⟨j, L⟩
    · exact (hw (by simpa using congrArg List.length h)).elim
    · rfl

/-- **Deconcatenation formula.** The coefficient of a product in the word algebra is the
convolution over take/drop splits of the word (generalizes the level-0/1/2 private lemmas
`aug_mul`/`delta_mul`/`gamma_mul` of Signature.lean to arbitrary words; this is also the
deconcatenation-coproduct formula that the shuffle-bialgebra route needs). -/
theorem coeff_mul_split (A B : TensorAlg d) (w : FreeMonoid (Fin d)) :
    (A * B) w = ∑ k ∈ Finset.range ((FreeMonoid.toList w).length + 1),
      A (FreeMonoid.ofList ((FreeMonoid.toList w).take k))
        * B (FreeMonoid.ofList ((FreeMonoid.toList w).drop k)) := by
  classical
  let L := FreeMonoid.toList w
  let f : ℕ → FreeMonoid (Fin d) × FreeMonoid (Fin d) := fun k =>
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

/-- Coefficient of a power of `letterSum`: a word of length `n` gets the product of its
letter-coordinates; all other words get `0`. -/
theorem letterSum_pow_coeff (v : Fin d → ℝ) (n : ℕ) (w : FreeMonoid (Fin d)) :
    ((letterSum v) ^ n) w
      = if (FreeMonoid.toList w).length = n
          then ((FreeMonoid.toList w).map v).prod else 0 := by
  induction n generalizing w with
  | zero =>
      simp only [pow_zero, MonoidAlgebra.one_def, Finsupp.single_apply]
      by_cases hw : FreeMonoid.toList w = []
      · have : w = 1 := FreeMonoid.toList.injective (by simpa using hw)
        subst w
        simp
      · have hlen : (FreeMonoid.toList w).length ≠ 0 := by simpa using hw
        rw [if_neg hlen]
        rw [if_neg]
        intro h
        apply hw
        rw [← h]
        simp
  | succ n ih =>
      rw [pow_succ', coeff_mul_split]
      let L := FreeMonoid.toList w
      rcases hL : L with _ | ⟨i, L'⟩
      · have hw : FreeMonoid.toList w = [] := by simpa [L] using hL
        simp [letterSum_apply, hw]
      · have hlen : 1 ∈ Finset.range ((FreeMonoid.toList w).length + 1) := by
          simp [L, hL]
        rw [Finset.sum_eq_single 1]
        · simp only [L, hL, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
            FreeMonoid.toList_ofList, letterSum_apply]
          rw [ih]
          simp
        · intro k hk hk1
          have hklt : k < (FreeMonoid.toList w).length + 1 := Finset.mem_range.mp hk
          have hk0 : k = 0 ∨ 2 ≤ k := by omega
          rcases hk0 with rfl | hk2
          · simp [letterSum_apply]
          · have htake : (L.take k).length ≠ 1 := by
              simp only [List.length_take]
              simp only [L, hL, List.length_cons] at hklt ⊢
              omega
            rw [letterSum_apply_of_length_ne_one v _]
            · simp
            · simpa [L] using htake
        · exact fun h => (h hlen).elim

/-- **Segment-exponential coefficient, all levels** (closed form; the general-level version of
the private `aug_segExp`/`delta_segExp`/`gamma_segExp`): for `|w| ≤ M`,
`⟨w, exp_{≤M}(v)⟩ = (∏ v over letters of w) / |w|!`. -/
theorem segExp_coeff (v : Fin d → ℝ) (M : ℕ) (w : FreeMonoid (Fin d))
    (hw : (FreeMonoid.toList w).length ≤ M) :
    (segExp v M) w
      = ((FreeMonoid.toList w).map v).prod
          / (((FreeMonoid.toList w).length).factorial : ℝ) := by
  rw [segExp, coeff_finsetSum]
  let m := (FreeMonoid.toList w).length
  have hm : m ∈ Finset.range (M + 1) := by
    simp only [Finset.mem_range, m]
    omega
  rw [Finset.sum_eq_single m]
  · rw [coeff_smul, letterSum_pow_coeff]
    rw [if_pos (by rfl)]
    rw [div_eq_mul_inv, mul_comm]
  · intro n hn hnm
    rw [coeff_smul, letterSum_pow_coeff]
    simp only [m] at hnm
    rw [if_neg (Ne.symm hnm)]
    simp
  · exact fun h => (h hm).elim

/-- Degenerate-interval integral signature: `⟨w, X_{s,s}⟩ = δ_{w,∅}`. -/
@[simp] theorem DiscretePath.sigInt_same (X : DiscretePath d N) (s : ℝ)
    (w : FreeMonoid (Fin d)) :
    X.sigInt s s w = if w = 1 then 1 else 0 := by
  rw [DiscretePath.sigInt]
  rcases h : (FreeMonoid.toList w).reverse with _ | ⟨i, W⟩
  · have hwlist : FreeMonoid.toList w = [] := by
      simpa using congrArg List.reverse h
    have hw : w = 1 := FreeMonoid.toList.injective (by simpa using hwlist)
    simp [hw, DiscretePath.sigIntRev]
  · have hw : w ≠ 1 := by
      intro hw
      subst w
      simp at h
    simp [hw, DiscretePath.sigIntRev]

end LeanCode


namespace LeanCode

open scoped BigOperators

variable {d N : ℕ}

/-- **Chen splitting for the integral signature** (reversed-word form).  Splitting the outer
integration at an arbitrary midpoint `u`: the reversed word `W` (head = outermost letter) splits
as `W.take k` (outer part, integrated on `[u, t]` anchored at `u`) and `W.drop k` (inner part,
on `[s, u]` anchored at `s`).  Valid for ALL real `s u t` (no ordering needed — everything is
signed interval integrals). -/
theorem DiscretePath.sigIntRev_chen (X : DiscretePath d N) :
    ∀ (W : List (Fin d)) (s u t : ℝ),
      X.sigIntRev s W t
        = ∑ k ∈ Finset.range (W.length + 1),
            X.sigIntRev u (W.take k) t * X.sigIntRev s (W.drop k) u := by
  intro W
  induction W with
  | nil =>
      intro s u t
      simp [DiscretePath.sigIntRev]
  | cons i W ih =>
      intro s u t
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (X.sigIntRev_intervalIntegrable s W i s u)
        (X.sigIntRev_intervalIntegrable s W i u t)
      have hcong : ∀ r, X.sigIntRev s W r * X.interpDeriv r i
          = ∑ k ∈ Finset.range (W.length + 1),
              X.sigIntRev s (W.drop k) u *
                (X.sigIntRev u (W.take k) r * X.interpDeriv r i) := by
        intro r
        rw [ih s u r, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring
      have hint : ∀ k ∈ Finset.range (W.length + 1), IntervalIntegrable
          (fun r => X.sigIntRev s (W.drop k) u *
            (X.sigIntRev u (W.take k) r * X.interpDeriv r i))
          MeasureTheory.volume u t :=
        fun k _ => (X.sigIntRev_intervalIntegrable u (W.take k) i u t).const_mul _
      calc
        X.sigIntRev s (i :: W) t =
            (∫ r in s..u, X.sigIntRev s W r * X.interpDeriv r i) +
              ∫ r in u..t, X.sigIntRev s W r * X.interpDeriv r i := by
          show (∫ r in s..t, _) = _
          rw [← hsplit]
        _ = X.sigIntRev s (i :: W) u +
            ∑ k ∈ Finset.range (W.length + 1),
              X.sigIntRev s (W.drop k) u * X.sigIntRev u (i :: W.take k) t := by
          congr 1
          rw [intervalIntegral.integral_congr (fun r _ => hcong r),
            intervalIntegral.integral_finsetSum hint]
          exact Finset.sum_congr rfl fun k _ => by
            rw [intervalIntegral.integral_const_mul]
            rfl
        _ = ∑ k ∈ Finset.range (W.length + 1 + 1),
              X.sigIntRev u ((i :: W).take k) t *
                X.sigIntRev s ((i :: W).drop k) u := by
          conv_rhs => rw [Finset.sum_range_succ']
          simp [List.take_succ_cons, List.drop_succ_cons, mul_comm, add_comm]
          simp [DiscretePath.sigIntRev]

/-- **Single-segment evaluation with endpoint parameter**: on segment `k`, anchored at the left
node, the coefficient is `(∏ letters) · (t − k)^{|W|} / |W|!` — the signature of one straight
segment.  Requires `t` in the closed segment. -/
theorem DiscretePath.sigIntRev_segment (X : DiscretePath d N) (k : Fin N) :
    ∀ (W : List (Fin d)) {t : ℝ},
      t ∈ Set.Icc ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1) →
      X.sigIntRev ((k : ℕ) : ℝ) W t
        = (W.map (X.incr k)).prod * (t - ((k : ℕ) : ℝ)) ^ W.length
            / (W.length.factorial : ℝ) := by
  intro W
  induction W with
  | nil =>
      intro t ht
      simp [DiscretePath.sigIntRev]
  | cons i W ih =>
      intro t ht
      have h_integrand :
          (∫ r in ((k : ℕ) : ℝ)..t,
            X.sigIntRev ((k : ℕ) : ℝ) W r * X.interpDeriv r i) =
          ∫ r in ((k : ℕ) : ℝ)..t,
            ((W.map (X.incr k)).prod *
                (r - ((k : ℕ) : ℝ)) ^ W.length /
                  (W.length.factorial : ℝ)) * X.incr k i := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume
          (((k : ℕ) : ℝ) + 1)] with r hrend
        intro hr
        rw [Set.uIoc_of_le ht.1] at hr
        have hr_closed : r ∈ Set.Icc ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1) :=
          ⟨hr.1.le, le_trans hr.2 ht.2⟩
        have hr_open : r ∈ Set.Ioo ((k : ℕ) : ℝ) (((k : ℕ) : ℝ) + 1) :=
          ⟨hr.1, lt_of_le_of_ne (le_trans hr.2 ht.2) hrend⟩
        rw [ih hr_closed, X.interpDeriv_eq_on_segment k i hr_open]
      calc
        X.sigIntRev ((k : ℕ) : ℝ) (i :: W) t =
            ∫ r in ((k : ℕ) : ℝ)..t,
              X.sigIntRev ((k : ℕ) : ℝ) W r * X.interpDeriv r i := rfl
        _ = ∫ r in ((k : ℕ) : ℝ)..t,
            ((W.map (X.incr k)).prod *
                (r - ((k : ℕ) : ℝ)) ^ W.length /
                  (W.length.factorial : ℝ)) * X.incr k i := h_integrand
        _ = ((W.map (X.incr k)).prod * X.incr k i /
              (W.length.factorial : ℝ)) *
            ∫ r in ((k : ℕ) : ℝ)..t,
              (r - ((k : ℕ) : ℝ)) ^ W.length := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro r _
          ring
        _ = ((W.map (X.incr k)).prod * X.incr k i /
              (W.length.factorial : ℝ)) *
            ((t - ((k : ℕ) : ℝ)) ^ (W.length + 1) / (W.length + 1)) := by
          congr 1
          rw [intervalIntegral.integral_comp_sub_right
            (fun x : ℝ => x ^ W.length) ((k : ℕ) : ℝ)]
          simp [integral_pow]
        _ = (((i :: W).map (X.incr k)).prod *
              (t - ((k : ℕ) : ℝ)) ^ (i :: W).length) /
                ((i :: W).length.factorial : ℝ) := by
          simp only [List.map_cons, List.prod_cons, List.length_cons]
          rw [Nat.factorial_succ]
          push_cast
          have hfac : (W.length.factorial : ℝ) ≠ 0 := by positivity
          have hsucc : (W.length : ℝ) + 1 ≠ 0 := by positivity
          field_simp

end LeanCode

namespace LeanCode

open scoped BigOperators

variable {d N : ℕ}

/-- Product of the segment exponentials of the FIRST `m` segments (algebraic side of the
segment-induction; `m = N` recovers `sigTrunc`). -/
noncomputable def DiscretePath.partialProd (X : DiscretePath d N) (m M : ℕ) : TensorAlg d :=
  (((List.finRange N).take m).map fun k => segExp (X.incr k) M).prod

private lemma DiscretePath.partialProd_succ (X : DiscretePath d N) (M : ℕ)
    {m : ℕ} (hm : m < N) :
    X.partialProd (m + 1) M =
      X.partialProd m M * segExp (X.incr (⟨m, hm⟩ : Fin N)) M := by
  simp only [DiscretePath.partialProd, List.map_take]
  rw [List.prod_take_succ _ _ (by simpa using hm)]
  congr 1
  simp

/-- **R6 core induction.** For any truncation level `M ≥ |w|` and `m ≤ N` segments, the
integral signature over `[0, m]` equals the coefficient of the partial product. -/
theorem DiscretePath.sigInt_eq_partialProd (X : DiscretePath d N) (M : ℕ) :
    ∀ (m : ℕ), m ≤ N → ∀ (w : FreeMonoid (Fin d)), (FreeMonoid.toList w).length ≤ M →
      X.sigInt 0 ((m : ℕ) : ℝ) w = X.partialProd m M w := by
  classical
  intro m
  induction m with
  | zero =>
      intro hm w hw
      norm_num
      simp only [DiscretePath.partialProd, List.take_zero, List.map_nil, List.prod_nil,
        MonoidAlgebra.one_def, Finsupp.single_apply]
      simp [eq_comm]
  | succ m ih =>
      intro hm w hw
      have hmN : m < N := by omega
      let km : Fin N := ⟨m, hmN⟩
      let V := FreeMonoid.toList w
      let L := V.reverse
      let n := V.length
      have hLlen : L.length = n := by simp [L, n]
      have hnM : n ≤ M := by simpa [n, V] using hw
      have hmle : m ≤ N := by omega
      have hend : (((m + 1 : ℕ) : ℝ)) ∈
          Set.Icc (((km : Fin N) : ℕ) : ℝ) ((((km : Fin N) : ℕ) : ℝ) + 1) := by
        simp [km]
      calc
        X.sigInt 0 (((m + 1 : ℕ) : ℝ)) w =
            X.sigIntRev 0 L (((m + 1 : ℕ) : ℝ)) := by
              rfl
        _ = ∑ k ∈ Finset.range (n + 1),
              X.sigIntRev (m : ℝ) (L.take k) (((m + 1 : ℕ) : ℝ)) *
                X.sigIntRev 0 (L.drop k) (m : ℝ) := by
              simpa [hLlen] using
                (X.sigIntRev_chen L 0 (m : ℝ) (((m + 1 : ℕ) : ℝ)))
        _ = ∑ j ∈ Finset.range (n + 1),
              X.partialProd m M (FreeMonoid.ofList (V.take j)) *
                segExp (X.incr km) M (FreeMonoid.ofList (V.drop j)) := by
              rw [← Finset.sum_flip (n := n) (f := fun j =>
                X.partialProd m M (FreeMonoid.ofList (V.take j)) *
                  segExp (X.incr km) M (FreeMonoid.ofList (V.drop j)))]
              apply Finset.sum_congr rfl
              intro k hk
              have hkn : k ≤ n := by
                simp only [Finset.mem_range] at hk
                omega
              have htlen : (L.take k).length = k := by
                simp [List.length_take, hLlen, Nat.min_eq_left hkn]
              have hseg :
                  X.sigIntRev (m : ℝ) (L.take k) (((m + 1 : ℕ) : ℝ)) =
                    ((L.take k).map (X.incr km)).prod / (k.factorial : ℝ) := by
                rw [X.sigIntRev_segment km (L.take k) hend]
                simp [km, htlen]
              have hdrop :
                  X.sigIntRev 0 (L.drop k) (m : ℝ) =
                    X.partialProd m M (FreeMonoid.ofList ((L.drop k).reverse)) := by
                have hlen :
                    (FreeMonoid.toList (FreeMonoid.ofList ((L.drop k).reverse))).length ≤ M := by
                  simp only [FreeMonoid.toList_ofList, List.length_reverse, List.length_drop]
                  rw [hLlen]
                  exact (Nat.sub_le _ _).trans hnM
                simpa [DiscretePath.sigInt] using
                  (ih hmle (FreeMonoid.ofList ((L.drop k).reverse)) hlen)
              have hsegExp :
                  segExp (X.incr km) M (FreeMonoid.ofList (V.drop (n - k))) =
                    ((V.drop (n - k)).map (X.incr km)).prod / (k.factorial : ℝ) := by
                rw [segExp_coeff]
                · simp only [FreeMonoid.toList_ofList]
                  have hdropLen : (V.drop (n - k)).length = k := by
                    simp only [List.length_drop, n]
                    omega
                  rw [hdropLen]
                · simp only [FreeMonoid.toList_ofList, List.length_drop]
                  change n - (n - k) ≤ M
                  omega
              rw [hseg, hdrop, hsegExp]
              have htake : L.take k = (V.drop (n - k)).reverse := by
                simpa [L, n] using (List.take_reverse (xs := V) (i := k))
              have hdrop' : (L.drop k).reverse = V.take (n - k) := by
                simp [L, n, List.drop_reverse]
              rw [htake, hdrop']
              simp only [List.map_reverse, List.prod_reverse]
              ring
        _ = (X.partialProd m M * segExp (X.incr km) M) w := by
              simpa [V, n] using
                (coeff_mul_split (X.partialProd m M) (segExp (X.incr km) M) w).symm
        _ = X.partialProd (m + 1) M w := by
              rw [X.partialProd_succ M hmN]

private lemma DiscretePath.partialProd_all (X : DiscretePath d N) (M : ℕ) :
    X.partialProd N M = sigTrunc X M := by
  simp only [DiscretePath.partialProd, sigTrunc, List.map_take]
  rw [List.take_of_length_le (by simp)]

/-- **R6 MAIN THEOREM (the bridge): the iterated-integral signature of the PL interpolation
equals the algebraic (Chen-product) signature.**  This welds the analytic Def 2.4 world to the
discrete engine: `sigInt` (paper's iterated integrals, R4) and `sigFull` (segment-exponential
product, Phase B) are the same object. -/
theorem DiscretePath.sigInt_eq_sigFull (X : DiscretePath d N) (w : FreeMonoid (Fin d)) :
    X.sigInt 0 ((N : ℕ) : ℝ) w = sigFull X w := by
  rw [sigFull]
  have h := X.sigInt_eq_partialProd (FreeMonoid.length w) N le_rfl w (by rfl)
  rw [X.partialProd_all] at h
  exact h

/-- **Bonus corollary (truncation stability, closing an old informal claim):** for `|w| ≤ M`
the fixed-`M` truncated product already gives the full-signature coefficient. -/
theorem DiscretePath.sigTrunc_stable (X : DiscretePath d N) (M : ℕ)
    (w : FreeMonoid (Fin d)) (hw : (FreeMonoid.toList w).length ≤ M) :
    sigTrunc X M w = sigFull X w := by
  have hM := X.sigInt_eq_partialProd M N le_rfl w hw
  have hlen := X.sigInt_eq_partialProd (FreeMonoid.length w) N le_rfl w (by rfl)
  rw [X.partialProd_all] at hM hlen
  exact hM.symm.trans (by simpa [sigFull] using hlen)

end LeanCode

namespace LeanCode

open scoped BigOperators

/-- **R7 (Def A.1, the genuine `T^(N)`).** The truncated tensor algebra as an actual subspace of
`T(ℝ^d)`: elements supported on words of length `≤ N`.  (Until R7 the codebase carried only the
dimension count `truncDim`; this is the space itself.) -/
noncomputable def truncSubmodule (d N : ℕ) : Submodule ℝ (TensorAlg d) :=
  Finsupp.supported ℝ ℝ {w : FreeMonoid (Fin d) | (FreeMonoid.toList w).length ≤ N}

theorem mem_truncSubmodule_iff {d N : ℕ} (X : TensorAlg d) :
    X ∈ truncSubmodule d N ↔ ∀ w : FreeMonoid (Fin d), N < (FreeMonoid.toList w).length → X w = 0 := by
  change (↑X.support : Set (FreeMonoid (Fin d))) ⊆
      {w | (FreeMonoid.toList w).length ≤ N} ↔ _
  constructor
  · intro h w hw
    by_contra hX
    have hwmem : w ∈ (X.support : Set (FreeMonoid (Fin d))) := by
      simpa [Finsupp.mem_support_iff] using hX
    have hle : (FreeMonoid.toList w).length ≤ N := h hwmem
    omega
  · intro h w hw
    change (FreeMonoid.toList w).length ≤ N
    by_contra hn
    have hne : X w ≠ 0 := by simpa [Finsupp.mem_support_iff] using hw
    exact hne (h w (by omega))

/-- Truncation projection `π_N` : kill all coefficients above level `N`. -/
noncomputable def truncProj (N : ℕ) {d : ℕ} (X : TensorAlg d) : TensorAlg d :=
  Finsupp.filter (fun w => (FreeMonoid.toList w).length ≤ N) X

@[simp] theorem truncProj_apply {d N : ℕ} (X : TensorAlg d) (w : FreeMonoid (Fin d)) :
    truncProj N X w = if (FreeMonoid.toList w).length ≤ N then X w else 0 := by
  exact Finsupp.filter_apply _ _ _

theorem truncProj_mem {d N : ℕ} (X : TensorAlg d) : truncProj N X ∈ truncSubmodule d N := by
  rw [mem_truncSubmodule_iff]
  intro w hw
  rw [truncProj_apply, if_neg]
  omega

theorem truncProj_of_mem {d N : ℕ} {X : TensorAlg d} (hX : X ∈ truncSubmodule d N) :
    truncProj N X = X := by
  ext w
  rw [truncProj_apply]
  by_cases hw : (FreeMonoid.toList w).length ≤ N
  · rw [if_pos hw]
  · rw [if_neg hw]
    exact ((mem_truncSubmodule_iff X).mp hX w (by omega)).symm

/-- The truncation projection is additive (with `truncProj_smul`: `π_N` is linear, as in the
paper; needed downstream when `π_N` meets sums/expectations). -/
theorem truncProj_add {d N : ℕ} (X Y : TensorAlg d) :
    truncProj N (X + Y) = truncProj N X + truncProj N Y := by
  ext w
  simp only [truncProj_apply, Finsupp.add_apply]
  by_cases hw : (FreeMonoid.toList w).length ≤ N <;> simp [hw]

/-- The truncation projection commutes with scalar multiplication. -/
theorem truncProj_smul {d N : ℕ} (c : ℝ) (X : TensorAlg d) :
    truncProj N (c • X) = c • truncProj N X := by
  ext w
  simp only [truncProj_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases hw : (FreeMonoid.toList w).length ≤ N <;> simp [hw]

private def wordsLEEquiv (d N : ℕ) :
    {w : FreeMonoid (Fin d) // (FreeMonoid.toList w).length ≤ N} ≃
      (Σ k : Fin (N + 1), List.Vector (Fin d) k) where
  toFun w := ⟨⟨(FreeMonoid.toList w.1).length, Nat.lt_succ_of_le w.2⟩,
    ⟨FreeMonoid.toList w.1, rfl⟩⟩
  invFun p := ⟨p.2.1, by
    change p.2.1.length ≤ N
    have h1 := p.2.2
    have h2 := p.1.isLt
    omega⟩
  left_inv w := rfl
  right_inv := by
    rintro ⟨⟨k, hk⟩, ⟨v, hv⟩⟩
    have hv' : v.length = k := hv
    subst hv'
    rfl

/-- Words of length `≤ N` form a Fintype (length stratification). -/
noncomputable instance wordsLEFintype (d N : ℕ) :
    Fintype {w : FreeMonoid (Fin d) // (FreeMonoid.toList w).length ≤ N} :=
  Fintype.ofEquiv _ (wordsLEEquiv d N).symm

theorem card_words_le (d N : ℕ) :
    Fintype.card {w : FreeMonoid (Fin d) // (FreeMonoid.toList w).length ≤ N} = truncDim d N := by
  classical
  rw [Fintype.card_congr (wordsLEEquiv d N)]
  rw [Fintype.card_sigma]
  simp_rw [card_words_len]
  rw [Fin.sum_univ_eq_sum_range]
  rfl

/-- **R7 dimension theorem (Def A.1's dimension claim, now about the actual space):**
`dim T^(N)(ℝ^d) = ∑_{k=0}^N d^k`. -/
theorem finrank_truncSubmodule (d N : ℕ) :
    Module.finrank ℝ (truncSubmodule d N) = truncDim d N := by
  classical
  calc
    Module.finrank ℝ (truncSubmodule d N) =
        Module.finrank ℝ
          ({w : FreeMonoid (Fin d) // (FreeMonoid.toList w).length ≤ N} →₀ ℝ) :=
      (Finsupp.supportedEquivFinsupp
        {w : FreeMonoid (Fin d) | (FreeMonoid.toList w).length ≤ N}).finrank_eq
    _ = Fintype.card
          {w : FreeMonoid (Fin d) // (FreeMonoid.toList w).length ≤ N} :=
      Module.finrank_finsupp_self ℝ
    _ = truncDim d N := card_words_le d N

/-- **The paper's honest truncated signature `𝕏^{≤M}`** — the re-projected object (recall
`sigTrunc` alone is the UNPROJECTED product of truncated exponentials, with spurious
coefficients above level `M`; review R4 finding #3).  By `sigTrunc_stable` its coefficients
below the cut agree with the full signature. -/
noncomputable def DiscretePath.sigTruncProj (X : DiscretePath d N) (M : ℕ) : TensorAlg d :=
  truncProj M (sigTrunc X M)

theorem DiscretePath.sigTruncProj_mem (X : DiscretePath d N) (M : ℕ) :
    X.sigTruncProj M ∈ truncSubmodule d M := by
  exact truncProj_mem _

@[simp] theorem DiscretePath.sigTruncProj_apply (X : DiscretePath d N) (M : ℕ)
    (w : FreeMonoid (Fin d)) :
    X.sigTruncProj M w
      = if (FreeMonoid.toList w).length ≤ M then sigFull X w else 0 := by
  rw [DiscretePath.sigTruncProj, truncProj_apply]
  split_ifs with h
  · exact X.sigTrunc_stable M w h
  · rfl

end LeanCode

namespace LeanCode

open scoped BigOperators ENNReal

variable {d N : ℕ}

/-- `ℓ∞` norm (extended-valued) of the level-`k` part of a tensor: sup of `‖A w‖ₑ` over words of
length exactly `k`.  One valid choice of level norm for the [LCL07] metric. -/
noncomputable def levelENorm (k : ℕ) {d : ℕ} (A : TensorAlg d) : ℝ≥0∞ :=
  ⨆ w : {w : FreeMonoid (Fin d) // (FreeMonoid.toList w).length = k}, ‖A w.1‖ₑ

@[simp] theorem levelENorm_zero (k d : ℕ) : levelENorm k (0 : TensorAlg d) = 0 := by
  refine le_antisymm (iSup_le fun w => ?_) bot_le
  have hz : (0 : TensorAlg d) w.1 = 0 := rfl
  rw [hz, enorm_zero]

/-- Partition-supremum variation sum for a two-parameter cost `Ψ(tᵢ, tᵢ₊₁)` (the two-parameter
analogue of `pVarSum`; monotone ℕ-sequences encode partitions).  Monotone sequences allow repeated
points; for functionals with non-vanishing positive-level diagonal the supremum is `∞`, so the
induced membership silently forces a unit diagonal — a paper-consistent strengthening
(multiplicative functionals have unit diagonal). -/
noncomputable def varSum₂ (Ψ : ℝ → ℝ → ℝ≥0∞) (s : Set ℝ) : ℝ≥0∞ :=
  ⨆ q : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s },
    ∑ i ∈ Finset.range q.1, Ψ (q.2.1 i) (q.2.1 (i + 1))

@[simp] theorem varSum₂_zero (s : Set ℝ) : varSum₂ (fun _ _ => 0) s = 0 := by
  refine le_antisymm (iSup_le fun q => ?_) bot_le
  simp

/-- **[LCL07] Def 1.5 (inhomogeneous p-variation distance), levelwise form**: for levels
`1 ≤ k ≤ Nlev`, the level-`k` piece is `(sup_P ∑ ‖(Φ−Ψ)ₖ(tᵢ,tᵢ₊₁)‖^{p/k})^{k/p}`; the distance
is the max (⨆) over levels.  ⚠ For `p < 1` (`⌊p⌋₊ = 0`) the level range is empty and the distance
is identically `0` — junk regime, paper assumes `p ≥ 1`. -/
noncomputable def roughDist (p : ℝ) (Nlev : ℕ) {d : ℕ}
    (Φ Ψ : ℝ → ℝ → TensorAlg d) (s : Set ℝ) : ℝ≥0∞ :=
  ⨆ k ∈ Finset.Icc 1 Nlev,
    (varSum₂ (fun a b => levelENorm k (Φ a b - Ψ a b) ^ (p / (k : ℝ))) s) ^ ((k : ℝ) / p)

theorem roughDist_self (p : ℝ) (hp : 0 < p) (Nlev : ℕ) {d : ℕ}
    (Φ : ℝ → ℝ → TensorAlg d) (s : Set ℝ) : roughDist p Nlev Φ Φ s = 0 := by
  simp only [roughDist, ENNReal.iSup_eq_zero]
  intro k
  by_cases hk : k ∈ Finset.Icc 1 Nlev
  · simp only [Finset.mem_Icc] at hk
    have hkpos : 0 < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk.1)
    have hpk : 0 < p / (k : ℝ) := div_pos hp hkpos
    have hkp : 0 < (k : ℝ) / p := div_pos hkpos hp
    simp [hk, hpk, hkp, ENNReal.zero_rpow_of_pos]
  · simp [hk]

/-- Two-parameter TRUNCATED signature functional of a PL path: the `T^(M)`-valued map
`(s, t) ↦ 𝕏^{≤M}_{s,t}` (coefficients `sigInt`, cut above level `M`).  This is the object
Def A.6 takes the closure of (for `M = ⌊p⌋`). -/
noncomputable def DiscretePath.sigIntTrunc (X : DiscretePath d N) (M : ℕ) (s t : ℝ) :
    TensorAlg d :=
  Finsupp.indicator
    ((@Finset.univ {w : FreeMonoid (Fin d) // (FreeMonoid.toList w).length ≤ M} _).map
      (Function.Embedding.subtype fun w => (FreeMonoid.toList w).length ≤ M))
    (fun w _ => X.sigInt s t w)

@[simp] theorem DiscretePath.sigIntTrunc_apply (X : DiscretePath d N) (M : ℕ) (s t : ℝ)
    (w : FreeMonoid (Fin d)) :
    X.sigIntTrunc M s t w
      = if (FreeMonoid.toList w).length ≤ M then X.sigInt s t w else 0 := by
  classical
  rw [DiscretePath.sigIntTrunc, Finsupp.indicator_apply]
  by_cases hw : (FreeMonoid.toList w).length ≤ M
  · have hmem : w ∈
        (@Finset.univ {v : FreeMonoid (Fin d) // (FreeMonoid.toList v).length ≤ M} _).map
          (Function.Embedding.subtype fun v => (FreeMonoid.toList v).length ≤ M) :=
      Finset.mem_map.mpr ⟨⟨w, hw⟩, Finset.mem_univ _, rfl⟩
    simp [hw, hmem]
  · have hmem : w ∉
        (@Finset.univ {v : FreeMonoid (Fin d) // (FreeMonoid.toList v).length ≤ M} _).map
          (Function.Embedding.subtype fun v => (FreeMonoid.toList v).length ≤ M) := by
      intro hmem
      rcases Finset.mem_map.mp hmem with ⟨v, _, hv⟩
      exact hw (hv ▸ v.2)
    simp [hw, hmem]

/-- **DEPRECATED (F10-B4)** — superseded by `IsSmoothSigFunctional`; kept for the historical
R8 record and comparison lemmas.

Generator set of Def A.6, **repaired twice** (reviews R8 rounds 1–2): truncated signature
functionals of piecewise-linear paths **up to affine time change** `t ↦ lam·t + c`, `lam ≥ 0`
(= uniform-mesh PL paths with arbitrary mesh `1/lam` and offset — the mesh refines arbitrarily
inside any window, so the round-1 non-density counterexamples (t², zero-Lévy-area) do not apply;
the fixed integer-knot version was provably not dense).  Affine — not general continuous
monotone — time changes, because a singular (Cantor-staircase) monotone change would ENLARGE the
class beyond PL/smooth signatures at `p = 1` (round-2 finding).  The classical density of
uniform-mesh PL signatures among smooth-path signatures is cited, not formalized. -/
def IsPLSigFunctional (M : ℕ) {d : ℕ} (Φ : ℝ → ℝ → TensorAlg d) : Prop :=
  ∃ (n : ℕ) (X : DiscretePath d n) (lam c : ℝ), 0 ≤ lam ∧
    Φ = fun s t => X.sigIntTrunc M (lam * s + c) (lam * t + c)

/-- **Paper-literal generator of Def A.6 (F10-B4)**: truncated `sigBV` signature
functionals of piecewise-smooth continuous BV paths (Def 2.4's "(piecewise) smooth path").
Replaces the earlier PL + affine-time-change generator (see `IsPLSigFunctional`, now
retained only as a historical/deprecated predicate): piecewise-smooth paths subsume PL
paths (so the old generator's reach is preserved via `sigBV_toBVPathOn`), and no cited
density fact nor time-change patch is needed at definition level. -/
def IsSmoothSigFunctional (M : ℕ) {d : ℕ} (Φ : ℝ → ℝ → TensorAlg d) : Prop :=
  ∃ Y : BVPathOn d, Y.PiecewiseSmooth ∧ Φ = fun s t => Y.sigBVTrunc M s t

/-- **F10-B4 (paper-literal Def A.6).** Geometric p-rough paths over `s`: two-parameter
`T^(⌊p⌋)`-valued, level-0-normalized, unit-diagonal functionals that are ε-approximable by
piecewise-smooth BV-path signature functionals in the [LCL07] p-variation distance.
The structural conditions (support / normalization / diagonal) restrict membership to honest
truncated multiplicative-functional candidates — without them the distance (blind to level 0 and
levels > ⌊p⌋) would admit junk-decorated members (review R8, BLOCKER-2); the unit diagonal also
makes the monotone-sequence encoding of partitions exact for members (repeated points cost 0).
**Domain = the ordered simplex** (paper's Δ_T): all structural conditions and the distance
sample only pairs `a ≤ b`; values of `Φ` at `a > b` are out of scope and carry no meaning
(round-2 finding: the distance cannot observe reverse pairs, so constraining them would be
vacuous pretense — instead they are declared irrelevant).
⚠ Junk regime: for `p < 1`, `⌊p⌋₊ = 0`, the distance is identically `0` and the
ε-condition is vacuous — the paper's standing assumption is `p ≥ 1`; use only there.
Paper instance: `s = Set.Icc 0 T`.

Norm-independence remark (2026-07-29): each tensor level `k ≤ ⌊p⌋` is finite-dimensional
(dimension `d^k`), where all norms are equivalent; equivalent level norms change `roughDist`
by fixed constants only, hence give the same ε-approximable sets and the same
`GeomRoughPathOn`.  The paper's freedom of tensor-norm choice is therefore vacuous at
truncated level — our `ℓ∞` `levelENorm` is a harmless representative.

Generator evolution (R8 → F10-B4): R8's generator was PL signatures up to affine time
change (two review rounds: fixed-knot PL provably not dense; singular time changes enlarge
the class at p = 1), resting on a cited density fact.  F10-B4 replaces it by the
paper-literal piecewise-smooth class, PL included via the welded `sigBV = sigInt`
(`sigBV_toBVPathOn`); the citation and the time-change patch are both gone. -/
def GeomRoughPathOn (p : ℝ) {d : ℕ} (s : Set ℝ) : Set (ℝ → ℝ → TensorAlg d) :=
  {Φ | (∀ a ∈ s, ∀ b ∈ s, a ≤ b → Φ a b ∈ truncSubmodule d ⌊p⌋₊)
     ∧ (∀ a ∈ s, ∀ b ∈ s, a ≤ b → Φ a b 1 = 1)
     ∧ (∀ a ∈ s, Φ a a = 1)
     ∧ ∀ ε : ℝ≥0∞, 0 < ε →
         ∃ Ψ, IsSmoothSigFunctional (⌊p⌋₊ : ℕ) Ψ ∧ roughDist p ⌊p⌋₊ Φ Ψ s < ε}

/-- Level-0 coefficient of the integral signature is `1` (for every `s t`). -/
@[simp] theorem DiscretePath.sigInt_one (X : DiscretePath d N) (s t : ℝ) :
    X.sigInt s t 1 = 1 := by
  simp [DiscretePath.sigInt, DiscretePath.sigIntRev]

/-- The truncated signature functional is supported in `T^(M)`. -/
theorem DiscretePath.sigIntTrunc_mem_trunc (X : DiscretePath d N) (M : ℕ) (s t : ℝ) :
    X.sigIntTrunc M s t ∈ truncSubmodule d M := by
  rw [mem_truncSubmodule_iff]
  intro w hw
  rw [DiscretePath.sigIntTrunc_apply, if_neg]
  omega

/-- Level-0 normalization of the truncated signature functional. -/
@[simp] theorem DiscretePath.sigIntTrunc_empty (X : DiscretePath d N) (M : ℕ) (s t : ℝ) :
    X.sigIntTrunc M s t 1 = 1 := by
  simp [DiscretePath.sigIntTrunc_apply]

/-- Unit diagonal: `𝕏^{≤M}_{a,a} = 1` (the algebra unit of `TensorAlg`). -/
theorem DiscretePath.sigIntTrunc_diagonal (X : DiscretePath d N) (M : ℕ) (a : ℝ) :
    X.sigIntTrunc M a a = 1 := by
  classical
  ext w
  rw [DiscretePath.sigIntTrunc_apply, DiscretePath.sigInt_same]
  simp only [MonoidAlgebra.one_def, Finsupp.single_apply]
  by_cases hwM : (FreeMonoid.toList w).length ≤ M
  · rw [if_pos hwM]
    simp only [eq_comm]
  · rw [if_neg hwM]
    have hw : w ≠ 1 := by
      intro hw
      subst w
      simp at hwM
    simp [Ne.symm hw]

/-- sigBVTrunc of the PL bundle agrees with sigIntTrunc on ordered pairs (B3 welding,
truncated levels). -/
theorem DiscretePath.sigBVTrunc_toBVPathOn {d N : ℕ} (X : DiscretePath d N) (M : ℕ)
    {a b : ℝ} (hab : a ≤ b) :
    X.toBVPathOn.sigBVTrunc M a b = X.sigIntTrunc M a b := by
  ext w
  rw [BVPathOn.sigBVTrunc_apply, DiscretePath.sigIntTrunc_apply]
  by_cases hw : (FreeMonoid.toList w).length ≤ M
  · rw [if_pos hw, if_pos hw]
    exact X.sigBV_toBVPathOn hab w
  · rw [if_neg hw, if_neg hw]

/-- The PL bundle's `sigBVTrunc` and `sigIntTrunc` functionals have zero `roughDist`.
The orientation is the one needed by R11: `sigIntTrunc` first, smooth generator second. -/
theorem DiscretePath.roughDist_sigBVTrunc_sigIntTrunc {d N : ℕ} (X : DiscretePath d N)
    {p : ℝ} (hp : 0 < p) (s : Set ℝ) :
    roughDist p ⌊p⌋₊ (fun a b => X.sigIntTrunc ⌊p⌋₊ a b)
      (fun a b => X.toBVPathOn.sigBVTrunc ⌊p⌋₊ a b) s = 0 := by
  simp only [roughDist, ENNReal.iSup_eq_zero]
  intro k
  by_cases hk : k ∈ Finset.Icc 1 ⌊p⌋₊
  · simp only [Finset.mem_Icc] at hk
    have hkpos : 0 < (k : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk.1)
    have hpk : 0 < p / (k : ℝ) := div_pos hp hkpos
    have hkp : 0 < (k : ℝ) / p := div_pos hkpos hp
    have hvar :
        varSum₂
          (fun a b =>
            levelENorm k
                (X.sigIntTrunc ⌊p⌋₊ a b - X.toBVPathOn.sigBVTrunc ⌊p⌋₊ a b) ^
              (p / (k : ℝ)))
          s = 0 := by
      refine le_antisymm ?_ bot_le
      apply iSup_le
      rintro ⟨n, u, hu, hus⟩
      rw [nonpos_iff_eq_zero]
      apply Finset.sum_eq_zero
      intro i hi
      have hab : u i ≤ u (i + 1) := hu (Nat.le_succ i)
      have heq :
          X.sigIntTrunc ⌊p⌋₊ (u i) (u (i + 1)) -
              X.toBVPathOn.sigBVTrunc ⌊p⌋₊ (u i) (u (i + 1)) = 0 :=
        sub_eq_zero.mpr (X.sigBVTrunc_toBVPathOn ⌊p⌋₊ hab).symm
      change
        levelENorm k
            (X.sigIntTrunc ⌊p⌋₊ (u i) (u (i + 1)) -
              X.toBVPathOn.sigBVTrunc ⌊p⌋₊ (u i) (u (i + 1))) ^
          (p / (k : ℝ)) = 0
      rw [heq, levelENorm_zero, ENNReal.zero_rpow_of_pos hpk]
    simp [hk, hvar, hkp, ENNReal.zero_rpow_of_pos]
  · simp [hk]

/-- **R11 (Remark A.4, F10-B4).** For `1 ≤ p` (the paper's regime — for `p < 1` the ambient
set degenerates, see `GeomRoughPathOn`), the truncated signature of a piecewise-linear path is a
geometric p-rough path: it satisfies the structural conditions, and its welded BV bundle is a
piecewise-smooth generator at distance zero. -/
theorem DiscretePath.sigIntTrunc_mem_geomRoughPathOn (X : DiscretePath d N)
    {p : ℝ} (hp : 1 ≤ p) (s : Set ℝ) :
    (fun a b => X.sigIntTrunc ⌊p⌋₊ a b) ∈ GeomRoughPathOn p s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun a _ b _ _ => X.sigIntTrunc_mem_trunc _ _ _
  · exact fun a _ b _ _ => X.sigIntTrunc_empty _ _ _
  · exact fun a _ => X.sigIntTrunc_diagonal _ _
  · intro ε hε
    refine ⟨fun a b => X.toBVPathOn.sigBVTrunc ⌊p⌋₊ a b, ?_, ?_⟩
    · exact ⟨X.toBVPathOn, X.toBVPathOn_piecewiseSmooth, rfl⟩
    · rw [X.roughDist_sigBVTrunc_sigIntTrunc (by linarith : (0 : ℝ) < p) s]
      exact hε

end LeanCode

namespace LeanCode

open scoped BigOperators ENNReal

variable {d N : ℕ}

/-! ### Thm A.7 ([LCL07] Thm 3.7, Lyons extension) — historical R9 record (attempted & withdrawn)

**SUPERSEDED (2026-07-29; ledger sync 2026-08-07)**: the control machinery demanded at the end
of this block was subsequently built and A.7 is now axiomatized faithfully as `lyons_extension`
in `A7.lean` (one-step `⌊p⌋ → ⌊p⌋+1`, uniqueness on the simplex; not iterable as stated).  The
"cited-only / no Lean object" status lines below are kept only as the historical record of the
R9 falsifications.

An axiomatization was attempted (R9, 2026-07-23) and **withdrawn after dual review falsified it**:

* a first rendering (uniqueness over supported finite-`roughDist` extensions on ordered pairs of a
  general `s : Set ℝ`) is FALSE — on `s = {0,1}` a level-`(⌊p⌋+1)` decoration at the single ordered
  pair has finite sup-sum p-variation, breaking uniqueness (sol counterexample);
* strengthening to interval domains **and** Chen multiplicativity still fails: an additive
  step-function perturbation at level `⌊p⌋+1` preserves multiplicativity and has finite sup-sums
  (jump-blind at exponents `p/k < 1`), so uniqueness still breaks; moreover the existence clause is
  trivially witnessed by zero-padding, leaving no extension content (Fable counterexamples).

The faithful statement requires **control machinery**: a superadditive control `ω` continuous and
vanishing on the diagonal, with `‖Ψᵏ(s,t)‖ ≤ ω(s,t)^{k/p}` domination, plus a multiplicativity
conclusion — [LCL07] Thm 3.7's actual hypotheses.  Formalizing controls is deliberately deferred;
until then A.7 stays cited-only (the pre-R8 status, now with a precise list of what is missing).
No Lean object is emitted — the project's iron rule: no axiom unless literally true as quantified. -/

/-! `shuffle_length` (every interleaving has length `|u| + |v|`) was deduplicated
(audit 2026-08-07): the canonical copy now lives in `CharAlgebra.lean` (one-line corollary
of `shuffle_mem_perm`); the hand-rolled induction that used to sit here is deleted. -/

/-- Pairing a basis-word shuffle is the sum of the values on its interleavings. -/
theorem pairL_shuffleSingle (u v : FreeMonoid (Fin d))
    (f : FreeMonoid (Fin d) → ℝ) :
    pairL (shuffleSingle u v) f =
      ((shuffle (FreeMonoid.toList u) (FreeMonoid.toList v)).map
        (fun w => f (FreeMonoid.ofList w))).sum := by
  rw [shuffleSingle]
  change Finsupp.linearCombination ℝ f
      (((shuffle (FreeMonoid.toList u) (FreeMonoid.toList v)).map
        fun w => Finsupp.single (FreeMonoid.ofList w) (1 : ℝ)).sum) = _
  rw [map_list_sum]
  apply congrArg List.sum
  rw [List.map_map]
  apply List.map_congr_left
  intro w hw
  rw [Function.comp_apply, Finsupp.linearCombination_single, one_smul]

/-- **Lemma A.8 rehomed (AXIOM, analytic limit step).**  Every geometric p-rough path is a
shuffle character **within its truncation budget**: for ordered pairs of `s` and words with
`|u| + |v| ≤ ⌊p⌋`, the pairing of the shuffle against the coefficients factors.  This is the
paper's Lemma A.8 stated on the genuine Def A.6 space (previously it lived on the PL engine
`sigFull` only, via `sig_isSigChar`).

**Truth argument (rewritten after the F10-B4 re-anchoring; dual review 2026-07-29 —
both reviewers independently reconstructed this chain and PASSED the axiom)**:
1. *Pointwise levelwise convergence*: for a fixed ordered pair `(a,b)` and level
   `1 ≤ k ≤ ⌊p⌋`, the one-increment partition `a, b, b, …` shows
   `levelENorm k (Φ a b − Ψ a b) ≤ roughDist Φ Ψ`, so the ε-approximation clause gives
   coefficientwise convergence of generator values to `Φ a b` at every sampled word
   (level 0 is pinned to `1` by the structural condition on both sides).
2. *Generators are characters*: generator values are truncated `sigBV` coefficients of
   continuous BV paths; their measures are ATOMLESS (machine-checked), integrability is
   machine-checked (no `integral_undef` escape), and the classical Ree shuffle identity
   holds for iterated Stieltjes integrals of continuous BV integrators (product-simplex
   Fubini + null tie-sets).  This step is TRUE BUT UNFORMALIZED, and since generators
   belong to `GeomRoughPathOn` (distance 0), the axiom genuinely ASSUMES it — the
   machine-checked instance `sigIntTrunc_truncChar` below covers only the PL path at the
   single ordered pair `(0, N)`.  (Sharpest known counterexample pressure: paths WITH
   jumps break the shuffle identity under the `Ioc` convention — blocked here by
   `BVPathOn.cont`; review record.)
3. *Limit passage*: the shuffle identity at `(a,b)` for `|u|+|v| ≤ ⌊p⌋` involves finitely
   many in-budget coefficients; finite sums and products preserve pointwise limits.
Robustness note: the argument only needs "continuous BV" of the generators, so the
axiom's truth is insensitive to the exact smoothness grade of `PiecewiseSmooth`.

**Re-anchoring note (F10-B4, 2026-07-29)**: the generator of `GeomRoughPathOn` changed
from PL-with-affine-time-change to the piecewise-smooth class (paper-ALIGNED reading of
Def 2.4's "(piecewise) smooth"; note Def A.6 literally says "smooth" — the classical
closure equivalence piecewise-smooth vs smooth is NOT formalized, recorded as an honest
gap, review m-item).  The axiom's Lean text is unchanged but its scope grew with the
definition; re-submitted to dual review with this batch: **PASS, judged literally true
as quantified** (incl. `p ∈ [1,2)` degenerate budget, `d = 0`, and `T = 0`). -/
axiom geomRoughPath_shuffle {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {s : Set ℝ}
    (Φ : ℝ → ℝ → TensorAlg d) (hΦ : Φ ∈ GeomRoughPathOn p s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b)
    (u v : FreeMonoid (Fin d))
    (huv : (FreeMonoid.toList u).length + (FreeMonoid.toList v).length ≤ ⌊p⌋₊) :
    pairL (shuffleSingle u v) (fun w => Φ a b w) = Φ a b u * Φ a b v

/-- **Lemma A.8, functional form — finitely-supported, within the truncation budget
(audit 2026-08-07, U5; dual review 2026-08-07).** The paper states A.8 for functionals
`ℓ₁, ℓ₂ ∈ T((ℝ^d)^*)` on the FULL signature `X^{<∞}`; the axiom `geomRoughPath_shuffle`
states it on basis words of the `⌊p⌋`-truncated object.  This corollary lifts the axiom
from basis words to functionals by bilinearity — the "general" is in the functional slot
ONLY.  Two honest scope reductions remain, both inherited and both necessary: (i) the
level budget `hbudget` (without it the statement is FALSE on truncated objects — e.g.
`p ∈ [1,2)`, `l₁ = l₂ =` a single letter: LHS is a square of a level-1 coefficient,
RHS pairs only length-2 words, which the truncation kills); (ii) `SigDual` is finitely
supported, whereas the paper's dual space also contains infinite-order functionals.
The budget-free full-order A.8 would need an iterable Lyons extension, which
`lyons_extension` (A7.lean) as stated is not. -/
theorem geomRoughPath_pairL_shuffleAlg {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {s : Set ℝ}
    (Φ : ℝ → ℝ → TensorAlg d) (hΦ : Φ ∈ GeomRoughPathOn p s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b)
    (l₁ l₂ : SigDual d)
    (hbudget : ∀ u ∈ l₁.support, ∀ v ∈ l₂.support,
      (FreeMonoid.toList u).length + (FreeMonoid.toList v).length ≤ ⌊p⌋₊) :
    pairL l₁ (fun w => Φ a b w) * pairL l₂ (fun w => Φ a b w)
      = pairL (shuffleAlg l₁ l₂) (fun w => Φ a b w) := by
  have hA : pairL (shuffleAlg l₁ l₂) (fun w => Φ a b w)
      = l₁.sum fun u ca => l₂.sum fun v cb =>
        (ca * Φ a b u) * (cb * Φ a b v) := by
    rw [shuffleAlg, pairL_finsuppSum]
    refine Finsupp.sum_congr ?_; intro u hu
    rw [pairL_finsuppSum]
    refine Finsupp.sum_congr ?_; intro v hv
    rw [pairL_smul,
      geomRoughPath_shuffle hp Φ hΦ ha hb hab u v (hbudget u hu v hv)]
    ring
  have hB : pairL l₁ (fun w => Φ a b w) * pairL l₂ (fun w => Φ a b w)
      = l₁.sum fun u ca => l₂.sum fun v cb =>
        (ca * Φ a b u) * (cb * Φ a b v) := by
    rw [pairL, pairL, Finsupp.sum_mul]
    refine Finsupp.sum_congr ?_; intro u _
    rw [Finsupp.mul_sum]
  rw [hA, hB]

/-- **Truncation triangle, leg 1 (audit 2026-08-07, U2).** Over the full window `[0, N]`
(endpoint pair `s = 0`, `t = N`) the truncated iterated-integral signature IS the
projected algebraic truncated signature: the paper's `𝕏^{≤M}` is one object, not two. -/
theorem DiscretePath.sigIntTrunc_eq_sigTruncProj (X : DiscretePath d N) (M : ℕ) :
    X.sigIntTrunc M 0 ((N : ℕ) : ℝ) = X.sigTruncProj M := by
  ext w
  rw [DiscretePath.sigIntTrunc_apply, DiscretePath.sigTruncProj_apply]
  split_ifs with h
  · exact X.sigInt_eq_sigFull w
  · rfl

/-- **Truncation triangle, closed (audit 2026-08-07, U2).** All three truncated signatures
agree over the full window `[0, N]`: BV (Stieltjes) = PL iterated-integral = algebraic
(Chen).  Stated for the PL interpolation of a discrete path — no claim about general BV
paths or general sub-windows. -/
theorem DiscretePath.sigBVTrunc_eq_sigTruncProj (X : DiscretePath d N) (M : ℕ) :
    X.toBVPathOn.sigBVTrunc M 0 ((N : ℕ) : ℝ) = X.sigTruncProj M := by
  rw [X.sigBVTrunc_toBVPathOn M (by exact_mod_cast (Nat.cast_nonneg N : (0:ℝ) ≤ (N:ℕ))),
    X.sigIntTrunc_eq_sigTruncProj M]

end LeanCode
