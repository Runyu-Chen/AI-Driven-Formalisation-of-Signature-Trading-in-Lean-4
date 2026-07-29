import LeanCode.LeadLag
import LeanCode.SigBridge
import LeanCode.Shuffle

namespace LeanCode

open scoped BigOperators

variable {d e q N : ℕ}

/-- Prefix path: the first `k` segments (nodes `0…k`) of `X`. -/
def DiscretePath.take (X : DiscretePath d N) (k : ℕ) (hk : k ≤ N) : DiscretePath d k where
  pts := fun j => X.pts ⟨j, by omega⟩

/-- **Paper's shift operator `ℓ ↦ ℓ f(a)`** (Thm 2.11): embed the word into the lag block
and append one lead letter. -/
def shiftWord (q : ℕ) (a : Fin q) (w : FreeMonoid (Fin q)) : FreeMonoid (Fin (q + q)) :=
  (FreeMonoid.map (Fin.castAdd q)) w * FreeMonoid.of (Fin.natAdd q a)

/-- Shift operator on functionals: `shiftOp a ℓ = ℓ f(a)`. -/
noncomputable def shiftOp (a : Fin q) (l : SigDual q) : SigDual (q + q) :=
  Finsupp.mapDomain (shiftWord q a) l

/-- **Def 2.7 (discrete): signature trading strategy** at node `k`: `ξ_k = ⟨ℓ, S(Z|_{0..k})⟩`. -/
noncomputable def sigStrategy (l : SigDual q) (Z : DiscretePath q (N + 1)) (k : Fin N) : ℝ :=
  pairL l (sigFull (Z.take k (by omega)))

/-- **Def 2.9 (discrete, via Thm 2.10): PnL as the Hoff delayed sum** — strategy at node `k`
paired with the DELAYED increment `δ_{k+1}` (the discrete Itô integral of the Hoff chain).
`A m` = coordinate of asset `m` inside the market path.  NOTE (review 2026-07-29): allowing an
arbitrary coordinate map `A` is a generalisation beyond the paper (any coordinate may be
"traded"); the paper's statement is the `A = assetCoord e` specialisation
(`sigPnL_marketFactor`). -/
noncomputable def sigPnL (l : Fin d → SigDual q) (A : Fin d → Fin q)
    (Z : DiscretePath q (N + 1)) : ℝ :=
  ∑ m : Fin d, ∑ k : Fin N, sigStrategy (l m) Z k * Z.incr k.succ (A m)

/-- Nodewise juxtaposition of two paths (assets ⊕ factors). -/
def DiscretePath.append2 (X : DiscretePath d N) (F : DiscretePath e N) :
    DiscretePath (d + e) N where
  pts := fun k => Fin.append (X.pts k) (F.pts k)

/-- **Def 2.6 (discrete): market factor process** `Ẑ = (t, X, f)` — time coordinate 0
(via `timeAugAt`'s `Fin.cons`), then `d` assets, then `e` factors. -/
def marketFactorAt (τ : Fin (N + 1) → ℝ) (X : DiscretePath d N) (F : DiscretePath e N) :
    DiscretePath (d + e + 1) N :=
  timeAugAt τ (X.append2 F)

/-- Coordinate of tradable asset `m` inside the market factor path (skip time = index 0). -/
def assetCoord (e : ℕ) (m : Fin d) : Fin (d + e + 1) := (Fin.castAdd e m).succ

theorem finRange_take_map (n k : ℕ) (hk : k ≤ n) (f : Fin n → TensorAlg d) :
    ((List.finRange n).take k).map f
      = (List.finRange k).map (fun j : Fin k => f ⟨j.val, lt_of_lt_of_le j.isLt hk⟩) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hk]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_take, List.getElem_finRange]
    congr 1

theorem segExp_coeff_zero_letter (v : Fin d → ℝ) (M : ℕ) (w : FreeMonoid (Fin d))
    (hw : (FreeMonoid.toList w).length ≤ M)
    (c : Fin d) (hc : c ∈ FreeMonoid.toList w) (hv : v c = 0) :
    segExp v M w = 0 := by
  rw [segExp_coeff v M w hw,
      List.prod_eq_zero (hv ▸ List.mem_map_of_mem hc), zero_div]

theorem segExp_coeff_single (v : Fin d → ℝ) (M : ℕ) (hM : 1 ≤ M) (a : Fin d) :
    segExp v M (FreeMonoid.of a) = v a := by
  rw [segExp_coeff v M (FreeMonoid.of a) (by simpa using hM)]
  simp

theorem pairL_mapDomain {d e : ℕ} (f : FreeMonoid (Fin d) → FreeMonoid (Fin e))
    (l : SigDual d) (X : FreeMonoid (Fin e) → ℝ) :
    pairL (Finsupp.mapDomain f l) X = pairL l (fun w => X (f w)) := by
  classical
  show (Finsupp.mapDomain f l).sum (fun w c => c * X w) = l.sum (fun w c => c * X (f w))
  exact Finsupp.sum_mapDomain_index (by simp) (by intro w c₁ c₂; ring)

private theorem pnl_partialProd_succ (X : DiscretePath d N) (M : ℕ)
    {m : ℕ} (hm : m < N) :
    X.partialProd (m + 1) M =
      X.partialProd m M * segExp (X.incr (⟨m, hm⟩ : Fin N)) M := by
  simp only [DiscretePath.partialProd, List.map_take]
  rw [List.prod_take_succ _ _ (by simpa using hm)]
  congr 1
  simp

private theorem pnl_partialProd_all (X : DiscretePath d N) (M : ℕ) :
    X.partialProd N M = sigTrunc X M := by
  simp only [DiscretePath.partialProd, sigTrunc, List.map_take]
  rw [List.take_of_length_le (by simp)]

/-- Prefix signature = partial product, any truncation `M ≥ |w|`. -/
theorem DiscretePath.sigFull_take {n : ℕ} (Z : DiscretePath q n) (k : ℕ) (hk : k ≤ n)
    (M : ℕ) (w : FreeMonoid (Fin q)) (hw : (FreeMonoid.toList w).length ≤ M) :
    sigFull (Z.take k hk) w = Z.partialProd k M w := by
  have hincr : ∀ (j : Fin k), (Z.take k hk).incr j = Z.incr ⟨j, by omega⟩ := by
    intro j
    funext i
    simp [DiscretePath.take, DiscretePath.incr, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]
  have htrunc : sigTrunc (Z.take k hk) M = Z.partialProd k M := by
    simp only [sigTrunc, DiscretePath.partialProd]
    rw [finRange_take_map n k hk]
    apply congrArg List.prod
    apply List.map_congr_left
    intro j hj
    congr 1
  rw [← htrunc]
  exact ((Z.take k hk).sigTrunc_stable M w hw).symm

private theorem shiftWord_toList (a : Fin q) (w : FreeMonoid (Fin q)) :
    FreeMonoid.toList (shiftWord q a w) =
      (FreeMonoid.toList w).map (Fin.castAdd q) ++ [Fin.natAdd q a] := by
  simp [shiftWord, FreeMonoid.toList_mul, FreeMonoid.toList_map, FreeMonoid.toList_of]

private theorem shiftWord_length (a : Fin q) (w : FreeMonoid (Fin q)) :
    (FreeMonoid.toList (shiftWord q a w)).length =
      (FreeMonoid.toList w).length + 1 := by
  simp [shiftWord_toList]

private theorem segExp_coeff_one (v : Fin d → ℝ) (M : ℕ) :
    segExp v M (1 : FreeMonoid (Fin d)) = 1 := by
  rw [segExp_coeff v M 1 (by simp)]
  simp

private theorem hoff_even_lag_segExp_zero (Z : DiscretePath q (N + 1)) (M k : ℕ)
    (hk : k < N) (u : FreeMonoid (Fin q))
    (huM : (FreeMonoid.toList u).length ≤ M) (hu : u ≠ 1) :
    segExp ((hoffLeadLag Z).incr ⟨2 * k, by omega⟩) M
        ((FreeMonoid.map (Fin.castAdd q)) u) = 0 := by
  rcases hL : FreeMonoid.toList u with _ | ⟨i, L⟩
  · exfalso
    apply hu
    apply FreeMonoid.toList.injective
    simpa using hL
  · exact segExp_coeff_zero_letter
      ((hoffLeadLag Z).incr ⟨2 * k, by omega⟩) M
      ((FreeMonoid.map (Fin.castAdd q)) u)
      (by simpa [FreeMonoid.toList_map] using huM)
      (Fin.castAdd q i)
      (by simp [FreeMonoid.toList_map, hL])
      (hoffLeadLag_incr_even_lag Z k hk i)

private theorem hoff_odd_lag_segExp (Z : DiscretePath q (N + 1)) (M k : ℕ)
    (hk : k < N) (u : FreeMonoid (Fin q))
    (huM : (FreeMonoid.toList u).length ≤ M) :
    segExp ((hoffLeadLag Z).incr ⟨2 * k + 1, by omega⟩) M
        ((FreeMonoid.map (Fin.castAdd q)) u) =
      segExp (Z.incr ⟨k, by omega⟩) M u := by
  rw [segExp_coeff, segExp_coeff]
  · simp only [FreeMonoid.toList_map, List.length_map]
    congr 1
    apply congrArg List.prod
    simp only [List.map_map]
    apply List.map_congr_left
    intro i hi
    exact hoffLeadLag_incr_odd_lag Z k hk i
  · simpa [FreeMonoid.toList_map] using huM
  · simpa [FreeMonoid.toList_map] using huM

private theorem hoff_mul_even_lag (Z : DiscretePath q (N + 1)) (M k : ℕ)
    (hk : k < N) (A : TensorAlg (q + q)) (u : FreeMonoid (Fin q))
    (huM : (FreeMonoid.toList u).length ≤ M) :
    (A * segExp ((hoffLeadLag Z).incr ⟨2 * k, by omega⟩) M)
        ((FreeMonoid.map (Fin.castAdd q)) u) =
      A ((FreeMonoid.map (Fin.castAdd q)) u) := by
  classical
  rw [coeff_mul_split]
  simp only [FreeMonoid.toList_map, List.length_map]
  let n := (FreeMonoid.toList u).length
  have hnmem : n ∈ Finset.range (n + 1) := by simp [n]
  rw [Finset.sum_eq_single n]
  · have htake :
        ((FreeMonoid.toList u).map (Fin.castAdd q)).take n =
          (FreeMonoid.toList u).map (Fin.castAdd q) := by
        simp [n]
    have hdrop :
        ((FreeMonoid.toList u).map (Fin.castAdd q)).drop n = [] := by
        simp [n]
    rw [htake, hdrop]
    simp only [FreeMonoid.ofList_map, FreeMonoid.ofList_toList,
      FreeMonoid.ofList_nil]
    rw [segExp_coeff_one]
    simp
  · intro s hs hsn
    have hsn' : s < n := by
      have := Finset.mem_range.mp hs
      omega
    let v : FreeMonoid (Fin q) :=
      FreeMonoid.ofList ((FreeMonoid.toList u).drop s)
    have hvM : (FreeMonoid.toList v).length ≤ M := by
      simp only [v, FreeMonoid.toList_ofList, List.length_drop]
      exact (Nat.sub_le _ _).trans huM
    have hv : v ≠ 1 := by
      intro hv
      have hlen := congrArg (fun x => (FreeMonoid.toList x).length) hv
      simp only [v, FreeMonoid.toList_ofList, List.length_drop,
        FreeMonoid.toList_one, List.length_nil] at hlen
      omega
    have hz := hoff_even_lag_segExp_zero Z M k hk v hvM hv
    simp only [← List.map_drop, FreeMonoid.ofList_map] at hz ⊢
    rw [hz, mul_zero]
  · exact fun h => (h hnmem).elim

private theorem hoff_mul_odd_lag
    (Z : DiscretePath q (N + 1)) (M k : ℕ) (hk : k < N)
    (A : TensorAlg (q + q)) (B : TensorAlg q)
    (hAB : ∀ (u : FreeMonoid (Fin q)),
      (FreeMonoid.toList u).length ≤ M →
      A ((FreeMonoid.map (Fin.castAdd q)) u) = B u)
    (w : FreeMonoid (Fin q)) (hwM : (FreeMonoid.toList w).length ≤ M) :
    (A * segExp ((hoffLeadLag Z).incr ⟨2 * k + 1, by omega⟩) M)
        ((FreeMonoid.map (Fin.castAdd q)) w) =
      (B * segExp (Z.incr ⟨k, by omega⟩) M) w := by
  classical
  rw [coeff_mul_split, coeff_mul_split]
  simp only [FreeMonoid.toList_map, List.length_map]
  apply Finset.sum_congr rfl
  intro s hs
  have hsle : s ≤ (FreeMonoid.toList w).length := by
    simpa only [Finset.mem_range, Nat.lt_succ_iff] using hs
  rw [← List.map_take, ← List.map_drop, FreeMonoid.ofList_map,
    FreeMonoid.ofList_map]
  rw [hAB _ (by simp only [FreeMonoid.toList_ofList, List.length_take]; omega)]
  rw [hoff_odd_lag_segExp Z M k hk _]
  simp only [FreeMonoid.toList_ofList, List.length_drop]
  omega

/-- Lag marginal: all-lag words of the Hoff partial product see only `Z`'s prefix. -/
theorem hoff_partialProd_lagWord (Z : DiscretePath q (N + 1)) (M : ℕ) :
    ∀ (k : ℕ), k ≤ N → ∀ (w : FreeMonoid (Fin q)), (FreeMonoid.toList w).length ≤ M →
    (hoffLeadLag Z).partialProd (2 * k) M ((FreeMonoid.map (Fin.castAdd q)) w)
      = Z.partialProd k M w := by
  classical
  intro k
  induction k with
  | zero =>
      intro hk w hw
      have hmap_one :
          (FreeMonoid.map (Fin.castAdd q)) w = 1 ↔ w = 1 := by
        constructor
        · intro h
          apply FreeMonoid.toList.injective
          simpa [FreeMonoid.toList_map] using congrArg FreeMonoid.toList h
        · rintro rfl
          simp
      simp only [DiscretePath.partialProd, mul_zero, List.take_zero, List.map_nil, List.prod_nil,
        MonoidAlgebra.one_def, Finsupp.single_apply]
      change
        (if 1 = (FreeMonoid.map (Fin.castAdd q)) w then (1 : ℝ) else 0) =
          if 1 = w then 1 else 0
      have hmap_one' :
          1 = (FreeMonoid.map (Fin.castAdd q)) w ↔ 1 = w := by
        simpa [eq_comm] using hmap_one
      simp only [hmap_one']
  | succ k ih =>
      intro hk w hw
      have hkN : k < N := by omega
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      rw [pnl_partialProd_succ (hoffLeadLag Z) M (by omega)]
      rw [pnl_partialProd_succ (hoffLeadLag Z) M (by omega)]
      rw [pnl_partialProd_succ Z M (by omega)]
      apply hoff_mul_odd_lag Z M k hkN
      intro u hu
      rw [hoff_mul_even_lag Z M k hkN _ u hu]
      exact ih (by omega) u hu
      exact hw

private theorem hoff_mul_odd_shift (Z : DiscretePath q (N + 1)) (M k : ℕ)
    (hk : k < N) (A : TensorAlg (q + q)) (w : FreeMonoid (Fin q)) (a : Fin q)
    (hwM : (FreeMonoid.toList w).length + 1 ≤ M) :
    (A * segExp ((hoffLeadLag Z).incr ⟨2 * k + 1, by omega⟩) M)
        (shiftWord q a w) =
      A (shiftWord q a w) := by
  classical
  rw [coeff_mul_split]
  rw [shiftWord_length]
  let n := (FreeMonoid.toList w).length
  have hlast : n + 1 ∈ Finset.range (n + 1 + 1) := by simp
  rw [Finset.sum_eq_single (n + 1)]
  · have htake :
        (FreeMonoid.toList (shiftWord q a w)).take (n + 1) =
          FreeMonoid.toList (shiftWord q a w) := by
        simp [shiftWord_length, n]
    have hdrop :
        (FreeMonoid.toList (shiftWord q a w)).drop (n + 1) = [] := by
        simp [shiftWord_length, n]
    rw [htake, hdrop]
    simp only [FreeMonoid.ofList_toList, FreeMonoid.ofList_nil]
    rw [segExp_coeff_one]
    simp
  · intro s hs hslast
    have hsle : s ≤ n := by
      have hslt := Finset.mem_range.mp hs
      omega
    have hdrop :
        (FreeMonoid.toList (shiftWord q a w)).drop s =
          ((FreeMonoid.toList w).drop s).map (Fin.castAdd q) ++
            [Fin.natAdd q a] := by
      rw [shiftWord_toList, List.drop_append_of_le_length]
      · rw [List.map_drop]
      · simpa [n] using hsle
    have hz :
        segExp ((hoffLeadLag Z).incr ⟨2 * k + 1, by omega⟩) M
            (FreeMonoid.ofList ((FreeMonoid.toList (shiftWord q a w)).drop s)) = 0 := by
      exact segExp_coeff_zero_letter
          ((hoffLeadLag Z).incr ⟨2 * k + 1, by omega⟩) M
          (FreeMonoid.ofList ((FreeMonoid.toList (shiftWord q a w)).drop s))
          (by
            simp only [FreeMonoid.toList_ofList, List.length_drop]
            rw [shiftWord_length]
            exact (Nat.sub_le _ _).trans hwM)
          (Fin.natAdd q a)
          (by simp [hdrop])
          (hoffLeadLag_incr_odd_lead Z k hk a)
    rw [hz, mul_zero]
  · exact fun h => (h hlast).elim

private theorem hoff_mul_even_shift (Z : DiscretePath q (N + 1)) (M k : ℕ)
    (hk : k < N) (A : TensorAlg (q + q)) (w : FreeMonoid (Fin q)) (a : Fin q)
    (hwM : (FreeMonoid.toList w).length + 1 ≤ M) :
    (A * segExp ((hoffLeadLag Z).incr ⟨2 * k, by omega⟩) M)
        (shiftWord q a w) =
      A (shiftWord q a w) +
        A ((FreeMonoid.map (Fin.castAdd q)) w) * Z.incr ⟨k + 1, by omega⟩ a := by
  classical
  rw [coeff_mul_split]
  rw [shiftWord_length]
  let n := (FreeMonoid.toList w).length
  let F : ℕ → ℝ := fun s =>
    A (FreeMonoid.ofList ((FreeMonoid.toList (shiftWord q a w)).take s)) *
      segExp ((hoffLeadLag Z).incr ⟨2 * k, by omega⟩) M
        (FreeMonoid.ofList ((FreeMonoid.toList (shiftWord q a w)).drop s))
  have hsum :
      (∑ s ∈ Finset.range (n + 1 + 1), F s) =
        A ((FreeMonoid.map (Fin.castAdd q)) w) * Z.incr ⟨k + 1, by omega⟩ a +
          A (shiftWord q a w) := by
    calc
      (∑ s ∈ Finset.range (n + 1 + 1), F s) =
          ∑ s ∈ Finset.range (n + 1 + 1),
            ((if s = n then
              A ((FreeMonoid.map (Fin.castAdd q)) w) * Z.incr ⟨k + 1, by omega⟩ a
            else 0) + (if s = n + 1 then A (shiftWord q a w) else 0)) := by
              apply Finset.sum_congr rfl
              intro s hs
              by_cases hsn : s = n
              · subst s
                rw [if_pos rfl, if_neg (by omega : n ≠ n + 1), add_zero]
                simp only [F]
                have htake :
                    (FreeMonoid.toList (shiftWord q a w)).take n =
                      (FreeMonoid.toList w).map (Fin.castAdd q) := by
                  simp [shiftWord_toList, n]
                have hdrop :
                    (FreeMonoid.toList (shiftWord q a w)).drop n =
                      [Fin.natAdd q a] := by
                  simp [shiftWord_toList, n]
                rw [htake, hdrop]
                simp only [FreeMonoid.ofList_map, FreeMonoid.ofList_toList,
                  FreeMonoid.ofList_singleton]
                rw [segExp_coeff_single
                    ((hoffLeadLag Z).incr ⟨2 * k, by omega⟩) M (by omega)
                    (Fin.natAdd q a)]
                rw [hoffLeadLag_incr_even_lead Z k hk a]
              · rw [if_neg hsn]
                by_cases hslast : s = n + 1
                · subst s
                  rw [if_pos rfl, zero_add]
                  simp only [F]
                  have htake :
                      (FreeMonoid.toList (shiftWord q a w)).take (n + 1) =
                        FreeMonoid.toList (shiftWord q a w) := by
                    simp [shiftWord_length, n]
                  have hdrop :
                      (FreeMonoid.toList (shiftWord q a w)).drop (n + 1) = [] := by
                    simp [shiftWord_length, n]
                  rw [htake, hdrop]
                  simp only [FreeMonoid.ofList_toList, FreeMonoid.ofList_nil]
                  rw [segExp_coeff_one]
                  simp
                · rw [if_neg hslast, add_zero]
                  have hslt : s < n := by
                    have hsrange := Finset.mem_range.mp hs
                    omega
                  have hdrop :
                      (FreeMonoid.toList (shiftWord q a w)).drop s =
                        ((FreeMonoid.toList w).drop s).map (Fin.castAdd q) ++
                          [Fin.natAdd q a] := by
                    rw [shiftWord_toList, List.drop_append_of_le_length]
                    · rw [List.map_drop]
                    · simp
                      omega
                  have htail : (FreeMonoid.toList w).drop s ≠ [] := by
                    intro h
                    have hlen := congrArg List.length h
                    simp only [List.length_drop, List.length_nil] at hlen
                    omega
                  rcases htail' : (FreeMonoid.toList w).drop s with _ | ⟨i, L⟩
                  · exact (htail htail').elim
                  · have hz :
                        segExp ((hoffLeadLag Z).incr ⟨2 * k, by omega⟩) M
                            (FreeMonoid.ofList
                              ((FreeMonoid.toList (shiftWord q a w)).drop s)) = 0 := by
                      exact segExp_coeff_zero_letter
                          ((hoffLeadLag Z).incr ⟨2 * k, by omega⟩) M
                          (FreeMonoid.ofList
                            ((FreeMonoid.toList (shiftWord q a w)).drop s))
                          (by
                            simp only [FreeMonoid.toList_ofList, List.length_drop]
                            rw [shiftWord_length]
                            exact (Nat.sub_le _ _).trans hwM)
                          (Fin.castAdd q i)
                          (by simp [hdrop, htail'])
                          (hoffLeadLag_incr_even_lag Z k hk i)
                    simp only [F]
                    rw [hz, mul_zero]
      _ = A ((FreeMonoid.map (Fin.castAdd q)) w) * Z.incr ⟨k + 1, by omega⟩ a +
          A (shiftWord q a w) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
            simp
  rw [hsum]
  ring

private def pnlDelayedIndex (N j : ℕ) : Fin (N + 1) :=
  if h : j < N then ⟨j + 1, by omega⟩ else 0

@[simp] private theorem pnlDelayedIndex_of_lt {j N : ℕ} (h : j < N) :
    pnlDelayedIndex N j = ⟨j + 1, by omega⟩ := by
  simp [pnlDelayedIndex, h]

theorem hoff_partialProd_shiftWord (Z : DiscretePath q (N + 1)) (M : ℕ) :
    ∀ (k : ℕ), k ≤ N → ∀ (w : FreeMonoid (Fin q)) (a : Fin q),
      (FreeMonoid.toList w).length + 1 ≤ M →
    (hoffLeadLag Z).partialProd (2 * k) M (shiftWord q a w)
      = ∑ j ∈ Finset.range k,
          Z.partialProd j M w * Z.incr (pnlDelayedIndex N j) a := by
  classical
  intro k
  induction k with
  | zero =>
      intro hk w a hw
      simp only [mul_zero, DiscretePath.partialProd, List.take_zero, List.map_nil,
        List.prod_nil, Finset.range_zero, Finset.sum_empty]
      rw [MonoidAlgebra.one_def, Finsupp.single_apply]
      have hne : shiftWord q a w ≠ 1 := by
        intro h
        have hlen := congrArg (fun u => (FreeMonoid.toList u).length) h
        simp [shiftWord_length] at hlen
      simp [hne, ne_comm]
  | succ k ih =>
      intro hk w a hw
      have hkN : k < N := by omega
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
      rw [pnl_partialProd_succ (hoffLeadLag Z) M (by omega)]
      rw [pnl_partialProd_succ (hoffLeadLag Z) M (by omega)]
      rw [hoff_mul_odd_shift Z M k hkN _ w a hw]
      rw [hoff_mul_even_shift Z M k hkN _ w a hw]
      rw [ih (by omega) w a hw]
      rw [hoff_partialProd_lagWord Z M k (by omega) w (by omega)]
      rw [Finset.sum_range_succ]
      simp [pnlDelayedIndex, hkN]

/-- **Discrete Thm 2.11, core identity (paper's (B.1))**: the coefficient of `w·f(a)` on the
Hoff signature IS the delayed (discrete-Itô) sum of the prefix-signature strategy. -/
theorem hoff_sigFull_shiftWord (Z : DiscretePath q (N + 1)) (w : FreeMonoid (Fin q))
    (a : Fin q) :
    sigFull (hoffLeadLag Z) (shiftWord q a w)
      = ∑ k : Fin N, sigFull (Z.take k (by omega)) w * Z.incr k.succ a := by
  classical
  let M := (FreeMonoid.toList w).length + 1
  have hmain := hoff_partialProd_shiftWord Z M N le_rfl w a (by simp [M])
  rw [pnl_partialProd_all] at hmain
  have hcoeff :
      sigFull (hoffLeadLag Z) (shiftWord q a w) =
        ∑ j ∈ Finset.range N,
          Z.partialProd j M w * Z.incr (pnlDelayedIndex N j) a := by
    simpa [sigFull, FreeMonoid.length, shiftWord_length, M] using hmain
  rw [hcoeff]
  refine Finset.sum_bij
    (fun j hj => (⟨j, Finset.mem_range.mp hj⟩ : Fin N)) ?_ ?_ ?_ ?_
  · intro j hj
    simp
  · intro j hj j' hj' heq
    exact Fin.ext_iff.mp heq
  · intro k hk
    exact ⟨k, by simp, by ext; rfl⟩
  · intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    rw [← DiscretePath.sigFull_take Z j (by omega) M w (by simp [M])]
    congr 2
    apply Fin.ext
    simp [pnlDelayedIndex, hjN]

theorem pairL_shiftOp (a : Fin q) (l : SigDual q) (X : FreeMonoid (Fin (q + q)) → ℝ) :
    pairL (shiftOp a l) X = pairL l (fun w => X (shiftWord q a w)) := by
  exact pairL_mapDomain _ l X

/-- Discrete Thm 2.11, single-asset pairL form. -/
theorem pairL_shiftOp_hoffSig (Z : DiscretePath q (N + 1)) (a : Fin q) (l : SigDual q) :
    pairL (shiftOp a l) (sigFull (hoffLeadLag Z))
      = ∑ k : Fin N, sigStrategy l Z k * Z.incr k.succ a := by
  classical
  rw [pairL_shiftOp]
  simp only [pairL, sigStrategy, Finsupp.sum]
  calc
    (∑ w ∈ l.support, l w * sigFull (hoffLeadLag Z) (shiftWord q a w)) =
        ∑ w ∈ l.support,
          l w * (∑ k : Fin N, sigFull (Z.take k (by omega)) w * Z.incr k.succ a) := by
            apply Finset.sum_congr rfl
            intro w hw
            rw [hoff_sigFull_shiftWord]
    _ = ∑ w ∈ l.support, ∑ k : Fin N,
          (l w * sigFull (Z.take k (by omega)) w) * Z.incr k.succ a := by
            apply Finset.sum_congr rfl
            intro w hw
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            ring
    _ = ∑ k : Fin N, ∑ w ∈ l.support,
          (l w * sigFull (Z.take k (by omega)) w) * Z.incr k.succ a := by
            rw [Finset.sum_comm]
    _ = ∑ k : Fin N,
          (∑ w ∈ l.support, l w * sigFull (Z.take k (by omega)) w) *
            Z.incr k.succ a := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.sum_mul]

/-- **Discrete Thm 2.11 (= App B.1), full PnL form**: the delayed-sum PnL of a signature
trading strategy equals the sum of shifted linear functionals on the Hoff lead-lag signature.
The mesh→0 layer (first ≈ of paper's (2.2)) is the Thm 2.10 stochastic citation boundary
([FHL16] Thm 5.1, no Lean axiom); see `PHASE_D.md` §4 in the thesis docs repo (repo root,
one level above this Lean project). -/
theorem sigPnL_eq_hoffSig (l : Fin d → SigDual q) (A : Fin d → Fin q)
    (Z : DiscretePath q (N + 1)) :
    sigPnL l A Z
      = ∑ m : Fin d, pairL (shiftOp (A m) (l m)) (sigFull (hoffLeadLag Z)) := by
  simp [sigPnL, pairL_shiftOp_hoffSig]

/-- Thm 2.11 in Def 2.6 market-factor packaging (`Ẑ = (t, X, f)`, assets at `assetCoord`). -/
theorem sigPnL_marketFactor (τ : Fin (N + 1 + 1) → ℝ)
    (X : DiscretePath d (N + 1)) (F : DiscretePath e (N + 1))
    (l : Fin d → SigDual (d + e + 1)) :
    sigPnL l (assetCoord e) (marketFactorAt τ X F)
      = ∑ m : Fin d,
          pairL (shiftOp (assetCoord e m) (l m))
            (sigFull (hoffLeadLag (marketFactorAt τ X F))) :=
  sigPnL_eq_hoffSig l (assetCoord e) (marketFactorAt τ X F)

example :
    let Z : DiscretePath 1 (2 + 1) := ⟨fun k _ => ![0, 1, 3, 6] k⟩
    sigFull (hoffLeadLag Z) (shiftWord 1 0 (FreeMonoid.of 0)) = 3
      ∧ sigFull (hoffLeadLag Z) (shiftWord 1 0 1) = 5 := by
  dsimp
  constructor
  · rw [hoff_sigFull_shiftWord]
    simp only [Fin.sum_univ_succ, Finset.univ_unique]
    simp_rw [sig_baseCase_full]
    norm_num [DiscretePath.take, DiscretePath.incr, Fin.succ, Fin.castSucc,
      Fin.castAdd, Fin.castLE]
  · rw [hoff_sigFull_shiftWord]
    simp only [Fin.sum_univ_succ, Finset.univ_unique]
    simp_rw [sig_unital_full]
    norm_num [DiscretePath.incr, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]

end LeanCode
