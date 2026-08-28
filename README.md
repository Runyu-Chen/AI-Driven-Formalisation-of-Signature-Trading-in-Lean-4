# AI-Driven Formalisation of Signature Trading in Lean 4

[![Lean Action CI](https://github.com/Runyu-Chen/AI-Driven-Formalisation-of-Signature-Trading-in-Lean-4/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/Runyu-Chen/AI-Driven-Formalisation-of-Signature-Trading-in-Lean-4/actions/workflows/lean_action_ci.yml)

Companion repository for the MSc thesis **“AI-Driven Formalisation of Signature
Trading in Lean 4”** (Runyu Chen). It contains a machine-checked Lean 4 /
Mathlib formalisation of the core results of

> R. Futter, B. Horvath, M. Wiese, *Signature Trading: A Path-Dependent
> Extension of the Mean-Variance Framework with Exogenous Signals*,
> arXiv:2308.15135.

**Verification status: 0 `sorry`; exactly 3 explicit axioms** (listed below,
each a citation boundary to a named theorem in the literature). The main
finance chain — expected PnL (Thm 2.11), PnL variance (Lem 2.12), and the
mean-variance optimum (Thm 3.1) — **depends on none of the 3 axioms**:
`#print axioms` reports standard Lean/Mathlib axioms only
(`propext`, `Classical.choice`, `Quot.sound`).

## Reproducing the check

Requires [elan](https://github.com/leanprover/elan) (the Lean toolchain
manager). The toolchain (`lean-toolchain`: v4.31.0-rc2) and the Mathlib
commit (`lakefile.toml`, pinned rev) are fixed, so the build is reproducible.

```bash
lake exe cache get   # once: fetch prebuilt Mathlib binaries
lake build           # checks every file; a silent exit means all proofs pass
```

To audit the axiom footprint of any headline theorem, e.g.:

```lean
#print axioms LeanCode.optimal_sig_strategy
#print axioms LeanCode.expected_sigPnL
#print axioms LeanCode.variance_sigPnL
```

## Paper ↔ Lean correspondence

Design choice (stated up front): the spine of the formalisation is
**discrete** — paths are finite sequences of points (`DiscretePath d N`), the
signature is the exact product of segment tensor-exponentials, and the
headline finance theorems are proved for this discrete model. A separate
continuous layer (bounded-variation paths, Stieltjes iterated integrals,
p-variation) is welded to the discrete spine where the paper's Appendix A
lives, with the three genuinely analytic inputs isolated as axioms. The
thesis discusses this architecture and its faithfulness in detail.

### Main results (Sections 2–3 of the paper)

| Paper | Lean declaration | File | Status |
|:--|:--|:--|:---:|
| Def 2.2 (time augmentation) | `timeAug` | LeadLag.lean | ✅ |
| Def 2.6–2.7 (lead-lag, sig strategy, PnL) | `hoffLeadLag`, `sigPnL` | LeadLag.lean, PnL.lean | ✅ |
| Thm 2.11 (expected PnL) | `expected_sigPnL` | PnLMoments.lean | ✅ |
| Lem 2.12 (PnL variance) | `variance_sigPnL` | PnLMoments.lean | ✅ |
| Σ^sig PSD | `sigCov_posSemidef` | SigMoments.lean | ✅ |
| Thm 3.1 (mean-variance optimum) | `optimal_sig_strategy` | Thm31.lean | ✅ |
| Thm 3.1, market-factor form | `optimal_sig_strategy_marketFactor` | Thm31.lean | ✅ |
| Classical Markowitz (N = 0 case) | `markowitz_unique_maximizer` | Markowitz2.lean | ✅ |

✅ = fully proved in Lean, standard axioms only.

### Appendix A of the paper

| Paper | Lean declaration | File | Status |
|:--|:--|:--|:---:|
| Def A.1–A.3 (words, tensor algebra, shuffle) | `TensorAlg`, shuffle product | WordTensor.lean, Shuffle.lean | ✅ |
| Chen's identity (truncated) | `⋆[N]` | TruncChen.lean | ✅ |
| Lem A.8 (signature is a shuffle character) | `sig_isSigChar` | CharProof.lean | ✅ |
| Def A.4–A.5 (p-variation) | `RoughPath.lean` definitions | RoughPath.lean | ✅ |
| Def A.6 (iterated-integral signature, BV) | Stieltjes signature | BVSignature.lean | ✅ |
| Thm A.7 (Lyons extension, one step) | `lyons_extension` | A7.lean | 🅰 |
| Shuffle identity on geometric rough paths | `geomRoughPath_shuffle` | SigBridge.lean | 🅰 |
| Cor A.9.1 (signature determines the path) | `timeAug_sig_determines_translate` | A91.lean | ✅ discrete |
| Def A.10–A.11 (expected signature) | `expectedHoffSig` | ExpectedSig.lean | ✅ |
| Lem A.12 (factorial bound) | discrete mirror | CharProof.lean | ✅ |
| Thm A.13 (universal approximation) | `discrete_universalApprox` | A13.lean | ✅ discrete |
| Thm A.13 (continuous form, [LLN13]) | `sig_universalApprox` | Signature.lean | 🅰 |

✅ discrete = proved outright for the discrete path model (the continuous
statement is not represented as a Lean object); 🅰 = explicit axiom, see below.

## The three axioms

Iron rule of the project: **an axiom is admitted only if it is literally true
as quantified**, and each must be a citation boundary to a specific published
theorem — never a convenience.

1. **`sig_universalApprox`** (Signature.lean) — universal approximation of
   continuous path functionals by linear functionals of the signature, on
   compact sets. Citation boundary: Levin–Lyons–Ni [LLN13]. A discrete
   Stone–Weierstrass version (`discrete_universalApprox`, A13.lean) is proved
   outright, so the axiom is used only where genuinely continuous families are
   quantified over.
2. **`geomRoughPath_shuffle`** (SigBridge.lean) — the shuffle identity for
   signatures of geometric rough paths. Proved in Lean on the generator set
   (piecewise-smooth paths, via `sig_isSigChar` and the analytic weld
   `sigInt_eq_sigFull`); the axiom extends it through the p-variation closure.
3. **`lyons_extension`** (A7.lean) — one step of Lyons' extension theorem
   (Thm A.7 in the paper) with explicit factorial constants.

Everything else — including the entire Section 2–3 finance chain — carries
no custom axioms.

## File layout

| Layer | Files |
|:--|:--|
| Algebra & discrete signature | WordTensor, Shuffle, TruncChen, Signature, CharAlgebra, CharProof, A91, A13 |
| Continuous (BV / rough path) | RoughPath, BVPath, BVSignature, BVBridge, SigBridge, A7, BVPnL |
| Finance (Sections 2–3) | LeadLag, ExpectedSig, PnL, PnLMoments, SigMoments, Thm31, Markowitz2 |

## Provenance

This formalisation was produced by an AI-orchestrated workflow — proof
sketching, Lean code generation, and independent cross-model review by
multiple frontier models, with human supervision and final verification at
every stage. The workflow, the adversarial-review records, and the numerical
sanity checks behind each statement are documented in the thesis itself.

## License

Copyright 2026 Runyu Chen. Released under the [Apache License 2.0](LICENSE),
the same license as [Mathlib](https://github.com/leanprover-community/mathlib4).
