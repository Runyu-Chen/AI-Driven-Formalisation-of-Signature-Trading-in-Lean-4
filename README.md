# LeanCode

Lean 4 formalization for the Signature Trading thesis (Futter–Horvath–Wiese,
arXiv:2308.15135). Plan and progress live in `../../ROADMAP.md`, `../../THESIS_NOTE.md`,
`../../PROBLEM_LOG.md`.

State (2026-08-07): 0 `sorry`; exactly 3 custom axioms — `sig_universalApprox`
(Signature.lean, citation boundary [LLN13]), `geomRoughPath_shuffle` (SigBridge.lean),
`lyons_extension` (A7.lean). The finance chain (Thm 2.11 / Lemma 2.12 / Thm 3.1) uses
none of them (`#print axioms`: standard axioms only).

## File index (by layer)

Algebra & signature (discrete spine):

- `LeanCode/WordTensor.lean` — words, truncated tensor algebra `TensorAlg`, Mathlib
  faithfulness bridge, shuffle product (Def A.1–A.3).
- `LeanCode/Shuffle.lean` — conditional Lemma A.8: characters turn shuffle into products.
- `LeanCode/TruncChen.lean` — truncated Chen multiplication `⋆[N]`.
- `LeanCode/Signature.lean` — `DiscretePath`, segment exponentials, `sigTrunc`/`sigFull`,
  translation invariance; the `sig_universalApprox` axiom.
- `LeanCode/CharAlgebra.lean`, `LeanCode/CharProof.lean` — the discrete signature is a
  character (unconditional Lemma A.8 via `sig_isSigChar`); factorial bound (Lemma A.12,
  discrete mirror).
- `LeanCode/A91.lean` — Cor A.9.1: the time-augmented signature determines the path.
- `LeanCode/A13.lean` — Thm A.13, discrete version (Stone–Weierstrass).

Continuous faithfulness layer (BV / rough paths):

- `LeanCode/RoughPath.lean` — genuine p-variation (Def A.4/A.5), PL interpolation.
- `LeanCode/BVPath.lean`, `LeanCode/BVSignature.lean`, `LeanCode/BVBridge.lean` — continuous
  BV paths, Stieltjes iterated-integral signature (Def A.6), discrete↔BV bridge.
- `LeanCode/SigBridge.lean` — analytic↔algebraic signature weld (`sigInt_eq_sigFull`),
  `GeomRoughPathOn`, the `geomRoughPath_shuffle` axiom.
- `LeanCode/A7.lean` — controls and the faithful one-step `lyons_extension` axiom.
- `LeanCode/BVPnL.lean` — BV-side PnL material.

Finance layer (Phases C–E, discrete):

- `LeanCode/LeadLag.lean` — time augmentation (Def 2.2), Hoff lead-lag (Def 2.6/2.7).
- `LeanCode/ExpectedSig.lean` — path-space measures, expected signature (Def A.10/A.11).
- `LeanCode/PnL.lean` — signature strategies and PnL (Def 2.6/2.7, shift operator).
- `LeanCode/PnLMoments.lean` — Thm 2.11 (expected PnL) and Lemma 2.12 (variance).
- `LeanCode/SigMoments.lean` — `Σ^sig` matrix on truncated words, PSD.
- `LeanCode/Thm31.lean` — mean-variance optimum (Thm 3.1) + market-factor version.
- `LeanCode/Markowitz2.lean` — classical Markowitz layer (the paper's N = 0 case).

Build: `lake exe cache get` (once, fetches Mathlib oleans) then `lake build`.
