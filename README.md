# LeanCode

Lean 4 formalization for the Signature Trading thesis. Plan and progress live in
`../../ROADMAP.md`, `../../APPENDIX_A.md`, `../../PROBLEM_LOG.md`.

- `LeanCode/Words.lean` — Appendix A.2/A.3: words `W(A_d)` and the shuffle product (+ Example A.2, commutativity).
- `LeanCode/TensorAlgebra.lean` — Appendix A.1: tensor algebra model and the truncated dimension formula.
- `LeanCode/Markowitz2.lean` — Markowitz mean-variance optimality (toolchain demo; the paper's N = 0 case).

Build: `lake exe cache get` (once, fetches Mathlib oleans) then `lake build`.
