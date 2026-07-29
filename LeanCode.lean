-- Library root for the `LeanCode` package (Signature Trading formalization).
-- Phase A — Appendix A algebraic layer (words, tensor algebra, shuffle).
import LeanCode.WordTensor
-- U1: shuffle combinatorics for the character proof
import LeanCode.CharAlgebra
-- Phase B — signature & analytic layer.
import LeanCode.Shuffle
import LeanCode.Signature
import LeanCode.ExpectedSig
-- Rough-path layer (Def A.4 etc.), R1–R2
import LeanCode.RoughPath
-- R6 bridge: sigInt = sigFull ammunition
import LeanCode.SigBridge
import LeanCode.TruncChen
import LeanCode.A7
import LeanCode.PnL
import LeanCode.PnLMoments
import LeanCode.SigMoments
import LeanCode.Thm31
-- F10-B1: BV paths, Jordan decomposition, Stieltjes increment measures
import LeanCode.BVPath
import LeanCode.BVSignature
import LeanCode.BVBridge
import LeanCode.BVPnL
-- U1: axiom-free proof of the shuffle-character property
import LeanCode.CharProof
-- Toolchain demo: Markowitz mean-variance optimality (paper's N = 0 case).
import LeanCode.Markowitz2
import LeanCode.LeadLag
import LeanCode.A91
import LeanCode.A13
