# Fidelity comparison: AE-Norm-Convergence-Strong

Auditor: codex (OpenAI). Date: 2026-11-27.

## Source premises recorded before opening the note body, Lean, or challenge

Brezis2011 Exercise 4.17(3), p. 123: 1<p<∞, real functions f_n,f∈Lᵖ(Ω), f_n→f almost everywhere, and ||f_n||p→||f||p imply ||f_n−f||p→0. Exercise 4.13(3), p. 121, gives the p=1 case. Chapter 4 uses measure spaces, with σ-finiteness in its standing setting; the convergence argument itself is measure-local and does not require it. At p=∞ the assertion fails on (0,1): f=1, f_n=1−1_(0,1/n), equal supremum norms and a.e. convergence but difference norm 1.

The cited local editions were checked against bibliography/mfgv10_nn.bib. No other panel comparison or seeded fixture was read.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| α : Type* | typing | Arbitrary measure-space carrier. |
| [MeasurableSpace α] | standing | Source σ-algebra. |
| μ : Measure α | ruled | General measure allowed by plan.md section 14; independent proof below removes source σ-finiteness. |
| p : ℝ | source | Finite real exponent, not an ENNReal infinity converted to zero. |
| hp : 1 < p | source | Exact exponent range of Brezis Exercise 4.17. |
| f : ℕ → α → ℝ | source | Sequence of real measurable representatives, indexed by every natural number. |
| f₀ : α → ℝ | source | Pointwise a.e. limit representative. |
| hf : ∀ n, MemLp (f n) (ofReal p) μ | source | Every sequence element belongs to Lp; includes a.e. strong measurability and finite norm. |
| n in hf | source | Every index, not merely an eventual subsequence. |
| hae : ∀ᵐ x, f n x → f₀ x | source | Pointwise convergence outside one null set for the whole sequence. |
| x in hae | source | Almost every point of the original measure space. |
| hf₀ : MemLp f₀ (ofReal p) μ | source | The target function belongs to Lp, as in the source norm-convergence statement. |
| hnorm : eLpNorm (f n) → eLpNorm f₀ | source | Convergence of finite norms. |
| n in norm and difference sequences | source | The original complete sequence tends to the indicated limit. |

## Source and exact statement comparison

Brezis Exercise 4.17(3), printed p. 123, is exactly a.e. convergence plus convergence of norms implies strong Lp convergence, for real-valued functions and 1<p<∞. Chapter 4 assumes σ-finiteness (p. 89); Lean omits it under plan.md section 14. The note explicitly declares that generalization. The proof below justifies it and serves the project's restricted-measure/cylinder uses.

Lean uses real p and `ENNReal.ofReal p`, so the upper endpoint is automatically finite and the lower inequality gives strictly positive exponent. The `MemLp` assumptions ensure every eLpNorm appearing is finite. Convergence in ENNReal at a finite value is equivalent to the ordinary real norm convergence, and convergence of the difference norm to zero is exactly convergence in the Lp space. Pointwise subtraction of representatives and a.e. convergence respect the quotient classes. The note does not claim arbitrary Banach-valued uniform convexity; the theorem is scalar real, following the source convention.

## Independent general-measure proof

Convergence of the finite norms makes their sequence bounded. Fatou gives limit integrability (also supplied explicitly here). The Brezis–Lieb defect identity yields ∫|f_n|ᵖ−∫|f_n−f₀|ᵖ→∫|f₀|ᵖ, while norm convergence gives ∫|f_n|ᵖ→∫|f₀|ᵖ. Subtracting gives ∫|f_n−f₀|ᵖ→0; taking the positive p-th root gives the conclusion. The defect proof uses only Fatou and dominated convergence for integrable functions, valid for arbitrary measures. Alternatively, take measurable representatives: the countable union of level sets {|f_n|>1/k} and {|f₀|>1/k} is σ-finite by the Lp bounds, and outside it all functions vanish a.e. Restricting to that set reduces to the source setting. This explicitly verifies the section 14 generalization.

## Endpoint check

The p=1 conclusion holds and is separately present as `AnalysisBase.Lp.scheffe_lemma_eLpNorm` in `lean/AnalysisBase/Lp/Scheffe.lean:131`; I checked its actual signature. It assumes integrability, a.e. convergence, and convergence of integrals of norms, precisely the L¹ endpoint after the standard norm identification. Thus the note meets the separate-endpoint provision of plan.md section 14. The note says this proof uses dominated convergence on the signed defect; that is a valid proof, although the current implementation instead uses Fatou. This is a proof-description discrepancy, not an unproved endpoint.

At p=∞, on [0,1], take f₀=1_[0,1/2] and f_n=f₀+1_(1/2,1/2+1/(n+2)]. Then f_n→f₀ everywhere, both norms are 1, and the difference norm is 1. The note's counterexample is correct and explains exclusion of infinity. No claim that a bounded L¹ sequence has a weakly convergent subsequence is used.

## Definitions, vacuity, dependencies, and strength

Definition-body verdict: PASS for MemLp and eLpNorm's use here; carrier verdict PASS for real functions on a general measure space; representative-independence verdict PASS, all norms and conclusions are a.e.-invariant; characterization verdict PASS, norm-difference convergence to zero is strong Lp convergence; arbitrary-choice verdict PASS, no measurable representative selection changes the a.e. assertion. Integrability prevents any default-zero Bochner integral in the independent proof, and no fderiv or division by zero occurs. Finite positive p prevents `ofReal` or reciprocal-exponent junk.

The constant sequence f_n=f₀=0 works for every μ. A fixed nonzero integrable function gives nontrivial examples. There are no output witnesses, constants or uniform rates: the assertion is convergence for each supplied sequence. The full strong-convergence conclusion is proved, not just weak convergence or identification of limits. The support and L∞-duality traps do not arise.

## Mechanical check and verification scope

`python3 tools/mfg.py coherence` printed no warning for this note or target and no nullary-Prop warning. It exited 1 for stale generated book and ledger data, and its three task warnings concern GPSM15/GPSM16. I did not rewrite these files. The production signature is identical to the independent challenge after whitespace normalization. This is a fidelity audit, not a claim of a fresh build or kernel replay. No other panel comparison or seeded fixture was read, and no audit command or git write was run.

Verdict: PASS
The arbitrary-measure generalization is justified, finite norms exclude junk values, the p=1 endpoint is actually available separately, and the full scalar strong-convergence statement matches the source and Lean.
