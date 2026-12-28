# Fidelity comparison: Brezis-Lieb

Auditor: codex (OpenAI). Date: 2026-11-27.

## Source premises recorded before opening the note body, Lean, or challenge

Brezis2011 Exercise 4.17(2), p. 123: 1<p<∞, a sequence of real functions bounded in Lᵖ(Ω), converging a.e. to f; conclude f∈Lᵖ and ∫(|f_n|ᵖ−|f_n−f|ᵖ)→∫|f|ᵖ. The bound is a single finite constant independent of n. The p=1 version follows by dominated convergence on the absolute-value defect, bounded by |f|; p=∞ has no analogous power integral formula. The conclusion includes integrability of the limit, rather than assuming it silently. All rates depend on the sequence; no uniform rate is supplied.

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
| hbdd : ∃ C : ℝ, ∀ n, eLpNorm (f n) ≤ ofReal C | source | One finite uniform bound for the whole sequence. |
| C : ℝ inside hbdd | source | Bound depends on the sequence and p, never on n. |
| n inside hbdd | source | Every natural index. |
| MemLp f₀ in the conclusion | source | Limit integrability is proved rather than assumed. |
| x in all three power integrals | source | Dummy variable integrated against μ. |
| n in the defect sequence | source | Original full sequence, with no subsequence choice. |

## Source and exact signature comparison

Brezis Exercise 4.17(2), p. 123, assumes boundedness in Lp and a.e. convergence and concludes both f₀∈Lp and the power-defect integral limit. The note and Lean include both conclusions. In particular f₀ is not assumed integrable in the premises, and the integral assertion is not the only conclusion with a junk-integral loophole. The bound is `∃ C : ℝ, ∀ n, ... ≤ ENNReal.ofReal C`; its right-hand side is always finite, even if C<0 (in that case it is zero and forces a.e.-zero inputs). It cannot be satisfied trivially by choosing C=∞.

The exponent p is real and hp gives p>1, exactly the range of the cited exercise. The output is an integral of the **signed** defect, not of its absolute value or a sum in the wrong order. The general measure is a declared section 14 generalization, justified below. All values are scalar real, as in Brezis's chapter convention; no vector-target geometric assumption is being silently dropped.

## Independent proof and generalization

Fatou applied to |f_n|ᵖ and the finite uniform bound gives ∫|f₀|ᵖ<∞; the a.e. limit is a.e. measurable. Put a_n=f_n−f₀. For every ε>0, the scalar power inequality gives

| |a+b|ᵖ−|a|ᵖ−|b|ᵖ | ≤ ε|a|ᵖ+C_(p,ε)|b|ᵖ.

Apply this with a=a_n, b=f₀. The positive part of the absolute defect minus ε|a_n|ᵖ is dominated by C_(p,ε)|f₀|ᵖ and tends to zero a.e., hence has integral tending to zero by dominated convergence. The Lp bound controls ∫|a_n|ᵖ uniformly, so limsup of the absolute defect integral is bounded by ε times a fixed finite constant. Let ε decrease to zero. This yields the asserted signed-integral limit. Fatou and dominated convergence here need no σ-finiteness. Equivalently the countable family of finite-measure positive level sets of measurable representatives supports the whole sequence and its limit a.e., reducing to the source σ-finite setting.

The inequality constant depends only on p and ε; the sequence bound can depend on the sequence and μ. Neither is an existential output of the target, and no uniform convergence rate is claimed.

## Endpoints and precise limits of the claim

The note expressly excludes 0<p≤1 from this theorem and explains the different p=1 argument. For p=1, Fatou gives integrability of f₀ and the signed defect |f_n|−|f_n−f₀| is bounded in absolute value by |f₀| and converges to |f₀| a.e.; dominated convergence proves that endpoint. The cited `scheffe_lemma_eLpNorm` exists, but is the related norm-convergence endpoint, **not literally a separately stated Brezis–Lieb defect theorem**. The note calls it the related Scheffé form; this distinction must be preserved in coverage reporting. The separate-proof rationale supplies the endpoint reason required by plan.md section 14; this audit certifies the stated p>1 theorem only.

There is no p=∞ power-integral specialization: ∞ is not a real exponent. Nor is the norm-defect analogue true: with f₀=1_[0,1/2] and f_n=f₀+1_(1/2,1/2+1/(n+2)] on [0,1], all three infinity norms are 1, so the proposed defect limit would give 0=1. This matches the note's counterexample. Substituting ENNReal infinity's toReal value 0 is not permitted by the actual signature.

## Definitions, integrability, non-vacuity, and traps

Definition-body verdict: PASS for MemLp and eLpNorm as used; carrier verdict PASS for scalar real functions and a finite positive exponent; representative-independence verdict PASS, a.e. changes preserve each integral and the convergence condition; characterization verdict PASS, MemLp supplies precisely measurability and finite p-integrability; arbitrary-choice verdict PASS, no chosen representative or fallback appears in the conclusion.

Once MemLp f₀ is proved, MemLp closure under subtraction makes every |f_n−f₀|ᵖ integrable; |f_n|ᵖ and |f₀|ᵖ are integrable as well. Therefore every displayed Bochner integral is genuine. Real powers act on nonnegative absolute values and have p>1. No derivative or zero-denominator issue occurs. Take a constant sequence equal to any Lp function as a witness (zero works even for an arbitrary μ). No weak L¹ compactness, L∞ duality, or compact-support identification is used. The target is the actual Brezis–Lieb defect and limit membership, not a weak surrogate.

## Mechanical check and verification scope

`python3 tools/mfg.py coherence` printed no warning for this note or target and no nullary-Prop warning. It exited 1 for stale generated book and ledger data, and its three task warnings concern GPSM15/GPSM16. I did not rewrite these files. The production signature is identical to the independent challenge after whitespace normalization. This is a fidelity audit, not a claim of a fresh build or kernel replay. No other panel comparison or seeded fixture was read, and no audit command or git write was run.

Verdict: PASS
The full defect identity and limit membership agree with the cited exercise, the uniform bound is genuinely finite, all integrals are integrable, and the declared general-measure setting is justified.
