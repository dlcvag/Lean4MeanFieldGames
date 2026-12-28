# Fidelity comparison: Hilbert-Schmidt-Integral-Operator

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before Lean inspection

Sources: literature/books/foundations/Friedman1982.pdf, PDF leaf 73 (printed p.138), Problem 4.4.9, and leaf 122 (printed p.237), eq.(6.9.1). Problem 4.4.9 takes measure spaces (X,mu),(Y,nu), 1<p<infinity and conjugate exponent r, with K in L^p(X×Y), and defines Af(x)=integral K(x,y)f(y)dnu from L^r(Y) to L^p(X); boundedness is requested. At p=r=2 this is the L² kernel operator. Section 6.9 specializes the integral formula to L²(Omega) in the spectral discussion. For every square-integrable K and every f in L², Cauchy–Schwarz on sections and Fubini give an almost-everywhere integral and ||Af||₂<=||K||₂||f||₂. Representatives must not change the output L² class. No symmetry or positivity of K is needed for this construction.

These premises were written before opening the Lean or challenge. Front matter was read first to locate the sources. Citation-containing Fidelity lines were also extracted during source location; those excerpts included implementation descriptions. Thus source-before-Lean order was preserved, but the stricter source-before-any-note-prose order was not fully preserved. The full note/code comparison follows. No other comparison or audit fixture was read.

## Binder and hypothesis table

Repeated parameter rows apply to every listed declaration that contains that parameter; body quantifiers and project bundle fields are included separately.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| X : Type* | source | First measure-space carrier. |
| Y : Type* | source | Second measure-space carrier; also the section-lemma carrier. |
| α : Type* in l2_norm_sq_eq_integral_norm_sq and memLp_two_conj | typing | Name of a generic measure-space carrier. |
| 𝕜 : Type* | standing | Real or complex scalar field. |
| [MeasurableSpace X] | source | Sigma-algebra of X. |
| [MeasurableSpace Y] | source | Sigma-algebra of Y. |
| [MeasurableSpace α] | source | Sigma-algebra for one-space helper statements. |
| [RCLike 𝕜] | typing | Uniform implementation of R and C; the source complex integral setting is a use. |
| μ : Measure X (or Measure α) | source | Measure on first or generic space. |
| ν : Measure Y | source | Measure on second space. |
| [SigmaFinite μ] | ruled | plan.md section 14: standard Fubini/Tonelli measure setting, independently justified below. |
| [SigmaFinite ν] | ruled | plan.md section 14: same setting, stated explicitly in the note. |
| K : X × Y → 𝕜 | source | Kernel, with arbitrary representative. |
| hK : MemLp K 2 (μ.prod ν) | source | Square-integrability of kernel (p=2 case). |
| f : Lp 𝕜 2 ν | source | Arbitrary L² input. |
| u : Lp 𝕜 2 μ in l2_norm_sq_eq_integral_norm_sq | source | Arbitrary L² element. |
| g : α → 𝕜 in memLp_two_conj | source | Function whose conjugate is considered. |
| hg : MemLp g 2 μ | source | Square-integrability needed for the conjugation identity. |
| k : Y → 𝕜 in section_integrable_and_inner | source | Single kernel section. |
| hk : MemLp k 2 ν | source | Section is square-integrable. |
| k_conj (let-bound) | typing | L² class of conjugated section, uniquely specified by a.e. equality. |
| hf_out in kernel_output_memLp_and_bound | typing | Any proof of the output MemLp property; no extra assumption is required because the preceding conjunct proves it. |
| x : X in the a.e. output and slice statements | source | Spatial section, outside a null exceptional set. |
| y : Y in the integrals | source | Integration variable. |
| x : α in the one-space helpers | source | Integration/conjugation variable. |

## Comparison and verdict

Verdict: PASS

The eight requested declarations were inspected in `lean/AnalysisBase/Spec/FunctionalAnalysis/HilbertSchmidtKernel.lean:34–202`. `hilbertSchmidtLinearMap` sends f to the L² class of the integral, proves linearity, and `hilbertSchmidtOperator` adds continuity using the bound ||K||₂. The note correctly states equality only μ-a.e., not at every point. The companion statements of integrability and a.e. equality are consistent with this definition. There is no condition that assumes the output is square-integrable instead of proving it: `kernel_output_memLp_and_bound` first proves MemLp, and only quantifies over its proof when forming toLp.

Source comparison: Problem 4.4.9 is already on general measure spaces and covers conjugate exponents, so describing arbitrary measure spaces as a generalization is imprecise; the audited definition is its explicitly named Hilbert-space p=2 specialization. It does not claim to cover every exponent or arbitrary non-sigma-finite product constructions. The spectral integral formula in §6.9 uses one spatial domain, while the present operator properly permits two measure spaces. The source key is proposed rather than canonical; the note honestly leaves its source-key list empty and supplies the exact local source locator. I checked that locator against the scan (printed pp.138 and 237).

Independent proof of the chosen section 14 setting and all six helper claims: for u in L², ||u||₂²=integral |u|². Conjugation preserves norm and a.e. measurability, so preserves L². For k,f in L², Hölder gives integrability of kf and, with Mathlib's convention conjugate-linear in the first slot, integral kf=<conj(k),f>; conjugating k is essential over C. Fubini–Tonelli applied to |K|² on sigma-finite spaces gives L² sections a.e. and an integrable section norm squared. Cauchy–Schwarz gives |Tf(x)|²<=||f||₂² integral |K(x,y)|²dy a.e.; integrating yields MemLp of Tf and ||Tf||₂<=||K||₂||f||₂. Integral linearity holds on those sections, and continuity follows with constant ||K||₂. These prove the general-measure setting directly and justify the internal construction helpers without silently appealing to spectral self-adjointness.

Definition checks: **body PASS**; **carrier/type PASS** (Lp equivalence classes, real or complex scalars); **representatives PASS** (changing f on a ν-null set changes no meaningful section integral; changing K on a product-null set changes sections only for μ-a.e. x by Fubini; toLp then identifies outputs); **characterization PASS** (a.e. formula determines a unique output class for every input, hence a unique operator); **arbitrary choice PASS** (chosen Lp representatives have no effect on the output operator). Integral fallback may occur on the exceptional null set of bad sections, but its value is killed by the output quotient. This is not concealing a failure of integrability on a positive-measure set.

The bound is exactly ||K||₂, independent of f; the section exceptional set can be chosen from K's L² sections, uniformly usable for any L² input. Proof arguments hK and hf_out do not change the value. Zero K gives the zero operator, and K(x,y)=a(x)b(y) with nonzero L² a,b gives a nontrivial rank-one example. No project-specific structure fields hide further hypotheses. This does not claim L-infinity duality, weak compactness of bounded L1 sets, or a vector-valued generalization without target assumptions. The separate claim that the operator is compact/Hilbert–Schmidt is not substituted for the integral definition audited here.

## Mechanical check

`python3 tools/mfg.py coherence` completed with no warning specific to these declarations and no argument-free Prop warning in this closure. Its exit status 1 was caused by two stale generated book editions; five task-status warnings concerned other papers. No compilation or audit-recording command was run, and no other comparison or audit fixture was consulted.
