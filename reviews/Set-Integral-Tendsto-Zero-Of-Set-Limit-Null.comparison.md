# Fidelity comparison: Set-Integral-Tendsto-Zero-Of-Set-Limit-Null

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before implementation inspection

Source checked under `literature/books/foundations/`: Friedman1982.pdf, p.53 (PDF 30), Corollary 2.8.5.

On the underlying measure space, for each integrable real f and sequence of measurable sets E_n with set-theoretic limit E and μ(E)=0, the integrals over E_n tend to zero. Set limit means liminf=limsup=E. Neither finite total measure nor convergence of μ(E_n) to zero is required.

Verdict: PASS

## Binder and hypothesis classification

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe levels on the carrier types | typing | Universe polymorphism adds no mathematical hypothesis. |
| α : Type* | standing | Underlying measure-space carrier. |
| [MeasurableSpace α] | standing | Source σ-algebra. |
| μ : Measure α | standing | Arbitrary source measure. |
| F : Type* | ruled | plan.md section 14 permits Banach-valued measure theory; proof below. |
| [NormedAddCommGroup F] | ruled | plan.md section 14; norm estimates in the proof below. |
| [NormedSpace ℝ F] | ruled | plan.md section 14; real Bochner integral in the proof below. |
| [CompleteSpace F] | ruled | plan.md section 14; Banach target guarantees the genuine Bochner integral. |
| f : α → F | ruled | plan.md section 14; source scalar f generalized by the domination argument below. |
| hf : Integrable f μ | source | Explicit source data or assumption. |
| E : ℕ → Set α | source | Explicit source data or assumption. |
| hE : ∀ n, MeasurableSet (E n) | source | Explicit source data or assumption. |
| n : ℕ in hE and the integral sequence | source | Explicit source data or assumption. |
| s : Set α | source | Explicit source data or assumption. |
| hliminf : liminf E atTop = s | source | Explicit source data or assumption. |
| hlimsup : limsup E atTop = s | source | Explicit source data or assumption. |
| hs : μ s=0 | source | Explicit source data or assumption. |

## Comparison and adversarial checks

Source → note: the set limit is retained as BOTH liminf and limsup equalities. Only the real Banach-valued extension differs, disclosed in Fidelity and permitted by §14 for measure theory, including applications to ℝᵈ-valued data. No finite-measure or monotonicity restriction was added.

Own proof of the generalization: outside null s, membership in E_n is eventually false, so 1_{E_n}f→0 almost everywhere. These functions are strongly measurable a.e. and bounded in norm by the integrable ||f||. Bochner dominated convergence yields their integrals tending to zero in F. Equivalently the finite measure dν=||f||dμ has ν(E_n)→ν(s)=0 and ||∫_{E_n}f||≤ν(E_n). The argument uses completeness of F and exactly the integrability premise given, not weak compactness of an L¹-bounded sequence.

Note → Lean: implementation line 441 and challenge line 68 agree, with norm-topology convergence `nhds 0`, not weak convergence. Every restricted integral is genuine because hf implies integrability on every measurable E_n. s is measurable as a countable set limsup, so lack of a separate MeasurableSet s binder is not a hole. Filters on Set α encode ordinary membership liminf/limsup, not measure convergence.

Example: on ℝ take f(x)=exp(−|x|)v for a fixed nonzero v and E_n=(n,∞). The hypotheses hold, integrals vanish, although μ(E_n)=∞. Thus the theorem is not silently using finite ambient measure. Empty sets and f=0 are also valid, not signs of vacuity. No constants or selected witnesses appear in the conclusion. No project bundle, representative choice, derivative default, or L∞ duality claim appears. The full stated set-limit conclusion is retained.

## Mechanical check and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It printed no statement-specific warning for this item, including no zero-argument Prop warning. The command exited 1 because the built book edition is out of date. Its five task-status warnings concerned FGU/GPSM notes, not this statement; its aggregate upstream-note notice was 388 declarations. This is not a clean global coherence result. No build or kernel replay was performed for this fidelity audit, and no compiled-proof status is claimed here. No other auditor’s comparison or seeded-test fixture was read.

