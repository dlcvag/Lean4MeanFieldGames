# Fidelity comparison: Stationary-Gaussian-Quadratic-MFG-Iff

Auditor: codex. Date: 2026-11-29.

## Source premises recorded before opening Lean or challenge

Local GPV, §2.3, (2.8), printed p.16, fixes integer d≥1, real beta, and the whole-space equations -Delta u+|Du|²/2+beta|x|²=log m+Hbar and -Delta m-div(m Du)=0. It chooses u=alpha|x|² and m=mu exp(-u). The scalar equation is 2alpha²+alpha+beta=0. For every beta<0 there is a positive root alpha; mu is then fixed by probability normalization and Hbar by the HJB equation. No free diffusion or logarithmic-coupling coefficient appears. The displayed integral over R must be read as R^d in the stated dimension. The source constructs a solution, not an explicit iff/parameter-uniqueness theorem.

The citation locators above were collected from note metadata/fidelity lines only; the substantive note and Lean comparison follows after this source-first record. No substantive text or reasoning from another comparison was consulted. A later filename-selection command checked author/date prefixes of review files and printed note contents only; it did not display other comparison arguments.

## Binder and hypothesis table

Each row classifies a binder or hypothesis; the explanation includes its nested quantifiers. Fields of project bundles are expanded below. `ruled` classifications use the concrete-setting generalization policy in plan.md section 14 and the independent proof sketch in this comparison; they do not claim a new owner decision.

| Binder or hypothesis | Classification | Reason / quantification |
|---|---|---|
| d : ℕ | standing | Euclidean dimension. |
| hd : 0 < d | source | Source explicitly takes d≥1; iff requires infinite whole-space volume. |
| ν : ℝ | ruled | plan.md section 14: Positive diffusion replacing the source value 1. |
| σ : ℝ | ruled | plan.md section 14: Positive logarithmic coefficient replacing the source value 1. |
| β : ℝ | source | Quadratic potential coefficient. |
| hν : 0 < ν | ruled | plan.md section 14: Positive diffusion; denominators nonzero. |
| hσ : 0 < σ | ruled | plan.md section 14: Positive coupling coefficient in the explicitly stated generalization. |
| α (existential branch) | ruled | plan.md section 14: Explicit formula in existence; freely chosen candidate in the iff branch. |
| μ (existential branch) | ruled | plan.md section 14: Explicit formula in existence; freely chosen candidate in the iff branch. |
| Hbar (existential branch) | ruled | plan.md section 14: Explicit formula in existence; freely chosen candidate in the iff branch. |
| α (universal uniqueness branch) | ruled | plan.md section 14: Every real candidate satisfying the following conditions. |
| μ (universal uniqueness branch) | ruled | plan.md section 14: Every real candidate satisfying the following conditions. |
| Hbar (universal uniqueness branch) | ruled | plan.md section 14: Every real candidate satisfying the following conditions. |
| u (let, existential branch) | ruled | plan.md section 14: Fixed quadratic/Gibbs ansatz; not an independent arbitrary function. |
| u (let, universal uniqueness branch) | ruled | plan.md section 14: Fixed quadratic/Gibbs ansatz; not an independent arbitrary function. |
| m (let, existential branch) | ruled | plan.md section 14: Fixed quadratic/Gibbs ansatz; not an independent arbitrary function. |
| m (let, universal uniqueness branch) | ruled | plan.md section 14: Fixed quadratic/Gibbs ansatz; not an independent arbitrary function. |
| candidate positivity (existential branch) | source | For every x, m(x)>0. |
| candidate positivity (universal uniqueness branch) | source | For every x, m(x)>0. |
| candidate Integrable m (existential branch) | source | Ordinary finite mass in the source, made explicit to exclude totalized integrals. |
| candidate Integrable m (universal uniqueness branch) | source | Ordinary finite mass in the source, made explicit to exclude totalized integrals. |
| candidate mass (existential branch) | source | Integral over R^d equals one. |
| candidate mass (universal uniqueness branch) | source | Integral over R^d equals one. |
| candidate HJB (existential branch) | ruled | plan.md section 14: For every Euclidean x, the equation with parameters ν,σ. |
| candidate HJB (universal uniqueness branch) | ruled | plan.md section 14: For every Euclidean x, the equation with parameters ν,σ. |
| x in each pointwise conclusion / candidate equation | standing | Every point of R^d, not just a.e. |

## Source → note → Lean → challenge

The note accurately describes the ansatz and the source's ν=σ=1 specialization, and explicitly discloses the two coefficient generalizations. The actual production and challenge theorem signatures are identical after whitespace normalization. All constants, powers, signs, normalization and pointwise quantifiers agree with the Statement. No project structure or bundle occurs in their definition closure: Euclidean space, gradient, fderiv, trace, exp, sqrt, log and real power are Mathlib operations. The stronger iff/uniqueness conclusion is explicitly identified as a sharpening of the construction, not a claim that GPV prints that theorem verbatim.

## Independent proof sketch for the section 14 generalization

Let D=σ²-8ν²β. For β<0, ν>0 and σ>0, D>σ² and the displayed positive root α=(-σ+√D)/(4ν) satisfies 2α²+(σ/ν)α+β=0. Set a=α/ν>0. The Gaussian integral is (π/a)^(d/2); hence μ=(a/π)^(d/2)>0 normalizes m. Direct differentiation gives Du=2αx and Δu=2αd. Also log m=log μ-a∥x∥². Matching the constant and quadratic coefficients gives Hbar=-2νdα-σ log μ and precisely the stated quadratic equation. Finally ν Dm+m Du=0; taking divergence gives the full stationary FP equation with the stated minus signs.

Conversely, positive m forces μ=m(0)>0. If α≤0 then m≥μ everywhere; since d≥1 the ambient Lebesgue volume is infinite, contradicting integrability. Thus α>0, the Gaussian integral fixes μ, HJB at 0 fixes Hbar, and HJB at any unit coordinate vector fixes the quadratic coefficient. That equation forces β<0 and selects the unique positive root. The omitted FP hypothesis in the iff theorem loses nothing: it is identically satisfied by every such Gibbs ansatz.

## Dependencies, endpoints, nonvacuity and junk values

The witnesses depend only on d,ν,σ,β, and are explicitly specified. There is no hidden solution-dependent constant or arbitrary choice. The value is normalized as u(0)=0 by the ansatz; uniqueness is within this ansatz, not a false assertion excluding additive shifts of an arbitrary value function. The admissible example d=ν=σ=1, β=-3 gives α=1, μ=π^(-1/2), Hbar=-2+(log π)/2.

All differentiated functions are smooth polynomials/exponentials, so fderiv and trace never exploit a nondifferentiability fallback. Integrability is both asserted in existence and required in the iff candidates. Positivity protects log, the real-power base and sqrt; ν>0 protects division. Real power uses the real exponent (d:ℝ)/2, not natural-number division. For β≥0 there are no admissible candidates, which is the intended nonexistence conclusion, not a hidden inconsistent hypothesis.

At d=0 existence still works, as the note expressly acknowledges; its stated reason for retaining d≥1 is exact agreement with the source setting and the companion classification. The iff would fail at d=0: m=1, u=0, Hbar=0 works for every β. This is a disclosed dimension convention, not an unnoticed loss of an Lp exponent endpoint. σ=0 or ν=0 is outside the declared coefficient generalization; the note does not purport to classify those models.

The rendered source p.16 really prints normalization over R in dimension d≥1. Reading it as R^d is required by the surrounding equation and is explicitly disclosed. No GPV misprint registry file currently exists; this is an outstanding recordkeeping item, recorded here without editing another file as requested. It does not make the disclosed mathematical reading ambiguous.


## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`: 989 notes, 0 problems. No warning named this statement; in particular no argument-free Prop warning was printed for it. The global notice about 388 upstream declarations lacking notes is not a warning that this theorem assumes any of those declarations as an unproved proposition. The relevant project definitions were also inspected directly. No build, audit/approval recording, or Git write was performed. The conclusion here concerns fidelity, not a fresh kernel replay. No expected seeded-test verdicts were read.

The compact-support/restricted-measure trap, L-infinity duality trap, weak compactness in L1, and infinite-dimensional vector-target trap do not occur: the statements use concrete finite-dimensional real spaces, finite sums, classical derivatives, and/or cell integrals. Where applicable, the separate integrability and derivative checks above address the totalization traps.

Verdict: PASS — The explicitly disclosed coefficient generalization, ansatz and normalization agree with Lean and challenge; the independent calculation validates the stronger conclusions.
