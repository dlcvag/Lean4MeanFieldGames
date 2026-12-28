# Fidelity comparison: Density-Power-Iterated-Holder-Interpolation

Auditor: codex. Date: 2026-11-24.

## Source reconstruction (premises first)

Source premises recorded before opening the note statement, Lean, or challenge. Source: literature/books/GomesPimentelVoskanyan2016.pdf, printed p. 44, Lemma 4.18 and equations (4.21), (4.27), (4.28). Fix an integer dimension d>2 and the normalized unit torus. Choose beta_0>1 and theta>1; for every natural n put beta_n=theta^n beta_0. For every smooth nonnegative real function m on the torus (and, in the displayed time-dependent notation, every fixed time tau), the integral of m^(theta beta_n) is bounded by (integral m^beta_n)^(theta kappa) times (integral m^(2* theta beta_n/2))^(2(1-kappa)/2*). Here 2*=2d/(d-2), kappa=2/(d(theta-1)+2). No mass-one assumption is printed in Lemma 4.18; it is added in Proposition 4.19 for the Sobolev estimate. No existential constant occurs in the Holder inequality. The exponent identity 1/(theta beta_n)=kappa/beta_n+2(1-kappa)/(2* theta beta_n) determines the weights. Smoothness on the compact torus supplies finiteness of all relevant integrals.

## Binder and hypothesis classification

All implicit and explicit theorem binders are universal. The two `let` expressions in the conclusion are fixed abbreviations, not existential witnesses. No project-defined structure occurs in the signature.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe `u_1` | typing | Universe bookkeeping. |
| `α : Type u_1` | ruled | plan.md section 14: general measure spaces for Lp estimates; the proof below uses no geometry. |
| `[MeasurableSpace α]` | typing | Sigma algebra for the measure and integrals. |
| `μ : Measure α` | ruled | plan.md section 14: includes the torus, restricted Lebesgue measures, and cylinders. |
| `d : ℝ` | ruled | plan.md section 14: algebraic exponent parameter; positivity proof below works for real d. |
| `θ : ℝ` | source | Iteration multiplier (4.21). |
| `β : ℝ` | ruled | plan.md section 14: any positive exponent replaces a particular beta_n; proof below. |
| `hd : 2 < d` | source | Lemma 4.18's dimension restriction. |
| `hθ : 1 < θ` | source | Standing choice in (4.21), used by Lemma 4.18. |
| `hβ : 0 < β` | ruled | plan.md section 14: weakens beta_n>1, without affecting Holder. |
| `m : α → ℝ` | ruled | plan.md section 14: real measurable-density power estimate on a measure space. |
| `hm_nonneg : 0 ≤ᵐ[μ] m` | ruled | plan.md section 14: the source's pointwise nonnegativity may be weakened a.e. because all claims concern integrals. |
| `hm_β : Integrable (m^β) μ` | ruled | plan.md section 14: explicit finite lower moment replaces compact smoothness. |
| `hm_sob : Integrable (m^(s θ β/2)) μ` | ruled | plan.md section 14: explicit finite upper moment replaces compact smoothness. |
| `s := 2d/(d-2)` | standing | Critical exponent convention, fixed by d. |
| `κ := 2/(d(θ-1)+2)` | source | Equation (4.27), fixed by d and θ. |

## Source against note; note against Lean

The displayed inequality is precisely Lemma 4.18 after replacing beta_n by beta and beta_(n+1) by theta beta. The note expressly describes its arbitrary-measure and real-dimension generalization. No mass-one or PDE premise has been lost: Lemma 4.18 does not require either. Its stronger smoothness/compactness premises are replaced with the two moments that Holder actually uses. The note, `lean/AnalysisBase/Lp/RegularityInequalities.lean:623`, and `Challenges/AnalysisBase/Lp/RegularityInequalities.lean:86` have identical powers, weights, and integrability conclusion. The challenge imports Mathlib only. This is the actual interpolation lemma, not the later derivative/Sobolev estimate of Proposition 4.19.

## Independent proof of the generalization

Put A=theta kappa and B=2(1-kappa)/s. Direct algebra gives A+B=1 and A beta+B(s theta beta/2)=theta beta. Since d>2 and theta>1, 0<A<1 and 0<B<1. On the full-measure set where m>=0, write m^(theta beta)=(m^beta)^A (m^(s theta beta/2))^B. Holder with conjugates 1/A and 1/B proves both integrability and the asserted bound. Integrability of m^beta with beta>0 also supplies a measurable representative of m by the inverse positive-power map; a separate measurable-m hypothesis is unnecessary. This proof has no use of dimension being integral, a finite measure, smoothness, or normalization, and establishes the section 14 generalization independently.

## Vacuity, definitions, endpoints, and witnesses

On any probability space m=1 satisfies the hypotheses and gives equality; on any measure space m=0 is a second witness. All integrals on the right are finite by hypothesis and the left is proved integrable. All power bases are nonnegative a.e.; changes on the exceptional null set have no effect. Denominators d-2, s, and d(theta-1)+2 are positive, and all moment powers here are positive, so neither division-by-zero nor 0^0 is exploited. There are no derivatives, arbitrary representatives, or choices.

There is no existential C: the constant is exactly 1, independent of m, μ, and α. The parameters s and kappa depend only on the displayed d and theta, as in the source. The result is the q=1 endpoint needed for iteration; the separate Lq note covers 1<q<d/(d-2). The restrictions d>2 and theta>1 explicitly retain the source's iteration regime; d=2 requires a different critical exponent, and theta=1 would be an identity rather than an iteration step. The known compact-support, L-infinity-dual, vector-completeness, and L1 weak-compactness traps do not enter this scalar Holder argument.

Verdict: PASS

The source inequality, note, production signature, and independent challenge agree; the stated generalization is valid under plan.md section 14, with meaningful integrals and correctly fixed constants.

## Mechanical warnings and verification scope

`python3 tools/mfg.py coherence` completed on 2026-11-24 with no warning for this note or its declarations. It returned two global problems: the built book edition and built status edition are out of date. Its three open-task warnings concern GPSM15/GPSM16 parameter results, and it reports 388 upstream declarations without notes. No nullary `Prop` warning was printed for this statement. These are cached-export checks, not a new compilation or kernel replay. The actual source signatures were inspected; no audit/approval record was created.
