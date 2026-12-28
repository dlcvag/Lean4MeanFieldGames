# Fidelity comparison: Short-time

Auditor: codex. Date: 2026-11-29.

## Premises reconstructed before reading the note statement or Lean

GPV, literature/books/GomesPimentelVoskanyan2016.pdf, §9.2.2, Theorem 9.12 proof, printed pp. 88–89, (9.8)–(9.9): for smooth congestion-system solutions, sufficiently large r gives h(t)=∫m(x,t)^(−r)dx≥0 and h(t)≤C+C∫₀ᵗh(s)^β ds with β>1, C>0. Set H(t)=∫₀ᵗh(s)^β ds, so H(0)=0 and H′≤C(1+H)^β (after changing C). Integrating yields (1+H(t))^(1−β)≥1−(β−1)Ct, for 0≤t≤T below t₁=1/((β−1)C). The theorem's constants depend on the parameters and initial data, not on the individual solution. The printed statement is a PDE estimate; the scalar differential-inequality step is in its proof. Arbitrary nonzero initial H and a separate y′≤Cy^a+C are not separately printed theorems.

Verdict: PASS — All three explicit bounds and their time restrictions are correct scalar generalizations of the cited proof steps.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason / source or ruling |
|---|---|---|
| first: H | ruled | plan.md section 14; justified by the independent proof sketch below; scalar form of GPV (9.8)–(9.9) |
| first: H' | typing | Derivative witness function |
| first: T | ruled | plan.md section 14; justified by the independent proof sketch below; scalar form of GPV (9.8)–(9.9) |
| first: C | ruled | plan.md section 14; justified by the independent proof sketch below; scalar form of GPV (9.8)–(9.9) |
| first: β | ruled | plan.md section 14; justified by the independent proof sketch below; scalar form of GPV (9.8)–(9.9) |
| first: hT : 0≤T | source | Scalar inequality and regularity in GPV proof; smooth source implies these conditions |
| first: hC : 0<C | source | Scalar inequality and regularity in GPV proof; smooth source implies these conditions |
| first: hβ : 1<β | source | Scalar inequality and regularity in GPV proof; smooth source implies these conditions |
| first: H nonnegative on [0,T] | source | Scalar inequality and regularity in GPV proof; smooth source implies these conditions |
| first: H derivative within [0,T] | source | Scalar inequality and regularity in GPV proof; smooth source implies these conditions |
| first: H differential/integral upper bound | source | Scalar inequality and regularity in GPV proof; smooth source implies these conditions |
| first: t₁ (explicit let expression) | source | Initial-value-dependent blow-up time and explicit time range |
| first: t : ℝ | source | Initial-value-dependent blow-up time and explicit time range |
| first: t∈[0,T] | source | Initial-value-dependent blow-up time and explicit time range |
| first: t<t₁ | source | Initial-value-dependent blow-up time and explicit time range |
| second: y | ruled | plan.md section 14; justified by the independent proof sketch below; scalar form of GPV (9.8)–(9.9) |
| second: y' | typing | Derivative witness function |
| second: T | ruled | plan.md section 14; justified by the independent proof sketch below; scalar form of GPV (9.8)–(9.9) |
| second: C | ruled | plan.md section 14; justified by the independent proof sketch below; scalar form of GPV (9.8)–(9.9) |
| second: a | ruled | plan.md section 14; justified by the independent proof sketch below; scalar form of GPV (9.8)–(9.9) |
| second: hT : 0≤T | source | Scalar inequality and regularity in GPV proof; smooth source implies these conditions |
| second: hC : 0<C | source | Scalar inequality and regularity in GPV proof; smooth source implies these conditions |
| second: ha : 1<a | source | Scalar inequality and regularity in GPV proof; smooth source implies these conditions |
| second: y nonnegative on [0,T] | source | Scalar inequality and regularity in GPV proof; smooth source implies these conditions |
| second: y derivative within [0,T] | source | Scalar inequality and regularity in GPV proof; smooth source implies these conditions |
| second: y differential/integral upper bound | source | Scalar inequality and regularity in GPV proof; smooth source implies these conditions |
| second: t₁ (explicit let expression) | source | Initial-value-dependent blow-up time and explicit time range |
| second: t : ℝ | source | Initial-value-dependent blow-up time and explicit time range |
| second: t∈[0,T] | source | Initial-value-dependent blow-up time and explicit time range |
| second: t<t₁ | source | Initial-value-dependent blow-up time and explicit time range |
| third: h | ruled | plan.md section 14; justified by the independent proof sketch below; scalar form of GPV (9.8)–(9.9) |
| third: T | ruled | plan.md section 14; justified by the independent proof sketch below; scalar form of GPV (9.8)–(9.9) |
| third: C | ruled | plan.md section 14; justified by the independent proof sketch below; scalar form of GPV (9.8)–(9.9) |
| third: β | ruled | plan.md section 14; justified by the independent proof sketch below; scalar form of GPV (9.8)–(9.9) |
| third: hT : 0≤T | source | Scalar inequality and regularity in GPV proof; smooth source implies these conditions |
| third: hC : 0<C | source | Scalar inequality and regularity in GPV proof; smooth source implies these conditions |
| third: hβ : 1<β | source | Scalar inequality and regularity in GPV proof; smooth source implies these conditions |
| third: h nonnegative on [0,T] | source | Scalar inequality and regularity in GPV proof; smooth source implies these conditions |
| third: hh_cont : ContinuousOn h [0,T] | source | Scalar inequality and regularity in GPV proof; smooth source implies these conditions |
| third: h differential/integral upper bound | source | Scalar inequality and regularity in GPV proof; smooth source implies these conditions |
| third: t₁ (explicit let expression) | source | Initial-value-dependent blow-up time and explicit time range |
| third: t : ℝ | source | Initial-value-dependent blow-up time and explicit time range |
| third: t∈[0,T] | source | Initial-value-dependent blow-up time and explicit time range |
| third: t<t₁ | source | Initial-value-dependent blow-up time and explicit time range |

## Source → note → Lean

Read the three declarations at `lean/AnalysisBase/TimeSpaces/DifferentialInequalities.lean:420`, :506 and :529 and their challenge counterparts. Their signatures are textually identical after whitespace normalization. The note explicitly identifies the scalar closing steps of GPV, rather than claiming to establish Theorem 9.12's PDE hypotheses or its full inverse-density estimate. Its Fidelity identifies the nonzero-initial-value generalization. The second inequality is the elementary consequence 1+y^a≤(1+y)^a for y≥0,a>1. These are source-proof steps in a reusable real-variable setting under section 14.

Independent proof and constants: put b=β−1>0 and q=1+H. Then (q^(−b))′=−b q^(−b−1)H′≥−bC, hence q(t)^(−b)≥q(0)^(−b)−bCt=bC(t₁−t). Inverting gives the first bound, with coefficient and t₁ exactly as written. Apply this to y using the above power inequality to obtain the second, including its final −1. For the third set Y(t)=C+C∫₀ᵗh^β. Then h≤Y, Y(0)=C and Y′≤CY^β. Consequently Y(t)≤[C^(1−β)−(β−1)Ct]^(−1/(β−1)), with t₁=1/((β−1)C^β). This checks the potentially easy-to-confuse powers of C in both places.

The blow-up times are explicit functions of C, exponent and the initial value (for the third, only C,β); there is no hidden trajectory-dependent existential constant. No PDE-uniform constant is claimed by these scalar lemmas. For T=0 the conclusions concern only 0 and reduce to valid initial bounds; the nonunique within-derivative at the singleton is harmless. The endpoint t=t₁ is deliberately excluded because the bound diverges, not lost accidentally.

Continuity of h makes h^β integrable on each compact time interval; derivatives use `HasDerivWithinAt`, so no totalized derivative is mistaken for a genuine one. Every denominator and power base used in inversion is positive. H=0, y=0, h=0 with C>0 and β,a>1 witness consistent premises. The note gives mathematical, readable hypotheses, no project-defined bundles or disguised conclusion assumptions. No weak-L¹, duality, support, or vector-valued issue arises.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with 989 notes, 0 problems. Its five task-status warnings concern FGU/GPSM notes, not this statement; the aggregate 388 upstream declarations without notes is not a zero-argument-Prop warning. No statement-specific warning was printed. I also inspected the project definitions used here; none assumes a fixed zero-argument proposition. This is a fidelity audit, not a fresh compilation or kernel replay. No audit/approval command was run; no other comparison was read.
