# Fidelity audit: Power-Stepsize-Conditions

## Premises and quantifiers

All nine requested notes have empty sources lists and the project-lemma tag. No printed theorem is attributed to this result; plan.md section 7 permits an independent proof sketch. 

For every real kappa>1 and real q with 1-1/kappa<q<=1, let lambda(n)=(n+1)^(-q) for every natural n. The positive lambda series diverges and the series of lambda(n)^(kappa/(kappa-1)) converges. The index starts at zero, so the shift avoids a singular first term. No printed source is claimed.

Audit order disclosure: the initial note read also displayed its generated Lean signature. These premises were written before opening the implementation or challenge, but not before seeing that embedded signature. No other auditor comparison was read.

## Binder and hypothesis inventory

For these source-free auxiliary statements, `ruled` identifies the project-lemma rule, not an invented printed source. Nested quantifiers are included.

| Binder or hypothesis | Classification |
|---|---|
| κ : ℝ | ruled (plan.md section 7, project lemmas) |
| q : ℝ | ruled (plan.md section 7, project lemmas) |
| hκ : 1 < κ | ruled (plan.md section 7, project lemmas) |
| hq : 1 - 1/κ < q | ruled (plan.md section 7, project lemmas) |
| hq1 : q ≤ 1 | ruled (plan.md section 7, project lemmas) |
| n : ℕ in each series, starting at zero | standing |

## Comparison and independent check

The note's two conclusions and exact endpoint inequalities match lean/AnalysisBase/FunctionalAnalysis/QuasiFejer.lean:127 and Challenges/AnalysisBase/FunctionalAnalysis/QuasiFejer.lean:35. This project lemma is not attributed to a printed source. No bundle or project-defined predicate is present.

Independent proof: κ>1 implies κ-1>0, κ>0, and 1-1/κ=(κ-1)/κ>0. Thus 0<q≤1. The positive p-series sum (n+1)^(-q) diverges, including the harmonic endpoint q=1. Positive bases permit multiplication of exponents, so the second summand equals (n+1)^(-q*κ/(κ-1)). The strict lower bound on q says q*κ/(κ-1)>1, and the second p-series converges. This also proves necessity of the strict lower endpoint for that conclusion: equality gives a harmonic series. No constants or existential witnesses are returned; both assertions concern exactly κ and q supplied by the caller.

All denominators are positive and every power base n+1 is positive. The shift removes the n=0 real-power fallback. Nonsummability means divergence to positive infinity here because terms are positive; there is no signed-series ambiguity. The hypotheses are satisfiable, for example κ=2,q=1 gives a harmonic series and its square. The result is a concrete admissible step-size construction, not a claim of algorithm convergence or of convergence of every choice of weights. No derivative, integral, representative choice, compact support, vector-target or duality trap is relevant. The failure of the companion notes' wording does not propagate to this theorem, whose statement is independent.

## Mechanical checks

The current export was confirmed before running the read-only `mfg.py coherence` check. No statement-specific warning was emitted. No nullary project Prop warning was emitted for this statement. The run also reported unrelated book mismatches, a stale ledger, and a global upstream-note coverage count; these do not establish or refute this theorem. No build, audit recording, or record repair was performed. Implementation and challenge signatures were compared as text.

Verdict: PASS
