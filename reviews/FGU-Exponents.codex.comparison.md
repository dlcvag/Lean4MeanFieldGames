# Fidelity comparison: FGU-Exponents

Auditor: codex. Date: 2026-11-30.

## Source premises reconstructed before reading the note body or Lean

FGU-monotone_revised.tex, eq:gamma (488–493), with standing growth assumptions α>1, β>0: β̄=β+1, γ̄=α(β+1)/β and β̄′=(β+1)/β are real exponents, all finite and >1. α and β are constants from the Hamiltonian growth assumptions; no x,p,m dependence. Conjugacy requires β≠0. Arithmetic formulas can be totalized outside this range only with that distinction explicit.

Front matter was read to locate the cited sources; the note body, Lean and challenge were not opened until this reconstruction had been written. Other auditors’ comparisons and seeded-test fixtures were not consulted.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Justification |
|---|---|---|
| β : ℝ in betaBar | source | Growth exponent; its intended source range is β>0. |
| α : ℝ in gammaBar | source | Growth exponent; its intended source range is α>1. |
| β : ℝ in gammaBar | source | Same scalar growth parameter. |
| β : ℝ in betaBar' | source | Conjugate-exponent parameter. |
| α>1 (prose domain) | standing | Supplied by the paper’s growth assumptions, not a Lean argument of these definitions. |
| β>0 (prose domain) | standing | Supplied by the paper’s growth assumptions; prevents zero denominator. |

## Comparison and checks

Source → note: `eq:gamma` and its immediately following conjugate-exponent convention give all three formulas. Note → Lean: `Spec/Definitions.lean:98–104` uses β+1, α*(β+1)/β, and (β+1)/β, with real division and no integer truncation. The definitions take no Hamiltonian bundle and no hidden assumption fields.

- Body: PASS, arithmetic formulas match exactly.
- Carrier/type: PASS, real outputs are the source exponents; later coercion to ENNReal is harmless on the stated positive range.
- Representatives: PASS, scalar parameters, no quotient representatives.
- Characterization: PASS on the domain explicitly printed in the Statement. β̄−1=β>0, β̄′=1+1/β>1, γ̄=αβ̄′>1, and 1/β̄+1/β̄′=1. Thus the third formula really is the conjugate exponent.
- Arbitrary choice/junk: PASS as a disclosed total extension: at β=0 both quotients return 0, which the Statement explicitly says are not exponents. No unconditional conjugacy assertion is made for those inputs.

For α=2,β=1 the outputs are 2,4,2. The distinction between an arithmetic total function and its mathematical use is visible in the Statement, not only the Fidelity section. `SolutionRegularity` is itself parameterized by arbitrary reals, so the note's phrase “every statement” should be read as the main theorem uses, not literally every definition accepting these parameters. No source theorem is replaced by these definitions.

Verdict: PASS

## Mechanical and scope checks

`python3 tools/mfg.py coherence` printed no warning for this statement, including no argument-free `Prop` warning. It exited 1 because the two generated book editions are stale; its other warnings concern unrelated tasks. No build or audit-record command was run. No assertion of new kernel checking is made. The compact-support/density, L∞ duality, target-space and L¹ weak-compactness traps do not introduce a hidden premise here; any relevant special case is discussed above.
