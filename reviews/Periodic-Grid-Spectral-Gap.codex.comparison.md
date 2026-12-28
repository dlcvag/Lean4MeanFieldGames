# Fidelity comparison: Periodic-Grid-Spectral-Gap

## Premises recorded before reading the statement or Lean

Only source metadata and source-disclaimer lines were inspected at this stage. The note lists `sources: []` and explicitly disclaims a printed source. Thus there are no cited passages or source standing assumptions to reconstruct from `literature/`. The accessible literature inventory was checked; no invented citation is substituted. Section 7 of `plan.md` permits project lemmas with an independent proof sketch. The following is the auditor's mathematical baseline, not an attribution to an external source.

For lambda_N=4 N² sin²(pi/N), quantify every natural N>=2 in the bounds 16<=lambda_N<=4 pi², and take the limit lambda_N ->4 pi² as N tends to infinity. The lower bound follows from sin t>=2t/pi on [0,pi/2]; the upper bound from sin t<=t. The limit follows from sin t/t ->1. Initial values at N=0 or N=1 cannot affect the limit.

Verdict: PASS — the strict upper bound, inclusive lower bound, and natural-number limit match the note and are correct for the explicitly defined formula.

## Source against note; note against Lean

This is an explicitly source-free project lemma. After the premise-first baseline, the note specifies the stronger strict upper bound, which follows from sin t<t, not merely sin t≤t. The two solution declarations are at `lean/NumericsBase/Schemes/PeriodicGridPoincare.lean:305` and `:326`; the challenge declarations are at `Challenges/NumericsBase/Schemes/PeriodicGridPoincare.lean:75` and `:80`. Each pair has identical type. Existing challenge evidence records both as passed.

`periodicGridGap_bounds` has just N and hN, and concludes a conjunction, 16≤gap N and gap N<4π². `tendsto_periodicGridGap` has no free binder or assumption: it states `Tendsto periodicGridGap atTop (𝓝 (4 * Real.pi ^ 2))`. The domain filter is on ℕ, fixed by the definition's type; the codomain is ℝ with its ordinary neighborhood filter. “Every integer N≥2” in the note is equivalently indexed by naturals. Initial values N=0 and N=1 are allowed in the sequence but cannot affect this limit.

## Binder and hypothesis classification

There is no printed source. Mathematical parameters are classified under the project-lemma/definition ruling in section 7, supported by the checks below. No source premise is invented.

| Binder or hypothesis | Classification |
|---|---|
| `periodicGridGap_bounds`: `N : ℕ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `periodicGridGap_bounds`: `hN : 2 ≤ N` | ruled (plan.md, section 7, Restricted statements and project lemmas) |
| `tendsto_periodicGridGap`: no binders or hypotheses; ℕ → ℝ fixes the filters | typing |
| Definition closure `periodicGridGap`: `N : ℕ` | ruled (plan.md, section 7, Restricted statements and project lemmas) |

## Definition assessment and independent proof sketches

`periodicGridGap` at `lean/NumericsBase/Spec/Schemes/PeriodicGridDifference.lean:46` is precisely 4(N:ℝ)²sin²(π/(N:ℝ)). Its body, natural-domain/real-codomain carrier, representative independence, and lack of arbitrary choices all pass. It is a directly specified real sequence, without project structures or bundles. For N≥2 it also characterizes the actual first positive eigenvalue by cyclic Fourier modes. The separate definition note's unqualified characterization at N=1 is false, but these two theorems require no such characterization at N=1.

For the bounds, put t=π/N. From N≥2, 0<t≤π/2. Concavity gives sin t≥2t/π=2/N, hence gap N≥4N²(2/N)²=16. The lower bound is attained at N=2. Also 0<sin t<t, so squaring and multiplying by 4N²>0 gives gap N<4N²(π/N)²=4π². Both the sign and the strictness have been checked; squaring a possibly negative sine would not justify this step without the range restriction.

For the limit, for all N≥1 one has gap N=4π²(sin(π/N)/(π/N))². Along naturals tending to infinity, π/N approaches zero through positive, nonzero arguments, and sin t/t approaches one. Thus the limit is 4π². One must not substitute the Lean value of sin(0)/0 at zero into that limit. The implementation at lines 327–335 explicitly uses the punctured neighborhood of zero and an eventually-N≥1 identity, which is the correct treatment.

The bounds and limit are fixed numerical constants with no existential witness. N is the only variable in the finite bound, and no threshold depending on an unmentioned grid function occurs. The limit uses the entire natural-number tail, not a selected subsequence.

## Vacuity, junk values, readability, and traps

N=2 witnesses the finite hypotheses and gives 16≤16<4π². At N=1 the formula is zero, so the lower bound would fail; excluding it is necessary and explicitly explained in the note. At N=0 the total real quotient gives the defined value zero; both initial terms are irrelevant to convergence. Every admitted denominator in the finite bound is nonzero. There are no integrals or derivatives in either conclusion and no convergence of functions or weak topology is being smuggled in. This is the full stated pair of bounds and limit, with ordinary readable scalar arithmetic. None of the compact-support, duality, vector-target or weak-L¹-compactness traps applies. Coherence printed no note-specific warning for this note.

## Mechanical evidence and scope

`mfg.py coherence` was run without `--write`. It reported no argument-free `Prop` warning for these statements. It failed because `docs/ledger.csv` is out of date; that is a generated-record discrepancy, not a counterexample to the mathematics, and was left untouched. Its two note-specific task warnings are addressed below where applicable. The global summary also reports 378 upstream declarations without notes; that is documentation coverage, not an extra hypothesis. The inspected statement closure has no project-defined structure, bundled assumptions, or fixed proposition assumed as a theorem. Upstream typeclass instances supply the usual real analysis or finite sums, not an additional mathematical premise.

This is a fidelity review, not a new kernel replay. Existing current export/check records were read, and the solution and challenge signatures were inspected directly. No other auditor's comparison or seeded-test answer was read. Only the seven requested comparisons were written. The final form is checked with `mfg.py audit-form`.
