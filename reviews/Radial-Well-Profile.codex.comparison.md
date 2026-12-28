# Fidelity comparison: Radial-Well-Profile

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter-periodic.tex:1817–1839`.

φ is continuous on [0,∞), φ(0)>0, φ(2)=0, φ(r)→+∞, strictly increasing on [0,1] and [2,∞), and strictly decreasing on [1,2]. Branches φ₁,φ₂,φ₃ are continuous on [0,∞). φ₁ agrees with φ on [2,∞) and is strictly increasing on [0,2]. φ₂ agrees on [1,2], is strictly decreasing on [0,1] and [2,∞), and tends to −∞. φ₃ agrees on [0,1], is strictly increasing on [1,∞) and exceeds φ for every r>1. No behavior at negative radii is specified.

This source reconstruction was written before reading the audited notes, declarations or challenges.

## General-profile source identified by the citation

The initial source reconstruction above is the two-well precursor. The note's precise citation identifies the general profile, `literature/books/Tran2021/chapter-periodic.tex:2044–2065`. Reading that source gives: m is a positive integer (the induction starts at 1); 0=s₀<…<s₂ₘ, with the formal endpoint s₂ₘ₊₁=∞. φ is continuous on nonnegative radii, strictly increasing on each even-to-odd interval and the final ray, strictly decreasing on each odd-to-even interval. The even-indexed values strictly decrease and the odd-indexed values strictly increase; the final value ∞ denotes coercivity. For every i≤m the even branch is continuous, strictly increasing, tends to +∞ and agrees on its even piece, with the last piece a ray. Neighboring even branches decrease as the index grows. For every i<m the odd branch is continuous, strictly decreasing, tends to −∞ and agrees on its odd piece; neighboring odd branches increase with their index. These are the source conditions compared below, rather than the special normalization at radii 1 and 2.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| m : natural number of radial oscillations | source |
| s : sequence of breakpoints | source |
| φ : scalar radial profile | source |
| φs : sequence of scalar branches | source |
| IsRadialWellProfile.one_le : 1 ≤ m | source |
| IsRadialWellProfile.s_zero : s 0 = 0 | source |
| IsRadialWellProfile.s_lt : every i<2m has s i<s(i+1) | source |
| IsRadialWellProfile.continuousOn : continuity on Ici 0 | source |
| IsRadialWellProfile.strictMonoOn : every i<m, increasing on the even piece | source |
| IsRadialWellProfile.strictMonoOn_last : increasing on the final ray | source |
| IsRadialWellProfile.strictAntiOn : every i<m, decreasing on the odd piece | source |
| IsRadialWellProfile.min_lt : every i<m, next even value is smaller | source |
| IsRadialWellProfile.max_lt : every i with i+1<m, next odd value is larger | source |
| IsRadialWellProfile.tendsto_atTop : limit +∞ | source |
| IsRadialWellBranches.continuousOn_even : every i≤m | source |
| IsRadialWellBranches.strictMonoOn_even : every i≤m | source |
| IsRadialWellBranches.eqOn_even : every i<m, agreement on even piece | source |
| IsRadialWellBranches.eqOn_last : agreement on the final ray | source |
| IsRadialWellBranches.tendsto_even : every i≤m, limit +∞ | source |
| IsRadialWellBranches.even_le : every i<m and r≥0, next even branch ≤ current | source |
| IsRadialWellBranches.continuousOn_odd : every i<m | source |
| IsRadialWellBranches.strictAntiOn_odd : every i<m | source |
| IsRadialWellBranches.eqOn_odd : every i<m, agreement on odd piece | source |
| IsRadialWellBranches.tendsto_odd : every i<m, limit −∞ | source |
| IsRadialWellBranches.odd_le : every i with i+1<m and r≥0, current odd branch ≤ next | source |

## Comparison and checks

Structures and constructors are at `lean/PDEBase/Spec/HamiltonJacobi/RadialWells.lean:38` and `:60`. Both `.mk` declarations take exactly their displayed fields, with no additional hidden assumption. Body verdicts: PASS for both structures. The final even interval is a ray, not an interval ending at the unused s(2m+1). `i+1<m` avoids natural-subtraction underflow for the comparisons of odd extrema and odd branches. The bounds i<m and i≤m correctly include each last branch once.

Carrier/type verdicts: PASS. Real functions are a representation of functions on nonnegative radii; natural sequences represent finite breakpoint and branch lists. Representative-independence verdicts: PASS. Negative-radius values, s beyond 2m and branches beyond 2m are never tested. Limit-atTop is unaffected by negative-radius changes. Characterization verdicts: PASS. Continuity extends strict monotonicity on each source open interval to strict monotonicity including endpoints: for distinct endpoints choose interior intermediate points and use continuity for the weak endpoint comparisons and a strict interior comparison. The explicit +∞ limit replaces the source's infinite final endpoint. m≥1 is the convention evidenced by the base case at source line 2116. The branch relation is separate from profile validity; its mathematical use pairs the two predicates, just as the source first fixes a profile then constructs branches. Arbitrary-choice verdicts: PASS. These predicates validate supplied functions and choose nothing.

Concrete simultaneous witness: m=1, s₀=0,s₁=1,s₂=2, φ(r)=1+r on [0,1], 4−2r on [1,2], and r−2 on [2,∞). Set φ₀(r)=1+r, φ₁(r)=4−2r, φ₂(r)=r−2 on r≥0. Every continuity, monotonicity, limit, agreement and ordering clause holds. Constant φ=0 fails. This also checks that (r²−1)², which decreases immediately from zero, is correctly excluded. For faster-growing final tails the first branch need not have a linear extension; the note now correctly acknowledges that. There is no derivative, integral, division or choice fallback. The result is an exact predicate for the source general profile, not a theorem assuming its own decomposition formula.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It printed no statement-specific warning for this note, including no nullary `Prop` warning; it exited 1 because `docs/ledger.csv` is out of date and also reported the project-wide upstream-note backlog. This is not a fresh-export or kernel-build certification. I inspected the relevant definition bodies as text; their predicates have explicit mathematical arguments, not a fixed unproved claim hidden as a premise. No other auditor's comparison was read. The bibliography key `tranHamiltonJacobiEquationsTheory2021` identifies Tran's book; the author's source edition is identified in `paper_registry/Tran2021.toml`. Citations here refer to its local LaTeX files, not an assumed pagination of the AMS printing.

The compact-support, L∞ duality, vector-target completeness and L¹ weak-compactness traps do not occur in this statement. Finite-dimensional Euclidean norms and the indicated real-valued functions are explicit. This is a fidelity audit of the current statement, not a claim that the target has been proved. Only the requested comparison file is changed.

Verdict: PASS

The current mathematical statement agrees with the source reading and handwritten Statement for the reasons above; no excess hypothesis was found.

Validation: `mfg.py audit-form` accepted this comparison with its PASS verdict and binder table.
