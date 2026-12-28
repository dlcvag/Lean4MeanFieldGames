# Fidelity comparison: Lasry-Lions-Monotone-Condition

Auditor: codex (OpenAI), 2026-11-28.

## Source premises recorded before Lean inspection

Sources: literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex, Assumption onH.monotone eq.hmon and regularity hypothesis a:regularityH; literature/papers/GomesUcer2026/main.tex, Assumption onH.monotone eq.hmon. FGU quantifies almost every spatial x and every p1,p2 in R^d and m1,m2>0. GU quantifies almost every (t,x) and every p1,p2 and m1,m2>=0. In both, (-H1+H2)(m1-m2)+(m1*DpH1-m2*DpH2)·(p1-p2)>=0, where DpH is the actual momentum gradient. FGU includes measurability and continuity of H,DpH in its standing setting. A pointwise algebraic predicate may isolate the displayed inequality, but that isolation and the positive-density restriction must be explicit.

These premises were written before opening the Lean or challenge. Front matter was read first to locate the sources. The full note/code comparison follows. No other comparison or audit fixture was read.

## Binder and hypothesis table

Rows for common parameters cover every occurrence in the listed declarations and nested predicates.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d | standing | Finite spatial dimension. |
| H | source | Hamiltonian. |
| DpH as an independent unconstrained field | excess | The sources use the actual gradient; neither this predicate nor a bundled field enforces that relation. |
| x | excess | Every Euclidean point, whereas the source quantifies almost every torus point; no recorded ruling for this strengthening was found. |
| p₁ | source | First arbitrary momentum. |
| p₂ | source | Second arbitrary momentum. |
| m₁ | source | First density. |
| m₂ | source | Second density. |
| 0 < m₁ | source | FGU positive-density domain; GU uses nonnegative densities. |
| 0 < m₂ | source | Same source domain. |
| i : Fin d | typing | Coordinate sum for Euclidean inner product. |

## Comparison and verdict

Verdict: FAIL

The algebra at `lean/MFG/Spec/Uniqueness/Basic.lean:35` agrees exactly with the note, but the resulting predicate is not equivalent to the cited Hamiltonian condition. The note discloses the independent field, yet still describes this as unifying convexity in momentum with monotonicity in density. This need not hold for an unrelated field. No ruling in `docs/SPEC_CHANGES.md` authorizes changing that mathematical relation; the matching entry only relocates the definition.

Counterexample to characterization: in dimension one take H(x,p,m)=0 and DpH(x,p,m)=p/m for m>0 (arbitrary value at nonpositive m). Then m*DpH=p, so the formal expression is (p1-p2)²>=0 for every positive m1,m2. The predicate accepts this pair, but DpH is not the derivative of H, which is identically zero. Thus it does not characterize the source's pairs (H,D_p H). Conversely, even with the actual derivative, the every-x condition is stronger than the source's a.e. condition: set H(x,p,m)=-m for x≠0 and H(0,p,m)=m, with DpH=0. It is measurable, independent of p and continuous in (p,m), and satisfies the source inequality for almost every x on the torus. At x=0,m1=2,m2=1, the formal expression is -1. This is a direct source-versus-formal counterexample, independent of the derivative issue.

Definition checks: **body PASS as an algebraic pair predicate**; **carrier/type FAIL as the source's condition** (unconstrained gradient, pointwise Euclidean rather than a.e. torus); **representatives FAIL as an a.e. Hamiltonian property** (the single-point change above changes the predicate); **characterization FAIL**; **arbitrary choice PASS syntactically**, but the separately supplied field is additional free data, not a canonical gradient. The note correctly discloses FGU's positive-density range and GU's larger range. A separate pointwise predicate is useful for classical uniqueness, but it must be presented as such a project restriction with an accurate Fidelity comparison, not as an equivalent transcription of Assumption 2.1.

No fderiv fallback, integral or division occurs in the definition itself. Nonvacuity is explicit: H=|p|²/2-m with the actual gradient p gives (m1+m2)|p1-p2|²/2+(m1-m2)². All terms are real and readable. The defect is semantic, not a false arithmetic inequality or a claimed uniqueness theorem.

## Mechanical check

`python3 tools/mfg.py coherence` reported no statement-specific warning and no argument-free Prop warning for this closure. It exited 1 because the generated book and status editions are stale, and printed five unrelated paper task-status warnings. No build or recording command was run. No other comparison or audit fixture was read.
