# Fidelity comparison — codex, 2026-11-28

## Premises reconstructed before reading the note statement or Lean

Source: literature/books/foundations/Evans2010.pdf, printed pp. 67–69 (PDF pp. 83–85), §2.4.1. Theorem 1 assumes arbitrary real displacement g in C²(R) and velocity h in C¹(R), defines the d'Alembert solution, and asserts C² regularity through t=0, the wave equation for every x and t>0, and joint interior limits to g(x₀), h(x₀) for every x₀. The reflection construction on printed p.69 instead takes half-line data, g(0)=h(0)=0, extends both oddly, and gives formula (10) for every x,t≥0. Its two branches agree on x=t because g(0)=0. The closing remark requires g″(0)=0 for C² regularity. Read with the preceding theorem, the classical half-line setting is g∈C²([0,∞)), h∈C¹([0,∞)), with those three compatibility conditions. Derivatives at zero are right derivatives. The boundary is x=0, t>0; initial traces are at every x₀>0. Continuous data already suffice for the displacement/boundary traces and compact-interval integrability; first derivatives of g and continuity of h suffice for the velocity trace. All data and evaluation points are universally quantified; the formula fixes the solution, with no existential constants or arbitrary choices.

## Binder inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| h : ℝ → ℝ | source | Velocity appearing in (10). |
| hh : ContinuousOn h (Ici 0) | standing | Continuity implicit in the classical integral formula; sufficient without differentiability. |
| x : ℝ | source | Spatial coordinate of (10). |
| t : ℝ | source | Time coordinate of (10). |
| hx : 0 ≤ x | source | Closed half-line. |
| ht : 0 ≤ t | source | Nonnegative time. |
| t ≤ x (first implication) | source | First branch of (10). |
| x < t (second implication) | source | Second branch after assigning the equality to the first. |

## Source → note → Lean

The note explicitly calls this an integrability certificate for Evans (10), not a separately numbered source theorem or a proof of the PDE. Its actual signature and the target in `Challenges/PDEBase/Hyperbolic/WaveHalfLine.lean` agree. Both conclusions are conditional, so no claim is made about the unused branch. For 0≤t≤x, 0≤x−t≤x+t; for 0≤x<t, 0≤t−x≤x+t. In each case continuous h restricted to this compact interval is Lebesgue integrable. This is the independent proof of the certificate.

`IntervalIntegrable` is the upstream integrability predicate on the unoriented interval, with the correct Lebesgue measure; it is not an equality involving a default integral. There are no project bundles or definitions in the signature. The t=x case belongs to the first branch, the t=0 and x=0 degenerate intervals are legitimate, and the certificate covers every actual branch used by the formula. Both branches have nonempty examples: (x,t)=(2,1) and (1,2), with h=1. No constants or witnesses are returned. The target is readable and explicitly auxiliary; none of the compact-support, duality, vector-valued or weak-subsequence traps applies.

Verdict: PASS — source formula, certificate wording, production signature and challenge agree; no integral-default loophole occurs.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this statement or its definition closure, including no nullary Prop warning. It exited 1 for unrelated missing notes Box-C1-Face-Trace-Inequality-Top, Box-C1-Poincare-Face-Top, Box-C1-Slice-Holder-Top, and an out-of-date built book. Its five task-status warnings concern FGU/GPSM paper notes, not this statement. Thus this is not a claim that the repository-wide coherence gate passed. This review compares source text, note, actual Lean signature and definitions; no new build or kernel replay was run. No other comparison or audit fixture was read.

