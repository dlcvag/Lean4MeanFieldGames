# Fidelity comparison — codex, 2026-11-28

## Premises reconstructed before reading the note statement or Lean

Source: literature/books/foundations/Evans2010.pdf, printed pp. 67–69 (PDF pp. 83–85), §2.4.1. Theorem 1 assumes arbitrary real displacement g in C²(R) and velocity h in C¹(R), defines the d'Alembert solution, and asserts C² regularity through t=0, the wave equation for every x and t>0, and joint interior limits to g(x₀), h(x₀) for every x₀. The reflection construction on printed p.69 instead takes half-line data, g(0)=h(0)=0, extends both oddly, and gives formula (10) for every x,t≥0. Its two branches agree on x=t because g(0)=0. The closing remark requires g″(0)=0 for C² regularity. Read with the preceding theorem, the classical half-line setting is g∈C²([0,∞)), h∈C¹([0,∞)), with those three compatibility conditions. Derivatives at zero are right derivatives. The boundary is x=0, t>0; initial traces are at every x₀>0. Continuous data already suffice for the displacement/boundary traces and compact-interval integrability; first derivatives of g and continuity of h suffice for the velocity trace. All data and evaluation points are universally quantified; the formula fixes the solution, with no existential constants or arbitrary choices.

## Binder inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| g : ℝ → ℝ | source | Arbitrary displacement, used only on the nonnegative half-line. |
| h : ℝ → ℝ | source | Arbitrary velocity, used only on the nonnegative half-line. |
| hg : ContDiffOn ℝ 2 g (Ici 0) | standing | Classical C² data, Theorem 1 p.68 applied by reflection on p.69. |
| hh : ContDiffOn ℝ 1 h (Ici 0) | standing | Classical C¹ velocity in the same construction. |
| hg0 : g 0 = 0 | source | Explicit compatibility in (9). |
| hh0 : h 0 = 0 | source | Explicit compatibility in (9). |
| hg''0 : iterated derivWithin g (Ici 0) at 0 = 0 | source | Explicit C² compatibility in the closing remark p.69. |
| x₀ : ℝ | source | Initial spatial point. |
| hx₀ : 0 ≤ x₀ | source | Closed half-line formula with compatible corner. |
| p : ℝ × ℝ in conclusion | typing | Joint space-time variable of the regularity or limit assertion. |
| r : ℝ in time-derivative maps | typing | Time variable in the one-sided derivative and interior derivative. |

## Source → note → Lean and definitions

The note is about the classical compatible-data reflection construction. Keeping its C²/C¹ and compatibility assumptions in individual trace corollaries is consistent with that setting, even though the traces alone admit weaker hypotheses. The actual signature in `lean/PDEBase/Hyperbolic/WaveHalfLine.lean` agrees with the note. No hidden structure or bundle is used. `waveHalfLine` unfolds in `lean/PDEBase/Spec/Hyperbolic/Wave.lean` to precisely the two expressions in Evans (10): plus g(x−t) and lower limit x−t when t≤x, minus g(t−x) and lower limit t−x otherwise; every coefficient is 1/2. At x=t the branches agree since g(0)=0. At t=0 it gives g(x), and at x=0 it gives 0, including the origin.

Definition-body check: PASS on the asserted quadrant. Carrier/type check: PASS; total real functions merely supply arbitrary extensions outside the half-line, which no claimed value depends on. Representative independence: PASS; these are pointwise functions, not equivalence classes. Characterization: PASS; this is the explicit reflected solution, not a predicate consistent with the PDE. Choice/junk check: PASS under the hypotheses. Each integration interval is a compact subset of [0,∞), so h is genuinely integrable; division is by the nonzero real number 2. No Classical.choose is used in the formula. The specification docstring incorrectly describes Evans's branches as open: the scanned source actually prints x≥t≥0 and 0≤x≤t. That historical-description error does not alter the formula or the note's claim.

Odd extension gives a direct independent proof: g extends C² because its value and second right derivative vanish at zero; its first derivative is even and matches there. The odd extension of h is C¹ because h(0)=0 and its first derivative is even. Apply the full-line d'Alembert formula, whose restriction agrees with these branches. This establishes genuine C² regularity throughout the closed quadrant, including x=t, rather than equality of junk derivatives. `Ici 0` has unique one-sided derivatives, so the compatibility hypothesis is a genuine second right derivative.

The hypotheses are simultaneously satisfiable, e.g. g(x)=x³ and h(x)=x on the nonnegative half-line (or both zero). No existential constant or witness occurs: the conclusion concerns this fixed function of g,h at universally quantified points. The assumptions and domains are readable classical PDE assumptions. These are separately named parts of the classical solution verification, not an auxiliary estimate presented as the whole wave theorem. No compact-support, L∞-duality, vector-integration or L¹-subsequence trap applies.

## Target-specific check

`HasDerivWithinAt` gives an actual right time derivative with specified value h(x₀), and the second conjunct gives the joint interior limit of the ordinary time derivative. The domain x,t>0 guarantees that `deriv` is genuine. The approach (x₀+1/n,1/n) makes its filter nontrivial. Differentiating the odd-data d'Alembert formula gives cancellation of the two displacement derivatives at t=0 and the sum h(x₀)+h(x₀) divided by 2. At x₀=0 the value is h(0)=0, consistent with the stationary boundary. No assertion of two-sided differentiability of the arbitrary negative-time extension is hidden here. There is no independent challenge for this target.

Verdict: PASS — the note and actual Lean statement faithfully express this part of the compatible classical reflection solution.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this statement or its definition closure, including no nullary Prop warning. It exited 1 for unrelated missing notes Box-C1-Face-Trace-Inequality-Top, Box-C1-Poincare-Face-Top, Box-C1-Slice-Holder-Top, and an out-of-date built book. Its five task-status warnings concern FGU/GPSM paper notes, not this statement. Thus this is not a claim that the repository-wide coherence gate passed. This review compares source text, note, actual Lean signature and definitions; no new build or kernel replay was run. No other comparison or audit fixture was read.

