# Fidelity comparison — codex, 2026-11-28

## Premises reconstructed before reading the note statement or Lean

Source: literature/books/foundations/Evans2010.pdf, §2.4.2, printed pp.80–81 (PDF pp.96–97). Theorem 4 is explicitly for n≥2, arbitrary forcing f∈C^(floor(n/2)+1)(Rⁿ×[0,∞)), and the solution fixed by (41); it asserts C² through the initial boundary, the forced wave equation at t>0, and zero initial displacement and velocity. Example (i) separately gives the n=1 formula u(x,t)=1/2 ∫₀ᵗ∫_(x-t+s)^(x+t-s) f(y,s)dy ds, equivalently (43). The natural n=1 regularity premise is f∈C¹(R×[0,∞)); differentiation of the endpoint integrals twice needs only f and its first derivatives. All forcing functions and all x∈R,t≥0 are universal. There are no data-dependent constants or freely chosen witnesses. This is a one-dimensional consequence of the example, not literally an instance of the theorem's n≥2 quantifier.

## Binder inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| f : ℝ → ℝ → ℝ | source | Arbitrary scalar forcing in Example (i). |
| hf : ContDiffOn ℝ 1 (fun p => f p.1 p.2) (univ ×ˢ Ici 0) | source | C¹ forcing for the one-dimensional construction; see independent differentiation proof below. |
| p : ℝ × ℝ in hf and conclusion | typing | Uncurries the forcing/solution into joint space-time maps. |

## Source → note → Lean

The actual signature at `lean/PDEBase/Hyperbolic/WaveDuhamel.lean:874` agrees with the note: joint C¹ forcing on the closed upper half-plane implies joint C² regularity there. The note explicitly acknowledges the n≥2 header of Theorem 4 and cites Example (i) for n=1, so it does not claim coverage of the higher-dimensional theorem. The one-dimensional C¹ premise is justified directly from the displayed formula, rather than by applying a theorem outside its quantified dimension range. No independent challenge was supplied for this target.

Independent proof: let I±(x,t)=∫₀ᵗ f(x±(t−s),s) ds. Then u_x=(I+−I−)/2 and u_t=(I++I−)/2. Leibniz differentiation shows I± are C¹ on the closed half-plane from joint C¹ of f; the moving upper endpoint contributes f(x,t). Thus the two partial derivatives form a C¹ differential, giving C², with right derivatives at t=0. These are local compact-domain arguments, requiring no global bounds or support assumptions.

Definition-body check: PASS. `waveDuhamel` is the iterated integral displayed in Evans Example (i), before its change of integration variable in (43). Carrier/type: PASS; currying and total real functions are harmless and negative-time values never enter a nonnegative-time integral. Representative independence: PASS; no quotient representatives are used. Characterization: PASS; the particular zero-data Duhamel solution is fixed. Choice/default check: PASS under hf. Continuity on each compact backward cone makes each inner integral integrable, and its dependence on s is continuous, making the outer integral integrable. Division is by 2. The formula has no arbitrary chosen witness or fallback branch. Its parameter-dependent domains include s=0 and s=t correctly.

The hypotheses hold for f=1, giving u=t²/2 on t≥0, a nonzero test in addition to f=0. No existential constants are hidden. `ContDiffOn` states actual regularity, not a vanishing junk derivative. No project-defined bundle appears. Readability is standard scalar PDE language. The regularity component is explicitly named and not offered as the entire forced-wave theorem; no known compact-support, scalar-duality, vector-target or L¹-compactness trap applies.

Verdict: PASS — the exact one-dimensional formula and its independently justified C¹-to-C² conclusion agree with the note and Lean.

## Mechanical checks and scope

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this statement or its definition closure, including no nullary Prop warning. It exited 1 for unrelated missing notes Box-C1-Face-Trace-Inequality-Top, Box-C1-Poincare-Face-Top, Box-C1-Slice-Holder-Top, and an out-of-date built book. Its five task-status warnings concern FGU/GPSM paper notes, not this statement. Thus this is not a claim that the repository-wide coherence gate passed. This review compares source text, note, actual Lean signature and definitions; no new build or kernel replay was run. No other comparison or audit fixture was read.

