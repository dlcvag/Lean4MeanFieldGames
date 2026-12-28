# Fidelity comparison: Perspective-Energy-Representation

## Premises recorded before opening Lean or the challenge

Source status: the note has `sources: []`, the `project-lemma` tag, and explicitly says that no printed source states this result. There is no cited passage to reconstruct or verify in `literature/` (that directory is absent in this checkout). The appropriate rule is `plan.md` section 7, "Restricted statements and project lemmas". This is not an audit claiming correspondence to a published theorem. The mathematical contract below was reconstructed from the note before opening its Lean or challenge; an independent proof sketch follows in the completed comparison.

For every real U continuous on the positive half-line, every globally continuous positive periodic density m, and every globally C^1 degree-one real lift X satisfying m(X(a)) Xprime(a)=1 at all real a, define V(s)=s U(1/s). The unweighted Eulerian energy integral_0^1 U(m(x)) dx equals integral_0^1 V(Xprime(a)) da. The positive derivative needed for reciprocal substitution must be a consequence of the stated assumptions. No convexity of U is needed.

## Binder and hypothesis inventory

The mathematical premises of this explicitly unsourced project lemma are classified under the project-lemma ruling, not as premises attributed to a nonexistent source. Rows for local expression variables describe notation, not additional assumptions.

| Binder or hypothesis | Classification | Meaning |
|---|---|---|
| `U : ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | Energy density. |
| `m : ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | Spatial density. |
| `X : ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | Spatial lift. |
| `hX : ContDiff ℝ 1 X` | ruled (plan.md section 7, project-lemma rule) | Globally C^1. |
| `hX_lift : ∀ a, X (a+1)=X a+1` | ruled (plan.md section 7, project-lemma rule) | Degree-one lift; a ranges over all reals. |
| `hm_cont : Continuous m` | ruled (plan.md section 7, project-lemma rule) | Global continuity. |
| `hm_per : Function.Periodic m 1` | ruled (plan.md section 7, project-lemma rule) | Period one, at every real x. |
| `hm_pos : ∀ x, 0 < m x` | ruled (plan.md section 7, project-lemma rule) | Every spatial value is positive. |
| `hjac : ∀ a, m (X a) * deriv X a = 1` | ruled (plan.md section 7, project-lemma rule) | Jacobian identity at every real label. |
| `hU_cont : ContinuousOn U (Ioi 0)` | ruled (plan.md section 7, project-lemma rule) | Continuity only on positive density values. |
| `a` quantified in `hX_lift` | ruled (plan.md section 7, project-lemma rule) | Every real label, with no almost-everywhere restriction. |
| `x` quantified in `hm_pos` | ruled (plan.md section 7, project-lemma rule) | Every real spatial point. |
| `a` quantified in `hjac` | ruled (plan.md section 7, project-lemma rule) | Every real label. |
| `x` in the Eulerian integral | typing | Integration variable on [0,1]. |
| `a` in the perspective integral | typing | Integration variable on [0,1]. |
| `s` in `fun s ↦ s * U (1 / s)` | typing | Argument of the explicitly defined perspective. |

## Comparison and independent proof

Verdict: PASS — the unweighted density energy and the perspective energy agree under exactly the printed assumptions.

This note declares itself a project lemma without a printed source. Its title and Statement describe the smooth-lift case actually asserted. `lean/PDEBase/FokkerPlanck/QuantileGeodesicConvexity.lean:41` has the same hypotheses and conclusion as the note and is textually identical through the conclusion to `Challenges/PDEBase/FokkerPlanck/QuantileGeodesicConvexity.lean:27`. In particular the left integrand is U(m), not U(m)*m, and the right integrand contains the indispensable Jacobian factor X'. There is no assumption of convexity, no assumption of an already-established energy equality, and no project-defined bundle in the target.

For an independent argument, the positive-density Jacobian identity implies X'(a)=1/m(X(a))>0. Hence X is strictly increasing, and its degree-one property implies X(1)=X(0)+1 and surjectivity on the real line. Put F=U composed with m. F is continuous and 1-periodic, because m is positive and U is continuous on its range. Ordinary change of variables and period-invariance of its integral give

    integral_0^1 F(x) dx
      = integral_X(0)^(X(0)+1) F(x) dx
      = integral_0^1 F(X(a)) X'(a) da
      = integral_0^1 X'(a) U(1/X'(a)) da.

This proves the exact statement, independently of the implementation. The fixed unit interval is essential to the stated normalization, not a silently selected domain. No unknown constant or witness appears. In fact applying the same substitution to m shows its unit mass is already implied, so omitting a separate unit-mass hypothesis loses nothing.

## Definitions, vacuity, junk values, and scope

The inline V(s)=s*U(1/s) passes the body, carrier, representative-independence, characterization, and choice checks: it is precisely this real perspective, no quotient or chosen representative is used, and its arbitrary totalized value at zero is never evaluated here. `hjac` alone rules out zero X', and `hm_pos` supplies its positive sign. Every derivative of X in the statement exists by C^1 regularity.

F is continuous on the compact unit interval. The range of X' on that interval is compact and lies in the positive half-line, so V composed with X' is continuous and integrable as well. Both integrals are genuine finite scalar Bochner integrals; no conclusion is obtained by assigning zero to a nonintegrable expression. Taking m=1 and X(a)=a+c for any real c gives a satisfiable family, and for U(r)=r^2 both energies equal 1. Nonconstant positive periodic unit-mass densities also supply examples via their inverse cumulative mass.

The statement is the full energy identity it advertises; it does not assert existence of X, geodesic optimality, or nonsmooth density coverage. None of the compact-support, L-infinity-duality, vector-target, or L1 compactness traps is applicable to this scalar continuous substitution theorem. Zero-density extensions are deliberately outside the strictly positive mass-coordinate setting, where inverse coordinates would cease to have a positive smooth Jacobian.

## Mechanical evidence

`mfg.py coherence` reported no warning for this statement and no zero-argument Prop in its closure. The command exited 1 because `docs/ledger.csv` is stale, additionally reporting a still-claimed task for Periodic-Mass-Coordinates-Existence and the aggregate backlog of 379 unnoted upstream declarations. These records were left unchanged. The proof helper at `lean/PDEBase/FokkerPlanck/PeriodicMassCoordinates.lean:244` was inspected: it is the genuine substitution formula followed by invariance of a periodic integral, not an assumed target. The audit does not claim a new kernel replay. No other system's comparison was read.


Form validation: `mfg.py audit-form` accepted this comparison with PASS; the required verdict line, binder table, classifications, ruling references, and relative-path form passed.
