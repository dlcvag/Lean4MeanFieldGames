# Fidelity comparison: Geodesic-Derivative-Energy-Convexity

## Premises recorded before opening Lean or the challenge

Source status: the note has `sources: []`, the `project-lemma` tag, and explicitly says that no printed source states this result. There is no cited passage to reconstruct or verify in `literature/` (that directory is absent in this checkout). The appropriate rule is `plan.md` section 7, "Restricted statements and project lemmas". This is not an audit claiming correspondence to a published theorem. The mathematical contract below was reconstructed from the note before opening its Lean or challenge; an independent proof sketch follows in the completed comparison.

For every natural number k, every pair of globally C^k real functions X0 and X1, and every real parameter tau, form X_tau=(1-tau)X0+tau X1. Integrate the square of its kth spatial derivative on the fixed unit interval. The required conclusions are the second-parameter-derivative formula for all real tau and convexity on all of R. Order zero means the function itself. No positivity, periodicity, lift normalization, or probability-density assumption is needed.

## Binder and hypothesis inventory

The mathematical premises of this explicitly unsourced project lemma are classified under the project-lemma ruling, not as premises attributed to a nonexistent source. Rows for local expression variables describe notation, not additional assumptions.

| Binder or hypothesis | Classification | Meaning |
|---|---|---|
| `k : ℕ` | ruled (plan.md section 7, project-lemma rule) | Every finite derivative order, including zero. |
| `X₀ : ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | First real function. |
| `X₁ : ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | Second real function. |
| `hX₀ : ContDiff ℝ k X₀` | ruled (plan.md section 7, project-lemma rule) | Globally C^k. |
| `hX₁ : ContDiff ℝ k X₁` | ruled (plan.md section 7, project-lemma rule) | Globally C^k. |
| `let Ek : ℝ → ℝ` | ruled (plan.md section 7, project-lemma rule) | Fixed integral functional; not an arbitrary witness or assumption. |
| `τ` in the definition of `Ek` | typing | Real argument of the energy. |
| `a` in the integral defining `Ek` | typing | Lebesgue integration variable from zero to one. |
| `b` in the interpolated function | typing | Spatial variable differentiated k times. |
| `∀ τ : ℝ` in the conclusion | ruled (plan.md section 7, project-lemma rule) | The second-derivative formula holds at every real parameter. |
| `a` in the second-derivative integral | typing | Variable of the squared derivative difference. |

## Comparison and independent proof

Verdict: PASS — the full stated quadratic-energy identity and convexity are expressed, with sufficient regularity and no hidden premise.

There is no external-source restriction to reconcile: this is expressly an auxiliary project result under `plan.md` section 7. The note's Statement quantifies over arbitrary C^k real functions, not just normalized lifts. Its title and Fidelity section acknowledge that scope. It does not claim an optimal-transport existence theorem.

At `lean/PDEBase/FokkerPlanck/QuantileGeodesicConvexity.lean:243`, the conclusion is the conjunction of the second-derivative formula for every real parameter and `ConvexOn ℝ univ Ek`. Both conclusions match the note, including the factor 2, the square outside the derivative difference, and the entire real parameter domain. The declaration header through its conclusion is textually identical to `Challenges/PDEBase/FokkerPlanck/QuantileGeodesicConvexity.lean:65`. There are no section variables or project-defined structures in its statement. `ConvexOn` is Mathlib's usual Jensen inequality, together with convexity of the domain; it does not abbreviate a pre-assumed conclusion.

Independently, put f0=D^k X0, f1=D^k X1 and d=f1-f0. These are continuous. Linearity of the kth derivative gives D^k X_tau=f0+tau*d, including k=0. On the compact unit interval all three coefficients below are integrable, and

    Ek(tau) = A + B*tau + C*tau^2,
    A = integral f0^2, B = 2 integral f0*d, C = integral d^2 >= 0.

Thus Ek is an ordinary polynomial in tau, Ek''=2C, and its Jensen deficit is C*theta*(1-theta)*(tau1-tau2)^2, which is nonnegative for theta in [0,1]. This proves the exact general statement without invoking the Lean proof. Constants A,B,C depend only on k,X0,X1 and the fixed integration interval, never on tau. No existential constants or witnesses occur in the target.

## Definitions, vacuity, junk values, and scope

The local energy definition passes all five definition checks: its body is precisely the integral in the note; its carrier is a real-valued function of a real parameter; there is no quotient representative; it characterizes this energy exactly rather than selecting a function satisfying an unrelated predicate; and it makes no arbitrary choice. `iteratedDeriv` evaluates the iterated Fréchet derivative on unit directions, which is the ordinary scalar kth derivative here. At order zero it is X itself, not zero. `ContDiff ℝ k` ensures that every derivative used is genuine and continuous. The resulting integrals are finite continuous-function integrals, so neither derivative defaults nor nonintegrable-integral defaults prove the claim.

A nonconstant witness is k=0, X0=0, X1(a)=a: Ek(tau)=tau^2/3 and Ek''=2/3. For any fixed k one can instead take X0=0 and X1(a)=a^k to obtain a nonzero quadratic coefficient. Equal endpoints give the legitimate constant-energy case. There is no omitted finite derivative order or parameter endpoint. This is a substantive energy theorem, not merely an equality obtained by renaming its conclusion as a premise. The usual compact-support, L-infinity-duality, vector-target, and L1 weak-compactness traps do not arise: the functions are scalar and continuous on the integration interval.

## Mechanical evidence

`mfg.py coherence` emitted no hidden zero-argument Prop or other warning naming this statement. It reported a stale `docs/ledger.csv`, a still-claimed task for Periodic-Mass-Coordinates-Existence, and the aggregate backlog of 379 upstream declarations without notes. These are not omitted hypotheses of this theorem. The coherence command exited 1 for the stale ledger; no record was repaired. This audit reads the current statement, challenge, definitions, and proof text; it does not claim a fresh kernel replay. No other system's comparison was read.


Form validation: `mfg.py audit-form` accepted this comparison with PASS; the required verdict line, binder table, classifications, ruling references, and relative-path form passed.
