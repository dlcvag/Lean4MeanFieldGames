# FGU-SP-OPERATOR report

Date: 2026-11-12. Branch: `work/FGU-SP-OPERATOR` (verified before other work).

## Outcome

All ten requested items are implemented without proof holes or extra assumptions.
The final theorem `exists_regularized_vi` provides a solution for every positive
regularization parameter. `exists_regularized_vi_sequence` chooses solutions for
`ε n = 1 / ((n : ℝ) + 1)`. Only the value-function component is regularized.

`PROPOSAL.md` contains the readable statements and exact final signatures,
including the complete bodies of the proposed definitions. No existing challenge,
`Spec/`, interface, dependency pin, or earlier paper module was changed.

## What is proved

| Module | Results |
|---|---|
| `Space.lean` | The native torus product `X`; reflexivity; convexity, closedness and nonemptiness of `K`; the reference pair `(Lp.const … 1, 0)`; fixed globally measurable periodic density/value/gradient representatives; their weak derivatives and `SolutionRegularity`; conjugate-exponent embeddings; almost-everywhere addition, subtraction, scalar and segment identities; norm transfer and the exact density-energy integral. |
| `Operator.lean` | Integrability of all three terms; construction as a genuine continuous linear functional using Mathlib `lpPairing` and continuous projections; the exact single-integral formula `A_apply`; zero outside `K`; integrability and cancellation in `A_sub_base`. |
| `OperatorMonotone.lean` | Pointwise cancellation of the value-density cross terms and `isMonotoneOperator_A`, using closed-half-space monotonicity. |
| `OperatorHemicontinuous.lean` | Pointwise continuity, an integrable majorant for every pairing term, dominated convergence along raw field segments, and `isHemicontinuousOperator_A` through the representative identities. |
| `Regularized.lean` | `lagrangian_lower`; uniform pointwise absorption of lower-order terms; the integrated density coercivity bound; the second-projection regularizer and its properties; the uniform two-component energy lower bound; coercivity and both existence results. |

The only three new representative definitions in `Space.lean` are `densityRep`,
`valueRep`, and `gradientRep`. `X` and `K` are abbreviations. `A` is the only new
definition in `Operator.lean`. The product norm and the Sobolev graph norm are the
library's maximum norms; all estimates use those actual norms.

## Coercivity details

The pointwise Lagrangian estimate is established separately, including `m = 0`:

`m^(β+1)/C - C*m ≤ JsimpleExt · p - m*Hfin`.

The positive momentum term in the Hamiltonian lower bound absorbs the reference
flux's linear momentum term. The lower density powers are absorbed into
`m^(β+1)`. Consequently the final lower bound keeps the full
`ε * ‖u‖^γ̄` term, with a positive constant independent of `ε ≥ 0`.

The task's proposed library coercivity criterion has a different shape: it asks
for a radial bound at every base point. The small variant
`isCoerciveOperator_of_product_power_lower_bound` is proved here instead. It needs
one admissible base point and a sum of two positive superlinear component powers;
it uses their minimum exponent and the maximum product norm. No library file was
changed.

## Reading the equations in a later packet

For a solution `(m,u)` of the regularized VI, test with `(η,u)`, with `η ≥ 0`.
The regularizer vanishes on the density-only difference, giving

`∫ (-u - Hfin(x,Du,m) + V) * (η-m) ≥ 0`.

Using `η = m + ζ` for nonnegative density tests gives the distributional
Hamilton–Jacobi inequality. Tests `η = 0` and `η = 2m` give complementarity.
Duality/localization then yields `Hfin ≤ V-u`, with equality where `m > 0`.
The existing `hext_eq_coe_Hfin` identifies this with the challenge's extended-real
Hamiltonian. These test-extraction and localization steps are guidance for the
next packet; they are not additional formal theorems in this packet.

Testing with `(m,u+ν)` and `(m,u-ν)`, both admissible, gives the regularized transport
identity

`(∫ (JsimpleExt · Dν + (m-1)*ν)) + ε * Torus.regularizer(u)(ν) = 0`. Smooth periodic tests transfer to
the Sobolev space through the existing cube/torus bridges. The limit packet must
prove estimates and convergence that remove the last term and identify the
nonlinear limits. In particular, mass one is not asserted at fixed positive `ε`:
testing with a constant value function still leaves the value regularizer term.

## What remains and uncertainties

No result requested in this packet remains unproved. The complete paper theorem,
uniform solution estimates, vanishing-regularization limit, and conversion of
that limit to the challenge's final solution predicates belong to later packets.
No false task statement, missing assumption, or mathematical obstruction was found.
Internal cross-checking of the space, pairings, majorant and coercivity found no
fidelity issue; it does not replace the project's independent review process.
No repository content encountered asked for an action outside this task.

## Validation and delivery

- `python3 tools/mfg.py doctor`: passed.
- Direct Lean compilation of all five modules: passed.
- `lake build` in `examples/FerreiraGomesUcer2025`: passed (9094 jobs).
- `python3 tools/mfg.py check`: passed. Kernel replay checked 3380 declarations
  in 132 modules; the axiom check passed for all 3380 declarations; coherence
  checked 246 notes with zero problems. The check also built the library,
  challenges, checkers and paper package and generated both book PDFs.
- The repository check reported 184 upstream declarations without notes as an
  informational backlog item; there was no failing gate.
- No tracked generated output changed during the check, so no restoration was needed.
- Final source scan found no forbidden constructs; all new Lean files are under
  1000 lines, with lines no longer than 100 columns.
- Commit: blocked by the sandbox. The explicit `git add` of the seven permitted
  files failed with `Unable to create .../.git/index.lock: Operation not permitted`.
  All seven files remain uncommitted on `work/FGU-SP-OPERATOR`. No push or landing
  was performed.

Suggested commit message for the owner/commit worker:

```text
feat(fgu): construct simple-power operator and regularized VI

Agent: codex
```
