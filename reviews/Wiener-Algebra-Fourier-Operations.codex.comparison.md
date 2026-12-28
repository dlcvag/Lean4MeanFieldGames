# Fidelity comparison: Wiener-Algebra-Fourier-Operations

## Premises recorded before opening Lean or challenge

The source metadata is `sources: []`. The note identifies a project lemma or project definition adapted from an unspecified private formalization, not a printed result. No bibliography key or passage in `literature/` is cited; this checkout has no `literature/` directory. Accordingly no independent printed-source premises can be reconstructed. The following is an independent mathematical contract reconstructed from the project statement, before inspecting its Lean, under the project-lemma provision of `plan.md` section 7. It does not purport to verify the unavailable private original.

For every complex sequence c on the integers, define the multiplier coefficient at k to be 2 pi i k c(k), and at every real spatial point x define the Fourier evaluation by sum_k c(k) exp(2 pi i k x), with zero for nonsummable families. Hermitian symmetry means c(-k)=conjugate(c(k)) for every integer k. The chosen period is one; neither regularity nor summability is a defining premise.

## Binder and hypothesis inventory

There is no printed-source attribution for these rows. `ruled` means the expressly declared project contract allowed by section 7, justified by the independent verification below; it does not claim an external source states these assumptions. There are no project-defined structures, bundles, hidden fields, or typeclass assumptions. Repeated binders are listed separately for each declaration.

| Binder or hypothesis | Classification |
| --- | --- |
| `diffFourier`: `c : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `diffFourier`: `k : ℤ` | ruled (plan.md section 7, project-lemma provision) |
| `evalFourier`: `c : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `evalFourier`: `a : ℝ` (evaluation point) | ruled (plan.md section 7, project-lemma provision) |
| `evalFourier`: `k : ℤ` (summation mode) | ruled (plan.md section 7, project-lemma provision) |
| `RealFourier`: `c : ℤ → ℂ` | ruled (plan.md section 7, project-lemma provision) |
| `RealFourier`: `k : ℤ` (universally quantified mode) | ruled (plan.md section 7, project-lemma provision) |

## Comparison and independent verification

Verdict: PASS

The definitions at `lean/AnalysisBase/Spec/FunctionalAnalysis/WienerAlgebra.lean:35`, `:38`, and `:41` agree exactly with the three note formulas. The normalization is period one, not period `2π`; the weight parameter in the other definitions is independently measured in frequency units. No challenge is claimed for this definition note.

| Definition | Body | Carrier/type | Representatives | Characterization | Arbitrary choice |
| --- | --- | --- | --- | --- | --- |
| `diffFourier` | PASS: `(2 * pi * I * k) * c k` | PASS: complex sequence to complex sequence | PASS: actual coefficients, no representatives | PASS: exactly the derivative multiplier for `exp(2πikx)` | PASS: algebraic expression, no differentiation fallback or choice |
| `evalFourier` | PASS: sum of `c k * exp(2πik a)` | PASS: real argument and complex output | PASS: extensional functions, not an a.e. or quotient representative | PASS: unconditional Fourier sum when it exists, declared zero otherwise | PASS: unique convergent sum in ℂ, explicitly disclosed zero fallback |
| `RealFourier` | PASS: `∀ k, c (-k) = star (c k)` | PASS: proposition depending on the entire complex sequence | PASS: pointwise equality | PASS: precisely Hermitian symmetry, not merely real coefficients | PASS: no witness selected |

For a single mode supported at integer m, evaluation is `z exp(2πimx)` and the multiplier is `2πimz` at m, confirming both sign and normalization. The zero mode has derivative coefficient zero. The sequence with coefficient `i` at 1 and `-i` at -1 is Hermitian despite nonreal coefficients, and evaluates to `-2 sin(2πx)`, a real function. At zero mode the Hermitian condition forces a real coefficient. The zero sequence satisfies it, so this is not an impossible predicate.

`RealFourier` is a parameterized condition, not an argument-free proposition in disguise. It characterizes coefficient symmetry, not a claimed necessary condition for reality of every totalized evaluation: a divergent family's assigned value zero could be real accidentally. The note makes the former definition and does not claim the latter equivalence.

No differentiability is assumed by the multiplier definition and none is asserted without summability/positive radius by the companion theorem. Fourier sums use the pinned Mathlib unconditional convention, not conditionally ordered or principal-value summation. A constant coefficient sequence is a divergent example and evaluates to the expressly declared zero. There is no division, integral, quotient choice, compact-support claim, scalar-duality claim, or weak compactness claim. Completeness of ℂ is the ordinary fixed target structure. The operations serve the stated periodic analysis use.

## Mechanical checks and audit scope

`mfg.py coherence` reported no argument-free `Prop` or disguised-theorem warnings. It exited with a stale `docs/ledger.csv` error; its other general notice was that 380 upstream declarations lack notes. These are record/coverage issues, not additional mathematical premises. The declaration bodies inspected here introduce no hidden fixed proposition. No records were regenerated.

This is a fidelity audit of the current source text and challenge signatures, not a new compilation or kernel replay. No other system's comparison or seeded-test fixture was consulted. No audit, approval, review, or committing command was run. The requested comparison form was checked with `mfg.py audit-form`.
