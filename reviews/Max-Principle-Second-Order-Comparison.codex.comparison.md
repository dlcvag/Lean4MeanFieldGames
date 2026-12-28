# Fidelity comparison: Max-Principle-Second-Order-Comparison

## Premises recorded before opening Lean or challenge

The source metadata is `sources: []`. The note identifies a project lemma or project definition adapted from an unspecified private formalization, not a printed result. No bibliography key or passage in `literature/` is cited; this checkout has no `literature/` directory. Accordingly no independent printed-source premises can be reconstructed. The following is an independent mathematical contract reconstructed from the project statement, before inspecting its Lean, under the project-lemma provision of `plan.md` section 7. It does not purport to verify the unavailable private original.

For all positive real T,mu and real functions h on the real line: assume continuity on [0,T], existence of first and second derivatives on (0,T), nonpositive values at both endpoints, and h-double-prime >= mu squared times h at every interior point. Then h is nonpositive at every point of the closed interval. No differentiability at endpoints, nonnegativity of h, or continuity of its second derivative is assumed.

## Binder and hypothesis inventory

There is no printed-source attribution for these rows. `ruled` means the expressly declared project contract allowed by section 7, justified by the independent verification below; it does not claim an external source states these assumptions. There are no project-defined structures, bundles, hidden fields, or typeclass assumptions. Repeated binders are listed separately for each declaration.

| Binder or hypothesis | Classification |
| --- | --- |
| `max_principle_ode`: `T : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `max_principle_ode`: `μ : ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `max_principle_ode`: `hT : 0 < T` | ruled (plan.md section 7, project-lemma provision) |
| `max_principle_ode`: `hμ : 0 < μ` | ruled (plan.md section 7, project-lemma provision) |
| `max_principle_ode`: `h : ℝ → ℝ` | ruled (plan.md section 7, project-lemma provision) |
| `max_principle_ode`: `h_cont : ContinuousOn h (Icc 0 T)` | ruled (plan.md section 7, project-lemma provision) |
| `max_principle_ode`: `h_diff1 : DifferentiableOn ℝ h (Ioo 0 T)` | ruled (plan.md section 7, project-lemma provision) |
| `max_principle_ode`: `h_diff2 : DifferentiableOn ℝ (deriv h) (Ioo 0 T)` | ruled (plan.md section 7, project-lemma provision) |
| `max_principle_ode`: `h0 : h 0 ≤ 0` | ruled (plan.md section 7, project-lemma provision) |
| `max_principle_ode`: `hT_bd : h T ≤ 0` | ruled (plan.md section 7, project-lemma provision) |
| `max_principle_ode`: `hineq : ∀ t ∈ Ioo 0 T, μ² * h t ≤ deriv (deriv h) t` | ruled (plan.md section 7, project-lemma provision) |
| `max_principle_ode`: `t : ℝ` inside `hineq` | ruled (plan.md section 7, project-lemma provision) |
| `max_principle_ode`: `t ∈ Ioo 0 T` inside `hineq` | ruled (plan.md section 7, project-lemma provision) |
| `max_principle_ode`: `t : ℝ` universally quantified in the conclusion | ruled (plan.md section 7, project-lemma provision) |
| `max_principle_ode`: `t ∈ Icc 0 T` restricting the conclusion | ruled (plan.md section 7, project-lemma provision) |

## Comparison and independent proof

Verdict: PASS

The note's premises and quantifiers agree with `lean/AnalysisBase/TimeSpaces/SinhComparison.lean:28` and `Challenges/AnalysisBase/TimeSpaces/SinhComparison.lean:21`. All endpoints and inequality directions match. In particular the assumption is `μ²h≤h''`, and the conclusion is `h≤0`, not the reversed maximum principle. There are no project-defined predicates, bundles, or structure fields in the statement closure.

Independent proof: if some value is positive, continuity on the nonempty compact interval gives a positive maximum. Endpoint nonpositivity places that maximum at an interior point s. Ordinary differentiability gives h'(s)=0. If h''(s)>0, differentiability of h' at s makes h'(y)>0 for all sufficiently close y>s. The mean value theorem then gives h(y)>h(s), a contradiction. Thus h''(s)≤0, whereas the differential inequality gives h''(s)≥μ²h(s)>0. This argument needs no continuity of h'' and no derivative at an endpoint.

The derivative assumptions are `DifferentiableOn` on the open interval. At each tested point that interval is a neighborhood, so these assumptions imply ordinary `DifferentiableAt` of h and of its global derivative. Hence neither occurrence of `deriv` can be the nondifferentiability fallback. The second derivative is the derivative of the actual first derivative on an entire neighborhood, not of an arbitrary supplied function. The ambient values outside [0,T] do not affect the conclusion. The prose note correctly says twice differentiable; the code docstring's stronger informal “C²” description is unnecessary and not the signature's premise.

For any T,mu>0 the zero function satisfies every assumption, and h=-1 is a nonzero example with `μ²h<0=h''`. Thus neither the interval nor the hypothesis class is empty. There is no auxiliary constant or existential witness in the conclusion; it depends only on h,T,mu as stated. The range mu>0 is an explicit project scope, not a claim that this is the sharpest maximum principle; mu=0 also has a separate convexity argument and mu<0 has the same square. The note claims neither extension.

No integration, division, square root, quotient representation, fixed proposition, or arbitrary choice appears in the statement. The compactness used is of a real closed interval, not weak compactness of an L¹ bounded family. The compact-support, scalar-duality and vector-target traps are absent. The concrete ODE claim is readable and is the full project lemma recorded by the note.

## Mechanical checks and audit scope

`mfg.py coherence` reported no argument-free `Prop` or disguised-theorem warnings. It exited with a stale `docs/ledger.csv` error; its other general notice was that 380 upstream declarations lack notes. These are record/coverage issues, not additional mathematical premises. The declaration bodies inspected here introduce no hidden fixed proposition. No records were regenerated.

This is a fidelity audit of the current source text and challenge signatures, not a new compilation or kernel replay. No other system's comparison or seeded-test fixture was consulted. No audit, approval, review, or committing command was run. The requested comparison form was checked with `mfg.py audit-form`.
