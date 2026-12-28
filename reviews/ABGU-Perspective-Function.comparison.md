# Fidelity comparison: ABGU-Perspective-Function

Auditor: codex (OpenAI), 2026-11-23. Scope: `perspective`, `Fj`, `Fm`, `FjAlong`, and `FmAlong`. This source reconstruction was written before opening the note or any Lean/challenge file. No other panel comparison was consulted.

## Source premises and quantifiers, recorded first

The canonical source is `literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, registered SHA-256 `f4f0e3d5644523bf01a1f53d9fe09b9549c8be96e364680cc787483162b70000`. The source equation labelled `Legendre trans` (lines 262–264) fixes the sign convention
`L(x,v) = sup_{p in R} (-v p - H(x,p))`, for every `x in [0,1]` and every real velocity `v`.

The source's Hamiltonian Assumption 1, `assump:H` (lines 412–421), assumes `H` and its momentum derivative `D_p H` are C1 on `[0,1] × R`; for every `x in [0,1]`, `H(x,p)/|p|` tends to positive infinity as `|p|` tends to infinity, and `D_pp H(x,p)>0` for every real momentum `p`. These are standing assumptions for the finite, differentiable formulas in Remark 2.1 (`rem:Lagrangian`, lines 424–447). The remark gives C1 regularity of `L` and `D_v L` and strict convexity in the velocity.

Equation `gen_pers_func` (lines 323–325) defines the full perspective by
`F(x,j,m) = sup_{p in R} (-j p - m H(x,p))`. Equation `non-sing pers func` (lines 327–330) gives its finite formula `m L(x,j/m)` only for strictly positive `m` and arbitrary real `j`. Here `x` is in `[0,1]`. The positive-mass restriction is substantive: at zero mass, nonzero flux has infinite cost, and the source explicitly excludes vanishing-density singularities from the differentiable formulation (lines 469–488).

For every `x in [0,1]`, every `j in R`, and every `m>0`, equation `eq:pers-derivatives` (lines 437–444) identifies
`F_j(x,j,m) = D_v L(x,j/m)` and
`F_m(x,j,m) = -D_v L(x,j/m) (j/m) + L(x,j/m)`.
No arbitrary choice of maximizer is part of these formulas. The mass and flux are scalar, and all signs depend on the source's negative-sign Legendre convention.

For the composed coefficients in the associated PDE (lines 333–343), `T>0`, `(t,x)` ranges over the rectangle `(0,T) × (0,1)` (and its closure when boundary values are evaluated), and the potential `phi` is differentiable enough to supply classical derivatives. The coefficients mean exactly `F_j(x,-phi_t(t,x),phi_x(t,x))` and `F_m(x,-phi_t(t,x),phi_x(t,x))`, on the positive-density branch `phi_x>0`. They are coefficient definitions, not a claim that every arbitrary function has these classical derivatives. The surrounding classical formulation later uses C2 potentials. Boundary data are positive C1 probability densities, but the pointwise coefficient formulas themselves do not depend on those densities or their normalization.

## Verdict and scope

Verdict: PASS

The five definitions reproduce the note exactly, and they characterize the source's finite, positive-density coefficients in the regime the note identifies. The note expressly declares the real-valued totalization, its zero fallback when the supremum is unbounded, and division by zero. This pass does **not** identify the totalized real-valued function with the paper's extended-real perspective at zero density: the Statement and Fidelity section explicitly exclude that identification. The source's boundary behavior is described rather than silently discarded. There is no theorem or challenge target attached to this definition note.

## Binder and hypothesis table

Every argument below is universally parameterized data, except the momentum index bound by the supremum and the differentiation variable. Repeated arguments are listed separately for the five audited declarations. The local definition closure is `lagrangian`, `DvL`, `partialT`, `partialX`, `closedRect`, and `SpaceTime`. None contains a project-defined structure or bundled hypothesis. In particular, no `HypothesisH` argument is silently assumed by these total definitions; its conditions govern the source interpretation discussed separately below.

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `perspective.H : ℝ → ℝ → ℝ` | source | Hamiltonian in `gen_pers_func`; extension in the spatial variable is discussed below. |
| `perspective.x : ℝ` | source | Spatial argument of F; source meaning is on `[0,1]`. |
| `perspective.j : ℝ` | source | Arbitrary real flux in `gen_pers_func`. |
| `perspective.m : ℝ` | source | Density argument; positive mass is the differentiable source regime. |
| `perspective` supremum index `p : ℝ` | source | The source supremum is over all real momenta. |
| `Fj.H : ℝ → ℝ → ℝ` | source | Hamiltonian determining L. |
| `Fj.x : ℝ` | source | Spatial argument in `eq:pers-derivatives`. |
| `Fj.j : ℝ` | source | Real flux in that formula. |
| `Fj.m : ℝ` | source | Density in that formula; source interpretation requires `m>0`. |
| `Fm.H : ℝ → ℝ → ℝ` | source | Hamiltonian determining L. |
| `Fm.x : ℝ` | source | Spatial argument in `eq:pers-derivatives`. |
| `Fm.j : ℝ` | source | Real flux in that formula. |
| `Fm.m : ℝ` | source | Density in that formula; source interpretation requires `m>0`. |
| `FjAlong.T : ℝ` | standing | Time horizon defining the source rectangle; the source regime has `T>0`. |
| `FjAlong.H : ℝ → ℝ → ℝ` | source | Hamiltonian of the associated problem. |
| `FjAlong.f : SpaceTime → ℝ` | source | Potential substituted into the first coefficient. |
| `FjAlong.z : SpaceTime` | source | Point `(t,x)` at which that coefficient is evaluated. |
| `FmAlong.T : ℝ` | standing | Same time horizon. |
| `FmAlong.H : ℝ → ℝ → ℝ` | source | Hamiltonian of the associated problem. |
| `FmAlong.f : SpaceTime → ℝ` | source | Potential substituted into the second coefficient. |
| `FmAlong.z : SpaceTime` | source | Point `(t,x)` at which that coefficient is evaluated. |
| `lagrangian.H : ℝ → ℝ → ℝ` in the closure | source | Hamiltonian in `Legendre trans`. |
| `lagrangian.x : ℝ` in the closure | source | Spatial parameter in `Legendre trans`. |
| `lagrangian.v : ℝ` in the closure | source | Arbitrary real velocity in `Legendre trans`. |
| `lagrangian` supremum index `p : ℝ` | source | Momentum in the Legendre transform. |
| `DvL.H : ℝ → ℝ → ℝ` in the closure | source | Hamiltonian determining L. |
| `DvL.x : ℝ` in the closure | source | Spatial parameter of `D_v L`. |
| `DvL.v : ℝ` in the closure | source | Velocity at which the derivative is taken. |
| `DvL` differentiation variable `w : ℝ` | typing | Bound variable expressing the real function differentiated at v. |
| `partialT.T : ℝ` in the closure | standing | Time horizon in the rectangle used for differentiation. |
| `partialT.f : SpaceTime → ℝ` in the closure | source | Potential being differentiated. |
| `partialT.z : SpaceTime` in the closure | source | Point of differentiation. |
| `partialX.T : ℝ` in the closure | standing | Time horizon in the rectangle used for differentiation. |
| `partialX.f : SpaceTime → ℝ` in the closure | source | Potential being differentiated. |
| `partialX.z : SpaceTime` in the closure | source | Point of differentiation. |
| `closedRect.T : ℝ` in the closure | standing | The closed rectangle is `[0,T] × [0,1]`. |
| Bare extensions of H from `[0,1] × ℝ` and f from the rectangle | ruled | `docs/drafts/AlmadehBakaryanGomesUcer2026/DESIGN.md`, Setting, questions 2–3 and Decisions dated 19 November 2026; they are coordinate representatives, with no source assertion about values outside the domain. |
| Within-rectangle derivative convention | ruled | Same recorded decision, question 2: use `ContDiffOn` and `fderivWithin` on the closed rectangle. |
| Formula-defined coefficients from H, rather than independent supplied L and derivative data | ruled | Same recorded decision, question 3: compute L and `D_v L` from H. |

`SpaceTime = ℝ × ℝ` has no binders or project-defined fields. Its two coordinates are the source's time and space. There are no hidden instances imposing regularity, no fixed proposition with no arguments, and no excess binder. The real-valued supremum and total derivatives are codomain/convention choices, not extra hypotheses; their limitations are evaluated below.

For completeness, the assumption bundle referred to by the note's conditional derivative claim is inspected as well; it is **not** an input to any audited definition:

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `HypothesisH.H : ℝ → ℝ → ℝ` | source | Hamiltonian of Assumption 1. |
| `HypothesisH.DpH : ℝ → ℝ → ℝ` | typing | Named representative of the momentum derivative, constrained by the next field. |
| `HypothesisH.contDiffOn_H` | standing | `H` is C1 on `[0,1] × ℝ`. |
| `HypothesisH.hasDerivAt_p` | standing | For every x in `[0,1]` and p in ℝ, `DpH x p` is the actual derivative of H in p. |
| `HypothesisH.contDiffOn_DpH` | standing | That actual derivative is jointly C1. |
| `HypothesisH.superlinear` | standing | For every x in `[0,1]`, `H(x,p)/abs(p)` tends to infinity as `abs(p)` tends to infinity. |
| `HypothesisH.DppH_pos` | standing | For every x in `[0,1]` and p in ℝ, the momentum derivative of `DpH` is positive. |
| Universally bound x and membership `x ∈ [0,1]` in the last four fields | standing | The source explicitly quantifies its Hamiltonian conditions over the closed spatial interval. |
| Universally bound p in `hasDerivAt_p` and `DppH_pos` | standing | The source conditions hold at every real momentum. |
| Bound q in the derivative expressions | typing | Lambda variable for momentum differentiation. |
| Bound p in the superlinear limit | typing | Lambda variable whose escape to infinity encodes the source limit. |

## Source against note

The cited equation labels and line references are present in the local canonical source. Its SHA-256 was recomputed and equals the registry value above. The citekey `almadehRankingMeanFieldPlanning2026` resolves to the matching title and authors in `bibliography/mfgv10_nn.bib`; the older registry prose saying that entry remains merely proposed is stale metadata, not a mismatch in this note's citation. The misprint registry contains no correction affecting these equations.

The negative sign in the Legendre transform, the flux variable, both derivative formulas, and the negative time derivative in the composition all agree. The source has no free choice of L: it is computed from H, as in Lean. The note states both the nonsingular formula and its domain of source meaning. It does not claim that the real supremum represents an infinite cost. Its counterexample with a discontinuous superlinear H correctly explains why superlinearity alone cannot ensure finiteness: along `p → 0`, `-H(p)=1/p²-p²` is unbounded above.

The source's coefficient interpretation also requires its Hamiltonian assumptions and actual differentiability of f. The note's linked Lagrangian and partial-derivative conventions, and its Fidelity paragraph explicitly invoking Assumption 1, provide those conditions. Positive mass alone would not make an arbitrary H regular, but no unconditional derivative identity is asserted by the note. These formulas do not stand in for a theorem proving Remark 2.1; that equivalence remains a separate mathematical proof obligation.

## Note against Lean

In `Spec/Definitions.lean` lines 78–97 the bodies are exactly the five displayed formulas. `perspective` takes a real indexed supremum. `Fj` uses `DvL H x (j/m)`. `Fm` has the source's minus sign in front of the product and adds L. `FjAlong` and `FmAlong` take `z.2` as space, use `-(partialT T f z)` as flux, and `partialX T f z` as density. No extra time derivative, coordinate swap, exponent, or scalar factor is introduced. The named definitions in the standalone challenge (lines 81–100) have the same bodies; no theorem challenge is assigned to this note.

The local dependency bodies have also been inspected: `DvL` differentiates the actual `lagrangian`; `lagrangian` has the correct negative-sign supremum; `partialT` and `partialX` apply `fderivWithin` on `[0,T] × [0,1]` to `(1,0)` and `(0,1)`, respectively. There are no supplied derivative values that could be selected independently of H or f.

## Separate definition assessments

- **Body — PASS for all five definitions.** They are precisely the note's formulas and the source's formulas in the stated finite, positive-mass regime.
- **Carrier/type — PASS for the explicitly totalized interface.** The coordinates and scalar variables are real. Using bare extensions of functions introduces no restriction on the source functions. A real codomain cannot encode infinite perspective costs, and the note openly limits the identification to finite supremum values. Thus the zero-mass extended-real perspective is not covered by this definition's fidelity claim.
- **Independence of representatives — PASS in the source domain.** If two extensions of H agree on `[0,1] × ℝ`, then for x in that interval they give identical functions of momentum and identical L and velocity derivatives. If two C1 extensions of f agree on the closed rectangle, their derivatives within it agree. When `T>0` the rectangle is convex with nonempty interior and has unique within-derivatives even at its sides; hence the along-coefficients do not depend on the chosen extension. This is pointwise C1 data, not an Lp or BV equivalence-class construction. No assertion of a.e.-representative invariance is needed or made.
- **Characterization — PASS in the stated regime.** The formulas determine the source coefficients, rather than merely satisfying a necessary property. For fixed x and positive m, factor m out of the defining supremum to get `F=m L(x,j/m)`. Continuity plus superlinearity forces `-v p-H(x,p)` to tend to minus infinity and gives a maximizer; strict convexity makes it unique. The critical equation is `H_p(x,p)=-v`. Since `H_pp>0`, its inverse is differentiable, and differentiation gives `L_v(x,v)=-p`. The chain rule then yields `F_j=L_v(x,j/m)` and `F_m=L(x,j/m)-(j/m)L_v(x,j/m)`. Substitution of `j=-f_t`, `m=f_x>0` proves the two along identities. This proof also confirms the recorded derivative convention does not add mathematical generality in the source's setting.
- **Arbitrary choice/junk — PASS with the disclosed scope.** There is no `Classical.choose` witness in these project definitions. The real supremum, `deriv`, `fderivWithin`, and division do have totalization conventions; these can change the value outside the source regime and are explicitly acknowledged by this note and its linked definition notes. In the source regime the supremum and derivatives are mathematically unique, and m is nonzero. No mathematical coefficient then depends on a fallback or arbitrary selection.

## Vacuity, boundary checks and known traps

Take `H(x,p)=p²/2`, `T=1`, and `f(t,x)=x+a t`, with any real a. Assumption 1 holds, `L(x,v)=v²/2`, `D_v L=v`, and `f_x=1`. Thus `F=j²/(2m)`, `F_j=j/m`, `F_m=-j²/(2m²)` for positive m, and the along-coefficients are `-a` and `-a²/2`. This gives a nonempty, nontrivial source regime and checks the signs independently. It is an analytic witness, not a newly compiled Lean proof.

At `m=0`, `j=1` for the same H, the source supremum is positive infinity whereas the Lean real supremum is zero. For negative m it is also unbounded above. The note explicitly states this failure of unrestricted identification; passing this audit cannot license use of those values as physical perspective costs. For `m>0`, lack of regularity/coercivity can likewise activate the supremum or derivative fallback, so Assumption 1 remains necessary to the derivative interpretation. The real `iSup` unbounded fallback was checked against Mathlib's `ciSup_of_not_bddAbove` convention.

For `T=0`, the rectangle is a segment and its time derivative need not be uniquely determined; for `T<0` it is empty. The linked partial-derivative note explicitly excludes that source reading, and the source and subsequent theorem uses require `T>0`. There are no integrals in the five audited definitions or their local closure, hence no nonintegrability default hiding a condition. There is no test-support condition, dual-space identification, vector-valued theorem, or L1 compactness claim here. The four listed known traps do not apply. The coefficients remain readable one-dimensional scalar formulas, and no weak surrogate theorem is being substituted for a requested paper result.

## Mechanical warnings

The parent audit ran the read-only command `python3 tools/mfg.py coherence`: it inspected 686 notes and exited 1 with six synchronization problems. The generated book fragment for this note does not match its note; the other three requested notes have the same fragment drift, and the built book edition and `docs/ledger.csv` are stale. These are recorded limitations of generated metadata, not discrepancies between this note and the inspected Lean definitions; this audit changes no generated file.

Coherence emitted no disguised zero-argument `Prop` or other semantic warning for these five declarations or their local closure. The only additional warnings reported were three unrelated GPSM task-status warnings and 331 upstream declarations lacking notes. Those warnings do not conceal an assumed theorem in this definition. No build was run and no claim of fresh compilation is made.
