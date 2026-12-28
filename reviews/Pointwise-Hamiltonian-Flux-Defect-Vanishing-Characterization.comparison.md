# Fidelity comparison: Pointwise-Hamiltonian-Flux-Defect-Vanishing-Characterization

Auditor: codex. Date: 2026-11-29.

## Source premises (recorded before opening target Lean)

Source read before the target Lean: EkelandTemam1999.pdf, printed pp. 21-22 visually inspected: Proposition 5.1 characterizes subgradients by equality F(u)+F*(u*)=<u,u*>; Corollary 5.2 concerns conjugate subgradients. For a convex function differentiable at p, the supporting functional is its derivative and is unique. GomesRicciardi2026/final_version.tex assumes a finite-dimensional Hamiltonian continuous, strictly convex/differentiable in p with superlinear power growth; its dual variational integrand is m L(x,w/m), where L(x,q)=H*(x,-q). For m>0, zero Fenchel defect forces -w/m=D_p H(p); at m=0 the finite perspective domain forces w=0. All p,m,w are universal pointwise variables. The local revised Definition 2.4 is oriented distance, so its numbered citation is not the perspective definition in this copy.

Verdict: PASS

Both conjuncts match the note: finite zero defect characterizes the optimal flux, and the optimal perspective has its asserted real value. Finiteness is correctly inside the equivalence.

## Binder and hypothesis accounting

| Binder or hypothesis | Classification | Basis |
|---|---|---|
| E : Type* | ruled | plan.md section 14, functional analysis in real inner product spaces; proof below works without completeness. |
| [NormedAddCommGroup E] | typing | Underlying normed additive structure of the stated real inner product space. |
| [InnerProductSpace ℝ E] | ruled | plan.md section 14, the pairing required by the generalized statement. |
| H : E→ℝ | source | Finite-valued Hamiltonian; no infinite value in H. |
| m : ℝ | source | Density at a point. |
| hm : 0≤m | source | Nonnegative density including vacuum. |
| w : E | source | Flux. |
| p : E | source | Momentum. |
| hamiltonianLagrangian: H, v | source | Conjugate evaluated at the functional given by v. |
| conjugate: f, continuous functional, q in supremum | source | Supremum of pairing minus f over all q. |
| perspective: L, m, w | source | Positive-density formula and vacuum-domain convention. |
| implicit space/norm/module parameters of these definitions | typing | Structures inherited from the real inner product space; no project bundle fields. |
| hH_conv : ConvexOn ℝ univ H | source | Convexity supplying a global supporting hyperplane. |
| g : E | source | Vector representing the derivative at p. |
| hH_diff : HasFDerivAt H (innerSL ℝ g) p | ruled | plan.md section 14; local differentiability suffices for conjugate equality, proved below. |
| q in convexity/supporting inequalities | source | All points of E, not a restricted momentum set. |

## Source → note → Lean

Read `lean/MFG/Potential/Defect.lean:482`, the perspective/Lagrangian definitions in Spec, and the extended-real conjugate. Ekeland p.21 Proposition 5.1 gives exactly conjugate equality iff supporting functional. The GR local source lines 2109-2132 uses Fenchel equality to obtain w=-m DpH, including the vacuum domain convention. The paper's L_source(v)=H*(-v) and Lean's L(v)=H*(v) agree after the minus sign in the perspective. Its reference to Definition 2.4 is version-stale (the current TeX has oriented distance there), but the relevant flux calculation and vacuum convention are present.

The note's two numbered conclusions agree with the conjunction in Lean. In particular, `perspective < ⊤` is on the left of the iff along with zero defect, not discarded or silently assumed for the reverse implication. H is finite-valued everywhere; there is no missing properness premise. `HasFDerivAt`, not a bare `fderiv` value, identifies the derivative. The stated relaxation of global C1/superlinearity is explicit.

## Independent proof of the generalization

Convexity and differentiability at p imply H(q)≥H(p)+<g,q-p> for every q, so taking the supremum gives L(g)=<g,p>-H(p), attained at p. Therefore perspective(m,-mg)=m(<g,p>-H(p)) for m>0; at m=0 it is exactly zero. This proves the second conjunct, its finiteness, and the reverse implication.

Conversely m=0 plus finite perspective gives w=0. If m>0, put v=-w/m. Zero defect and genuine finite L(v) imply p maximizes q↦<v,q>-H(q). Its Fréchet derivative at p is zero, hence the functional <v-g,·> vanishes. Evaluating at v-g gives v=g, so w=-mg. This works in an arbitrary real inner product space without completeness, finite dimension, surjectivity of the Riesz map, strict convexity or global differentiability. It justifies the plan.md section 14 generalization.

## Definitions, junk values, satisfiability and scope

L is bounded below by -H(0), so it cannot be -∞. Positive-density perspective finiteness excludes +∞; at the optimal flux the explicit formula proves a finite value before converting with `.toReal`. Without the left finiteness conjunct, m=0,w≠0,p=0 would give a spurious zero because `.toReal ⊤=0`; the audited statement correctly rejects it. The only inverse m⁻¹ is evaluated in the positive branch. No integral or quotient representative is involved. Suprema do not choose a maximizer as data.

E=ℝ,H(q)=q²/2,p=g=1,m=1,w=-1 gives a nonvacuous equality instance; m=0,w=0 tests vacuum. No existential constants or witness dependence is hidden: g is supplied with a genuine derivative proof, and the conclusion is for every m,w. This is the pointwise characterization promised, not a replacement for integrated optimality or PDE existence. All standard support/duality/L1 compactness traps are inapplicable. The missing-challenge rationale naming the old definition location is stale.

## Mechanical warnings and scope

`python3 tools/mfg.py coherence` (without `--write`) reported 989 notes, 0 problems, five unrelated proved/open-task warnings and an aggregate 388 unnoted-upstream-declarations notice. It printed no target-specific warning or nullary-Prop warning for this statement. The relevant project definitions were read directly. No other audit or seeded fixture was read; no build, audit-recording command or Git mutation was run.
