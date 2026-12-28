# Fidelity comparison: Duality-Normal-Solvable-Iff-Stable

Auditor: codex. Date: 2026-11-24.

## Premises reconstructed before reading the note statement or Lean

Citation metadata identifies Ekeland and Temam, Convex Analysis and Variational
Problems (SIAM 1999), chapter III, section 2, Corollary 2.1, printed p. 52.
I rendered and visually read `literature/books/foundations/EkelandTemam1999.pdf`,
PDF pages 61-67 (printed pp. 46-52), before opening the note statement or Lean.
The standing setting consists of real Hausdorff topological vector spaces
V,V* and Y,Y*, each pair in separating duality, with compatible dual topologies.
The perturbation Phi: V x Y -> extended reals is proper, convex, and lower
semicontinuous: hypothesis (2.1), Phi in Gamma_0(V x Y). Its value function is
h(p)=inf_u Phi(u,p); primal P minimizes Phi(u,0); dual P* maximizes
-Phi*(0,p*). These are universally quantified data, not supplied optimizer
or stability assumptions. Normality means h(0) is finite and h is lower
semicontinuous at zero. Stability means h(0) is finite and h has a subgradient
at zero. Dual normality/stability are these definitions for the dual problem,
whose perturbations use Phi*(u*,p*). A solution is an attaining point.
Corollary 2.1 states equivalence of (i) P and P* normal and both admitting
solutions; (ii) P and P* stable; (iii) P stable and admitting a solution.
Proposition 2.1 identifies primal/dual normality with finite zero duality gap,
and Proposition 2.2 identifies stability with normality and dual attainment.
The conclusion's optimizers/subgradients may depend on Phi and the paired
spaces, and no universal numerical constant is claimed.

## Source against note; note against Lean

Verdict: PASS

The note names real normed spaces in its Statement and explicitly contrasts
the source's separating-duality convention with its concrete normed-space
encoding in Fidelity. In this setting the claimed equivalences match
Corollary III.2.1. In particular dual stability is not unrestricted
nonemptiness of the subdifferential in V**: its witness must be the canonical
image of some u in V. Dual normality uses the weak-star topology sigma(V*,V),
not the norm topology of V*. These are essential distinctions in a
nonreflexive space, and the Lean keeps both. No completeness or reflexivity
has been silently assumed. The result is the stated normed-space instance,
not an assertion that arbitrary dual-pair topologies have been formalized.

The note, production theorem and challenge have the same h and k, signs,
properness, convexity, lower semicontinuity, two equivalences, and all four
normality/attainment conditions in (i). The plain-language stability clauses
use the project's linked subdifferential, which requires finiteness at the
base point; this is also made explicit in Fidelity. Local `let` propositions
merely name the alternatives in the conclusion and are not assumed fixed
claims. The production proof establishes implications rather than receiving
these alternatives as hypotheses.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe levels for `V` and `Y` | typing | Permit separate universe levels; no mathematical restriction. |
| `V : Type` | source | Primal real vector space. |
| `Y : Type` | source | Perturbation real vector space. |
| `[NormedAddCommGroup V]` | ruled | Normed functional-analysis setting of plan.md section 14; Statement and Fidelity identify this source instance; proof below works without completeness. |
| `[NormedSpace Real V]` | ruled | Real normed setting of plan.md section 14, using the continuous dual and the source-compatible weak-star dual topology. |
| `[NormedAddCommGroup Y]` | ruled | Same plan.md section 14 normed-space setting and source instance. |
| `[NormedSpace Real Y]` | ruled | Same plan.md section 14 real normed-space setting. |
| `Phi : V x Y -> EReal` | source | Universally quantified extended-real perturbation function. |
| `hPhi : IsProper Phi` | source | Source hypothesis (2.1), expanded in the next two rows. |
| `hPhi.1 : forall z, Phi z != bottom` | source | Proper functions never take minus infinity. |
| `z : V x Y` in `hPhi.1` | typing | Every argument of the properness condition. |
| `hPhi.2 : exists z, Phi z != top` | source | Proper functions are finite somewhere. |
| Witness `z : V x Y` in `hPhi.2` | source | A point in the nonempty effective domain; it may depend on Phi. |
| `hPhi_c : ConvexOn Real {z : Phi z < top} Phi.toReal` | source | Convexity in hypothesis (2.1). |
| Convexity of the effective domain, the first `ConvexOn` conjunct | source | Part of extended-real convexity, not a missing hypothesis. |
| Jensen inequality on the effective domain, the second `ConvexOn` conjunct | source | Convexity of the finite values. |
| `hPhi_l : LowerSemicontinuous Phi` | source | Lower semicontinuity in hypothesis (2.1). |
| `h := fun p => inf_u Phi(u,p)` | source | Equation III.(2.2), the primal value function. |
| `p : Y` in h | source | Every perturbation, not only zero. |
| `u : V` under the infimum in h | source | All primal competitors. |
| `k := fun ustar => inf_pstar conjugate Phi (ustar.coprod pstar)` | source | Dual perturbation value, with the sign converted to minimization. |
| `ustar : StrongDual Real V` in k | source | Every dual perturbation. |
| `pstar : StrongDual Real Y` under the infimum in k | source | Every dual competitor. |
| `z : V x Y` under the supremum in `conjugate` | source | All competitors in the Fenchel-conjugate definition. |
| `P_normal` | source | Source primal normality, the following three clauses. |
| `h 0 != bottom` | source | Finiteness of primal value from below. |
| `h 0 != top` | source | Finiteness of primal value from above. |
| `LowerSemicontinuousAt h 0` | source | Source lower semicontinuity at zero. |
| `Pstar_normal` | source | Source dual normality, the following three clauses. |
| `k 0 != bottom` | source | Finiteness of the dual value from below. |
| `k 0 != top` | source | Finiteness of the dual value from above. |
| `LowerSemicontinuousAt (fun w : WeakDual Real V => k w.toStrongDual) 0` | source | The topology paired with V, as required by source separating duality. |
| `w : WeakDual Real V` | typing | Presents the same functional with its correct weak-star topology. |
| `P_solvable := exists ubar, Phi(ubar,0)=h 0` | source | Primal attainment. |
| `ubar : V` | source | Source primal minimizer witness. |
| `Pstar_solvable := exists pstarbar, -Phi*(0,pstarbar)=-k 0` | source | Dual attainment with the correct maximization sign. |
| `pstarbar : StrongDual Real Y` | source | Source dual maximizer witness. |
| `P_stable := (subdifferential h 0).Nonempty` | source | Source stability at zero. |
| Supporting functional in `subdifferential h 0` | source | Witness in Y*, as in the source. |
| `h 0 != bottom` inside this subdifferential | source | Source stability requires a finite value. |
| `h 0 != top` inside this subdifferential | source | Same finite-value requirement. |
| `forall y, h 0 + pstar(y-0) <= h y` inside this subdifferential | source | Global supporting-functional inequality. |
| `y : Y` inside the support inequality | source | Every perturbation. |
| `Pstar_stable := exists u, inclusionInDoubleDual u in subdifferential k 0` | source | Dual stability in the pairing (V*,V), not the unrestricted norm bidual. |
| `u : V` in dual stability | source | A primal-space supporting witness, allowed to depend on Phi. |
| `k 0 != bottom` inside the dual subdifferential | source | Finite dual base value. |
| `k 0 != top` inside the dual subdifferential | source | Finite dual base value. |
| `forall vstar, k 0 + vstar(u) <= k vstar` inside the dual subdifferential | source | Supporting inequality for evaluation by u. |
| `vstar : StrongDual Real V` inside that inequality | source | Every dual perturbation. |

`IsProper` and `subdifferential` are project predicates, not opaque bundles;
all their conjuncts and witness/argument quantifiers have been expanded.
`conjugate` is the literal supremum of the real continuous pairing minus
Phi, and `coprod` evaluates to ustar(u)+pstar(p). There is no other
project-defined structure in this statement.

## Independent proof and allowed dependencies

For real normed V,Y, let h(p)=inf_u Phi(u,p) and
k(v*)=inf_p* Phi*(v*,p*). Convexity of Phi implies convexity of h. A support
p* of h at zero, with h(0) finite, satisfies
h(p)>=h(0)+p*(p). Taking the supremum in p gives
Phi*(0,p*)=h*(p*)=-h(0), so p* is a dual optimizer and the gap is zero.
The supporting affine function gives lower semicontinuity of h at zero.
For each u with Phi(u,0) finite, the Fenchel inequality gives
k(v*)>=v*(u)-Phi(u,0). Taking the supremum in u gives a weak-star lower
semicontinuous lower bound agreeing with k at zero when the gap is zero;
hence dual normality follows too. This uses only real normed-space
separation and no reflexivity or completeness.

Fenchel–Moreau for the proper convex lower-semicontinuous Phi gives
k*(J_V u)=Phi(u,0), where the pairing is evaluation by u. Therefore
J_V u belongs to partial k(0) exactly when k(0) is finite and
Phi(u,0)=-k(0). Under primal stability the gap is zero, so this is exactly
primal attainment. Conversely, primal normality gives finite zero gap by
separating the convex epigraph at zero, and any dual optimizer p* satisfies
h*(p*)=-h(0), hence is a subgradient of h at zero. Combining these
observations proves (i)<->(ii) and (ii)<->(iii), including the
nonreflexive normed setting claimed by the note. This is the author's
source proof specialized to the explicitly selected topology, independently
checked here rather than taken from the Lean hypotheses.

Every optimizer and supporting witness may depend on Phi and V,Y. Neither
equivalence requires a single witness uniformly over different perturbation
functions. The definitions of h,k quantify their competitors internally;
no witness may replace an infimum over all competitors. No constant with
restricted dimension/exponent dependence is asserted.

## Vacuity, definitions, junk values, and known traps

For V=Y=R and Phi(u,p)=u^2+p^2, h(p)=p^2, k(v*)=(v*)^2/4,
and all normality, attainment, and stability properties hold with zero
optimizers/supporting functionals. This verifies a nonempty, nontrivial
instance; the assumptions do not force an empty class.

The effective-domain restriction in `hPhi_c` is essential: together with
properness it ensures every `.toReal` used there is a genuine finite real
value, so no zero fallback is used. The conjugate subtracts Phi from a
finite real pairing; there is no indeterminate infinity-minus-infinity
term. Infima can in principle be infinite, but each normality condition
and each subdifferential requires BOTH finite-value exclusions. Solvability
alone may be a vacuous equality at infinity, but it never suffices for any
alternative in the theorem: it is conjoined with normality or stability.
No integrals, fderiv or divisions occur.

The predicate bodies characterize properness, supports at finite points,
and the full Fenchel conjugate, rather than merely postulating compatible
numbers. Carriers are actual continuous duals and the chosen weak-star
presentation is explicit. There are no quotient-representative ambiguities,
arbitrary `Classical.choose` witnesses or fallback definitions in the
statement. Canonical bidual inclusion is an actual evaluation functional,
not an assertion of surjectivity. In particular the theorem does not
identify an L-infinity dual with L1. The target is the full claimed
three-condition equivalence in its stated setting, not a weaker
saddle-point implication. Its hypotheses have standard mathematical
readings. The compact-support, vector-target and L1 weak compactness traps
do not apply.

## Mechanical warnings and verification boundary

The root auditor ran `python3 tools/mfg.py coherence` read-only. It reported
no warning for this target or its closure, including no nullary-Prop
warning. The local Prop-valued lets above are fully determined by Phi and
are parts of the conclusion, not hypothesized unproved theorems. Coherence
exited 1 because the generated book and status editions are stale; three
task-status warnings concern other GPSM notes and the upstream-note count
is global. I used direct source/specification/challenge inspection and
existing exported evidence, not a new Lean build. I read no other auditor's
comparison and no fixture, and recorded no audit or approval.
