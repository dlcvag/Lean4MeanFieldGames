# Fidelity comparison: Pointwise-Hamiltonian-Flux-Fenchel-Defect-Nonnegativity

Auditor: codex. Date: 2026-11-29.

## Source premises (recorded before opening target Lean)

Source read before the target Lean: EkelandTemam1999.pdf, Ch. I, pp. 18,21-22 visually inspected, and GomesRicciardi2026/final_version.tex dual variational expressions. The conjugate is sup_q(<v,q>-H(q)), so H(p)+H*(v)>=<v,p> for every p,v without convexity of H. For m>0 multiply this by m and substitute v=-w/m. The closed perspective is zero at (0,0) and infinite at (0,w!=0); finiteness is necessary when converting to a real number. The paper additionally assumes finite-dimensional strictly convex differentiable superlinear H for its PDE results; these are not needed for this pointwise inequality. Ekeland Proposition 4.1 on p.18 is the biconjugate/regularization theorem, not the name of the elementary Fenchel inequality.

Verdict: PASS

The pointwise inequality is exactly Fenchel–Young with the stated flux sign and a genuine finite real perspective value; the general inner-product-space setting has an independent proof.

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
| hpersp : perspective L m w < ⊤ | source | Finite admissible perspective; bottom excluded by finite H, see below. |
| hamiltonianLagrangian: H, v | source | Conjugate evaluated at the functional given by v. |
| conjugate: f, continuous functional, q in supremum | source | Supremum of pairing minus f over all q. |
| perspective: L, m, w | source | Positive-density formula and vacuum-domain convention. |
| implicit space/norm/module parameters of these definitions | typing | Structures inherited from the real inner product space; no project bundle fields. |

## Source → note → Lean

Read `lean/MFG/Potential/Defect.lean:436`, `MFG/Spec/Potential/Basic.lean`, and `AnalysisBase/Spec/Convex/Basic.lean`. The real-valued H, m≥0, finiteness premise and scalar conclusion agree with the note. The source's Lagrangian convention is L_source(x,v)=H*(x,-v); Lean calls H*(v) its Lagrangian and puts the minus sign in perspective. Consequently m L_source(x,w/m)=m H*(-w/m), exactly the Lean integrand. There is no double sign flip.

The note's GR Definition 2.4/numbered-reference locator does not match the local revised TeX; the relevant checked places are lines 455-460 (H* and L), 499-503 (vacuum convention), and 2109-2132 (nonnegative gap and flux). Ekeland p.18 Proposition 4.1 is the biconjugate theorem; Fenchel's elementary inequality follows from the conjugate definition and is also explicitly used on p.21. These are citation repairs, not a different mathematical claim. The note expressly states its lack of convexity, differentiability and growth assumptions.

## Independent proof of the allowed generalization

For every v,p in any real inner product space, L(v)=sup_q(<v,q>-H(q))≥<v,p>-H(p); evaluation at q=0 also proves L(v)≥-H(0)>-∞. No dual-surjectivity/Riesz representation theorem is used: v merely induces a continuous functional. If m>0 and the perspective is <+∞, L(-w/m) is finite at both ends. Multiplying the supporting inequality by m gives mH(p)+mL(-w/m)+<w,p>≥0. If m=0 the finiteness premise forces w=0, so all terms are zero. This proves the exact statement under plan.md section 14 without finite dimension or completeness.

## Vacuity, definitions, dependencies and traps

The `.toReal` operation is genuine: a supremum of real values over the nonempty vector space cannot be -∞, and positive multiplication plus hpersp excludes +∞. The vacuum branch is explicit and avoids division by zero. There are no integrals or derivative fallbacks. A useful witness is H(q)=q²/2 in E=ℝ, m=1,p=1,w=-1; the gap is zero. Nonoptimal finite w give positive gaps. H=0 also gives admissible vacuum examples despite its non-superlinearity.

Definitions have the expected bodies and carriers: extended-real supremum over all q, not over an empty chosen domain; perspective with zero only at the vacuum pair and infinity at other nonpositive-density cases. Neither depends on representatives or arbitrary selected optimizers. No existential constants appear; the inequality holds for every input. This is precisely the named pointwise lemma, not the paper's full primal-dual existence theorem. Inner products supply a scalar result, so there is no vector-valued integration/completeness gap. The L∞ duality, support and L1 weak compactness traps do not apply. The note's explanation of missing challenges is stale after the definitions moved into Spec.

## Mechanical warnings and scope

`python3 tools/mfg.py coherence` (without `--write`) reported 989 notes, 0 problems, five unrelated proved/open-task warnings and an aggregate 388 unnoted-upstream-declarations notice. It printed no target-specific warning or nullary-Prop warning for this statement. The relevant project definitions were read directly. No other audit or seeded fixture was read; no build, audit-recording command or Git mutation was run.
