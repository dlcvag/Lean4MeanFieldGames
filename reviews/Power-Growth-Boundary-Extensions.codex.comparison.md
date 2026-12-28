# Fidelity audit: Power-Growth-Boundary-Extensions

## Source premises recorded before reading the note or Lean

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, notation (lines 365–372), H1–H3 (380–415), monotonicity (421–429), power growth (458–465), exponents (488–493), and Section 3, equation `defAepsi` (924–934). The source was read from the main checkout's literature directory, which is absent from this worktree.

The spatial variable ranges over the unit flat torus; momentum is Euclidean and mass is strictly positive until the boundary extension is taken. H1 requires measurable H and, outside one null set in x, continuity of H and its momentum gradient in all (p,m) with m>0. Monotonicity quantifies a.e. x BEFORE both positive-mass pairs. Power growth has fixed C>0, alpha>1, beta>0 BEFORE a.e. x and all p,m>0, with H(x,0,m)<=-m^beta/C+C, |DpH|<=C(|p|^(alpha-1)+m^(beta-beta/alpha)+1), H>=|p|^alpha/C-C(m^beta+1). The exponents are b=beta+1, g=alpha*(beta+1)/beta and b'=b/(b-1). They are finite and strictly greater than one.

H2 uses the positive-mass right limit of H, possibly +infinity in general. Under monotonicity and power growth it is finite. Remark rmk:implied-a specifies J=m DpH for positive mass and J=0 at zero mass, with joint continuity on nonnegative mass outside a single null set.

Source identity checked against `paper_registry/FerreiraGomesUcer2025.toml`: SHA-256 `681a30839b410a8c270d2bc9432d93d8818253fc52ab70bdb92657c58b133293`. The bibliography key is present in `bibliography/mfgv10_nn.bib`; the key retains 2025 while its published bibliographic year is 2026.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | standing |
| H : Point d → Point d → ℝ → ℝ | source |
| DpH : Point d → Point d → ℝ → Point d | source |
| x : Point d | source |
| p : Point d | source |
| m : ℝ, positive and zero cases | source |
| m<0 branch, a total extension outside the source mass domain | typing |
| m' : ℝ with 0<m', in the supremum image | source |

## Source, note and Lean

The source's H2 allows an infinite boundary Hamiltonian, but the note expressly restricts its comparison to the finite simple-power-growth case and describes the unconditional total functions. `lean/MFG/Spec/Systems/PowerGrowth.lean:124` and `:132` implement the two displayed cases exactly. The positive-density image is always nonempty (use m'=1); real sSup is zero for an unbounded-above image.

Definition bodies: PASS. Carriers/types: PASS for the stated real-valued totalizations; they are not general extended-real H2/H3 definitions. Representative independence: PASS in the relevant sense of changing H or DpH outside a common spatial null set; there are no quotient binders, and no assertion of invariance under arbitrary changes on a joint (x,p,m)-null set. Characterization: PASS on the intended power-growth domain. Arbitrary choice: PASS with a documented limitation: the zero value for an unbounded supremum and the values at negative mass are conventions, not source limits; neither is used on the admissible a.e. set.

To verify that last point independently, monotonicity makes H(x,p,m) nonincreasing in m. Integrating the momentum derivative bound from 0 to p gives an upper bound uniform in 0<m<=1; for m>1 antitonicity bounds H by H(x,p,1). Thus the supremum is finite and is the right limit. Also m times the derivative-growth bound tends to zero, since beta-beta/alpha>0. These are the contents of `lean/MFG/Systems/PowerGrowthBoundary.lean:33`, `:55` and `:262`, with a.e. x before every p. Thus an arbitrary derivative field at m=0 never contaminates the flux.

A useful outside-domain stress test is H(x,p,m)=1/m for m>0: Hfin at zero is 0 while its source H2 limit is +infinity. The note explicitly excludes this interpretation by its power-growth qualification; this example is not a counterexample to its Statement. For H=norm(p)_2^2/2-m, the boundary value is norm(p)_2^2/2 and flux is zero, so the intended domain is inhabited. No integral or fderiv is evaluated by these definitions.

## Mechanical checks and scope

`mfg.py coherence` completed with 1401 notes and 0 problems. Its current export includes every requested declaration; the `disguised_theorems` check reports no parameter-free Prop warning for this note. The global notice about 350 upstream declarations without notes is an inventory notice, not a hypothesis of this statement. No challenge is assigned. This is a fidelity review of the current source and exported signatures, not a new build or a proof replay. No other system's comparison or seeded-test fixture was read.

Verdict: PASS

The stated scope agrees with the definitions and quantifiers inspected, with the explicit conventions and recorded setting choices discussed above.
