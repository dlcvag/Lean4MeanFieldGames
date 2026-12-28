# Fidelity comparison: Elliptic-Interior-W2p-Estimate-Modulus

Auditor: codex. Date: 2026-12-12.

## Source premises and quantifiers

Source reconstructed before opening the target Lean or challenge: `literature/books/foundations/GilbargTrudinger2001.pdf`, Theorem 9.11, printed pp. 235–236 (PDF pp. 247–248), with the strong-solution convention of §9, p. 219. For every open Ω in R^n, 1<p<∞, positive ellipticity and coefficient bounds λ,Λ, continuous leading coefficients a^{ij}, bounded measurable b^i,c, and f∈L^p(Ω), every u∈W^{2,p}_loc(Ω)∩L^p(Ω) solving a^{ij}D_ij u+b^iD_i u+cu=f almost everywhere satisfies the interior W^{2,p} bound on each Ω′ compactly contained in Ω. The constant depends only on n,p,λ,Λ,Ω′,Ω and moduli of continuity of a, not on u or f or any further feature of the coefficients. No boundary condition, sign of c, global W^{2,p} assumption, or n≥3 restriction is printed in Theorem 9.11. The source uses component bounds; a vector norm bound changes dimensional constants only.

## Comparison and verdict

Verdict: PASS

This passes as the explicitly disclosed restricted, uniform-modulus version, under `plan.md` §7, “Restricted statements and project lemmas”; it does not establish the whole of GT Theorem 9.11. The Statement names both n≥3 and global W^{2,p} membership, and Fidelity explicitly contrasts these with the source's dimensions and local Sobolev hypothesis. The citation `GilTru` agrees with `bibliography/mfgv10_nn.bib`. I inspected the printed theorem and the following page, including its constant-dependence sentence.

The handwritten Statement agrees with `lean/PDEBase/Elliptic/W2pContinuousCoefficients.lean:1306` and `Challenges/PDEBase/Elliptic/W2pContinuousCoefficients.lean:33`. In particular, `hmod` really uses `Ioi 0`, not `Ici 0`. The generated signature in the note still says `Ici 0`: this is stale generated documentation, not the current declaration. It must be refreshed by the record/export workflow; I have not edited it. This pass concerns the current declaration and the note's mathematical Statement, not certification of that obsolete generated listing.

## Binder and hypothesis table

Anonymous arrows are named by their mathematical content. Quantifiers inside them are expanded below. There is no project-defined hypothesis structure hiding additional assumptions.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, Euclidean dimension | source |
| `p : ℝ≥0∞`, exponent | source |
| `[Fact (1 ≤ p)]`, including its `out` proof, implied by `hp` | typing |
| `hn : 3 ≤ n` | ruled (plan.md section 7, Restricted statements and project lemmas; dimension restriction disclosed) |
| `hp : 1 < p` | source |
| `hp_top : p ≠ ⊤` | source |
| `Omega`, open outer domain | source |
| `Omega'`, open inner domain | source |
| `Opens.carrier` for each domain | source |
| `Opens.isOpen` for each domain | source |
| `hK`, compact closure of inner domain | source |
| `hsub`, closure contained in outer domain | source |
| `lam`, lower ellipticity parameter | source |
| `Lam`, leading coefficient bound | source |
| `Mb`, separate vector drift bound | ruled (plan.md section 14, concrete Euclidean generalization; norm equivalence below) |
| `Mc`, separate zeroth-order bound | ruled (plan.md section 14, concrete Euclidean generalization; combining bounds below) |
| `hlam : 0 < lam` | source |
| `hLam : 0 ≤ Lam` | source |
| `hMb : 0 ≤ Mb` | source |
| `hMc : 0 ≤ Mc` | source |
| `modCont : ℝ → ℝ`, prescribed common modulus | source |
| `hmod`, punctured right limit zero | ruled (docs/SPEC_CHANGES.md, 12 December 2026, five PDEBase challenges) |
| existential `C : ℝ` | source |
| `0 ≤ C` | source |
| universal `a`, matrix-valued coefficients, without symmetry | ruled (plan.md section 14, concrete Euclidean generalization; symmetrization below) |
| universal `b`, vector-valued drift | source |
| universal `c`, scalar coefficient | source |
| a.e. strong measurability of `a` | ruled (plan.md section 14, local modulus generalization; freezing argument below) |
| a.e. strong measurability of `b` | source |
| a.e. strong measurability of `c` | source |
| quadratic-form ellipticity hypothesis | source |
| its `x` and `x ∈ Omega` | source |
| its `ξ : EuclideanSpace ℝ (Fin n)` | source |
| component upper-bound hypothesis for `a` | source |
| its `x` and domain membership | source |
| its `i : Fin n` | source |
| its `j : Fin n` | source |
| two-point modulus inequality, anchored at closure of inner domain | ruled (plan.md section 14, local modulus generalization; proof below) |
| its `x` and `x ∈ closure Omega'` | source |
| its `y` and `y ∈ Omega` | source |
| its coefficient index `i` | source |
| its coefficient index `j` | source |
| a.e. bound on `‖b‖`, including restricted-measure variable `x` | source |
| a.e. bound on `abs c`, including restricted-measure variable `x` | source |
| `u : Wkp volume Omega p 2` | ruled (plan.md section 7, Restricted statements and project lemmas; global Sobolev restriction disclosed) |
| bundled value component of `u`, in L^p | source |
| bundled first weak derivative, in L^p | source |
| first weak-derivative integration-by-parts condition | source |
| bundled second weak derivative, in L^p | ruled (plan.md section 7, disclosed global Sobolev restriction) |
| second weak-derivative integration-by-parts condition | source |
| `f : Lp ℝ p (volume.restrict Omega)` | source |
| a.e. PDE equality, including restricted-measure variable `x` | source |
| summation indices `i`, `j` in the PDE | source |
| concrete space, measure, order `2`, and real scalar parameters of the `Wkp` abbreviation | standing |
| finite-dimensional, inner-product, Borel and Haar instances of that abbreviation | typing |
| `wkp_restrictL` inclusion proof `subset_closure.trans hsub` | typing |

## Definitions, constant dependence, and independent checks

Definition bodies: PASS. `AnalysisBase.Sobolev.Wkp` is precisely the abbreviation to `TauCeti.Wkp` in `lean/AnalysisBase/Interface/Sobolev/WholeSpace.lean:92`; `wkp_restrictL` at `lean/AnalysisBase/Interface/Sobolev/Interpolation.lean:62` is the genuine continuous restriction map. I followed the upstream `Wkp/Basic.lean`, `W1p/Basic.lean` and `GraphStep.lean`: order two contains a value-gradient L^p jet and an L^p weak derivative of the gradient, with distributional test identities. It does not mean completion of compactly supported functions or zero trace. The internal `SobolevStage` carries `Space`, its normed-group, normed-space and completeness instances, and `iteratedGradientL`; these are constructed data, not extra caller-supplied hypotheses. The first stage is W1p and the next stage is its weak-derivative graph.

Carrier/type: PASS. The scalar functions and Euclidean derivative fields have the right types. The upstream graph norm is equivalent, in this fixed dimension and order, to the usual W^{2,p} norm; it need not be literally GT's chosen sum norm. Representative independence: PASS. Value and derivative components are L^p equivalence classes; the equation is a.e. and all norms and restriction descend to those classes. Characterization: PASS, because the graph membership imposes the weak integration-by-parts identity, not merely existence of some unrelated vector field. Arbitrary choice: PASS. L^p representatives may be chosen, but changing them on null sets changes neither equation nor estimate; no zero fallback derivative is used.

Independent proof sketch for the declared generalizations: symmetrizing a leaves both ξᵀaξ and its contraction with the weak Hessian unchanged, since distributional mixed derivatives commute. Separate bounds combine into a single bound, and component and Euclidean drift bounds differ by at most a dimension factor. Choose a radius solely from the common modulus, the ellipticity threshold, and the distance of the compact inner closure to the outer complement. At each center in that closure, the modulus controls a(y)−a(center) throughout the small ball, even if a is only measurable elsewhere. Freeze the coefficients there, apply the small-oscillation Calderón–Zygmund estimate to cutoffs, cover the compact set finitely, and absorb first derivatives by the epsilon interpolation estimate on nested domains. Thus no continuity away from the relevant collar is needed. The centers, radius and cutoff bounds can all be fixed before a,b,c,u,f.

The existential C occurs before all coefficients and solutions. It may depend only on n,p,λ,Λ,Mb,Mc,ω and the two domains, exactly as the note says. There is no dependence on ‖u‖_{W^{2,p}(Omega)} in the right side. This is a substantive interior estimate, not the tautology that a restriction has bounded norm.

Vacuity: take concentric balls, a=I, λ=Λ=1, b=c=0, Mb=Mc=0, ω=0, and a nonzero smooth compactly supported u with f=Δu. All assumptions hold and the estimate is nontrivial. The punctured-limit repair also admits ω(0)=1 and ω(r)=0 for r>0 with a=I; this distinguishes the current theorem from the stale generated block. Negative ω(0) gives an empty coefficient class on a nonempty inner domain, but the theorem does not rely on that case. Empty domains produce harmless trivial instances.

Junk values: no classical `fderiv` of an arbitrary representative occurs. L^p membership ensures finite norms, and p>1, p≠∞ are genuine nonendpoint assumptions. Known traps: no compact-support-as-boundary-condition shortcut, no L∞ duality identification, no weak compactness claim from L¹ bounds, and no arbitrary vector target lacking its required structure.

Mechanical check: I applied `tools/coherence.py`'s `disguised_theorems` detector read-only to the existing export and these notes. It reports no warning for this target. Its project closure consists of the theorem, `Wkp` and `wkp_restrictL`; current source inspection confirms no added fixed proposition. I did not run full `coherence`, which can rebuild/write exports, or run a kernel replay. This is a fidelity audit, not a fresh compilation claim.

Validation: `mfg.py audit-form` accepts this comparison. No other system's comparison was read, no expected-verdict fixture was opened, and no audit record was written.
