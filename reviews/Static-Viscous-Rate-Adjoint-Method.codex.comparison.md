# Fidelity comparison: Static-Viscous-Rate-Adjoint-Method

## Source premises (recorded before opening the note or Lean)

Source: `literature/books/Tran2021/chapter1-HJ.tex:2243–2272,2372–2404`, theorem `Rate of convergence for static problem new`. Fix Euclidean dimension n. H(x,p) is smooth, bounded uniformly continuous on each momentum slab, has |D_x H| ≤ C(1+|p|) for one positive C and all x,p, and H(x,p)/|p| tends uniformly in x to infinity. For every ε in (0,1), uε is the unique smooth bounded solution of uε+H(x,Duε)=εΔuε; u is the bounded Lipschitz viscosity solution of u+H(x,Du)=0. There exists a positive constant independent of ε and x such that |uε(x)−u(x)|≤C√ε. The bound may depend on H and dimension. No convexity, adjoint measure, derivative in ε, or rate certificate is an input.

## Comparison and verdict

Verdict: PASS

The source’s assumptions and rate are preserved in `Challenges/PDEBase/HamiltonJacobi/StaticViscousRateAdjointMethod.lean:42`. The note explicitly explains that existence is not part of this target: it quantifies over the source’s solutions rather than constructing them. Boundedness and bounded gradient describe the source’s Bernstein solution class (`chapter1-HJ.tex:2267`); they do not ask for an adjoint estimate or the desired rate as input. The constant comes before ε, w, u and x, so it cannot depend on their arbitrarily supplied bounds G and K. Dependence on H, n and the given Cx is permitted.

The apparently absent `0 ≤ Cx` follows by testing `hH_x` at x=p=0. A nonnegative output C is equivalent to the source’s positive constant by increasing C. The quantified superlinearity is equivalent to the ratio limit: enlarge R to at least 1 before division. Every positive R is used for slab boundedness/continuity, so an empty negative-radius ball cannot discharge these assumptions. Lean additionally includes n=0 while the prose says n≥1; in that harmless singleton case both equations force w=u=−H(0,0) and the rate holds with C=0. This adds no missing positive-dimensional restriction.

Definitions: body PASS, carrier PASS, representative independence PASS, characterization PASS, arbitrary-choice check PASS. `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:49,60,73,86,98` uses the actual super/subdifferential inequalities, with the correct signs. On the open domain `univ` these are the source’s tests; Lipschitz continuity supplies the continuity kept outside the predicate. All derivatives in the statement are of smooth functions. No junk `fderiv`, Laplacian, integral or division occurs, and √ε has ε>0. Global Lipschitz u is automatically bounded here: at almost every differentiability point the PDE gives u=−H(x,Du), and slab boundedness bounds H uniformly for the bounded gradient Du; continuity extends the bound to all points. Thus the missing explicit boundedness of u introduces no spurious unbounded solution.

Nonvacuity: H(x,p)=‖p‖², Cx=0 and w=u=0 meet every hypothesis, for every ε∈(0,1). For general H, superlinearity and the spatial derivative estimate give the Bernstein coercivity needed for the source’s solution class: ½H²+DₓH·p tends uniformly to infinity because H² dominates O(‖p‖²). The target asks for the full uniform square-root rate, not an intermediate adjoint lemma. The theorem does not encode which proof method is used, appropriately. The compact-support, L∞ duality, vector-target and L¹ weak-compactness traps are not involved.

## Binder inventory

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, Euclidean space and its inner product | standing |
| `H : ℝⁿ → ℝⁿ → ℝ` | source |
| `Cx : ℝ` | source |
| `hH_smooth` | source |
| `hH_bdd`: every `R > 0`, bounded image on the momentum slab | source |
| `hH_uc`: every `R > 0`, uniform continuity on that slab | source |
| `hH_x`: every `x,p`, spatial derivative bound | source |
| `hH_super`: every real `M`, some real `R`, all `x,p` with `R ≤ ‖p‖` | source |
| Output `C : ℝ` and `0 ≤ C` | source |
| `ε : ℝ` | source |
| `0 < ε` | source |
| `ε < 1` | source |
| `w : ℝⁿ → ℝ` | source |
| `u : ℝⁿ → ℝ` | source |
| `ContDiff ℝ ∞ w` | source |
| Bounded range of `w` | standing |
| Witness `G : ℝ` and the bound on every `gradient w x` | standing |
| Classical viscous equation at every `x` | source |
| Witness `K : ℝ≥0` and `LipschitzWith K u` | source |
| `IsStaticViscositySolution univ (fun x r p => r + H x p) u` | source |
| Its subsolution component: every `x`, every Fréchet supergradient `p`, `u x + H x p ≤ 0` | source |
| Its supersolution component: every `x`, every Fréchet subgradient `p`, `0 ≤ u x + H x p` | source |
| Fréchet test definition: every positive error, eventual first-order bound near `x` | source |
| `Set.univ` domain; membership proof in it | typing |
| Conclusion point `x : ℝⁿ` | source |


## Mechanical checks and scope

`mfg.py coherence` printed no argument-free `Prop` warning for this target or its definition closure. It reported two unrelated failures: the built book edition and built status edition are out of date, plus an informational count of 376 undocumented upstream declarations. No generated file was rewritten. These targets occur only in their challenge files, with `sorry`; the solution modules named in the challenge comments do not yet exist. This is a statement-fidelity audit, not proof or build certification. No other system’s comparison was read. Validation: `mfg.py audit-form` accepted all seven requested comparisons (exit 0).
