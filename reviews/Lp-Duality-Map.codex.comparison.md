# Fidelity audit: Lp-Duality-Map

## Source premises recorded before reading the note or Lean

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, notation (lines 365–372), H1–H3 (380–415), monotonicity (421–429), power growth (458–465), exponents (488–493), and Section 3, equation `defAepsi` (924–934). The source was read from the main checkout's literature directory, which is absent from this worktree.

The spatial variable ranges over the unit flat torus; momentum is Euclidean and mass is strictly positive until the boundary extension is taken. H1 requires measurable H and, outside one null set in x, continuity of H and its momentum gradient in all (p,m) with m>0. Monotonicity quantifies a.e. x BEFORE both positive-mass pairs. Power growth has fixed C>0, alpha>1, beta>0 BEFORE a.e. x and all p,m>0, with H(x,0,m)<=-m^beta/C+C, |DpH|<=C(|p|^(alpha-1)+m^(beta-beta/alpha)+1), H>=|p|^alpha/C-C(m^beta+1). The exponents are b=beta+1, g=alpha*(beta+1)/beta and b'=b/(b-1). They are finite and strictly greater than one.

The scalar regularization in defAepsi is |u|^(g-2)u paired against a test function. For finite 1<p<infinity the corresponding scalar power maps Lp into Lp-conjugate. This is an auxiliary construction, not a claim that the full dual of Linfinity is L1.

Source identity checked against `paper_registry/FerreiraGomesUcer2025.toml`: SHA-256 `681a30839b410a8c270d2bc9432d93d8818253fc52ab70bdb92657c58b133293`. The bibliography key is present in `bibliography/mfgv10_nn.bib`; the key retains 2025 while its published bibliographic year is 2026.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| α : Type* | ruled (plan.md section 14, reusable functional-analysis and measure settings; proof sketch below) |
| [MeasurableSpace α] | typing |
| μ : Measure α | ruled (plan.md section 14, reusable functional-analysis and measure settings; proof sketch below) |
| p : ℝ | standing |
| hp : 1 < p | standing |
| f : Lp ℝ (ofReal p) μ | standing |
| [Fact (1 ≤ ofReal p)] in dualityMap, implied by hp | typing |
| g : Lp ℝ (ofReal p) μ, the functional argument | standing |

## Source, note and Lean

The note has `sources: []`: its main object is a standard definition, not a purported quotation of the paper. The source premises above explain the use in `defAepsi`; the note correctly says this is the p-power duality map, not the normalized Banach-space duality map. `lean/AnalysisBase/Spec/Lp/DualityMap.lean:34` and `:47` have exactly the scalar exponent, domain and target described. The helper theorem has no normed-space instance requirement beyond its Lp carrier; the definition's additional Fact is implied by p>1.

Independent proof sketch for arbitrary measures: set q=p/(p-1). The scalar map T(t)=abs(t)^(p-2)t is continuous for p>1, including at zero, and abs(T(t))=abs(t)^(p-1). Thus abs(T(f))^q=abs(f)^p and T(f) is strongly measurable a.e. and in Lq. Holder gives integral abs(T(f)g) <= ||f||_p^(p-1)||g||_p. No finite-measure or sigma-finite hypothesis enters. This serves both general Lp theory and the normalized torus. The helper proof uses precisely this growth identity via the Nemytskii result.

Definition body: PASS, Hölder pairing with the Lq class of T(f). Carrier/type: PASS, a real continuous linear functional, not a claimed identification of the whole dual. Representative independence: PASS, a.e. changes to f or g preserve T(f), products and integrals. Characterization: PASS, the pairing fixes the functional on every g and hence uniquely. Arbitrary choice: PASS, toLp and representative choices disappear in the integral.

The helper has no existential constant; the effective bound is the explicit ||f||^(p-1). Zero f is an inhabitant on every measure. At 1<p<2 the scalar negative power at zero is harmless because the product is zero and its continuous extension is zero. No nonintegrable integral is used. The finite p>1 range is the differentiable power-regularization regime; at p=1 the energy is nonsmooth and at infinity this formula does not give the dual. There is no vector-duality claim, weak L1 compactness claim, or compact-support density claim.

## Mechanical checks and scope

`mfg.py coherence` completed with 1401 notes and 0 problems. Its current export includes every requested declaration; the `disguised_theorems` check reports no parameter-free Prop warning for this note. The global notice about 350 upstream declarations without notes is an inventory notice, not a hypothesis of this statement. No challenge is assigned. This is a fidelity review of the current source and exported signatures, not a new build or a proof replay. No other system's comparison or seeded-test fixture was read.

Verdict: PASS

The stated scope agrees with the definitions and quantifiers inspected, with the explicit conventions and recorded setting choices discussed above.
