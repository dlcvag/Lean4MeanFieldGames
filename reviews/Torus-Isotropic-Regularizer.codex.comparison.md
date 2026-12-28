# Fidelity audit: Torus-Isotropic-Regularizer

## Source premises recorded before reading the note or Lean

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, notation (lines 365–372), H1–H3 (380–415), monotonicity (421–429), power growth (458–465), exponents (488–493), and Section 3, equation `defAepsi` (924–934). The source was read from the main checkout's literature directory, which is absent from this worktree.

The spatial variable ranges over the unit flat torus; momentum is Euclidean and mass is strictly positive until the boundary extension is taken. H1 requires measurable H and, outside one null set in x, continuity of H and its momentum gradient in all (p,m) with m>0. Monotonicity quantifies a.e. x BEFORE both positive-mass pairs. Power growth has fixed C>0, alpha>1, beta>0 BEFORE a.e. x and all p,m>0, with H(x,0,m)<=-m^beta/C+C, |DpH|<=C(|p|^(alpha-1)+m^(beta-beta/alpha)+1), H>=|p|^alpha/C-C(m^beta+1). The exponents are b=beta+1, g=alpha*(beta+1)/beta and b'=b/(b-1). They are finite and strictly greater than one.

For any u,v in W1g the regularizer pairs as integral |Du|^(g-2) Du dot Dv plus integral |u|^(g-2)uv. The vector power uses the Euclidean norm; coordinatewise scalar powers would give a different operator. Holder makes each integral meaningful.

Source identity checked against `paper_registry/FerreiraGomesUcer2025.toml`: SHA-256 `681a30839b410a8c270d2bc9432d93d8818253fc52ab70bdb92657c58b133293`. The bibliography key is present in `bibliography/mfgv10_nn.bib`; the key retains 2025 while its published bibliographic year is 2026.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | standing |
| p : ℝ in isoFluxCoord (total formula for all real p) | typing |
| p : ℝ in other declarations | ruled (plan.md section 14, reusable functional-analysis and measure settings; proof sketch below) |
| hp : 1 < p in continuity, bounds, integrability and regularizer declarations | ruled (plan.md section 14, reusable functional-analysis and measure settings; proof sketch below) |
| [Fact (1 ≤ ofReal p)] where present, implied by hp | typing |
| α : Type* in isoPairing | ruled (plan.md section 14, reusable functional-analysis and measure settings; proof sketch below) |
| [MeasurableSpace α] in isoPairing | typing |
| μ : Measure α in isoPairing | ruled (plan.md section 14, reusable functional-analysis and measure settings; proof sketch below) |
| h : Lq μ in isoPairing | standing |
| i : Fin d in flux definitions and lemmas | typing |
| w : EuclideanSpace ℝ (Fin d) in coordinate bounds | standing |
| u : W1p d (ofReal p) | source |
| v : W1p d (ofReal p), functional argument | source |
| W1p underlying value class in Lp | standing |
| W1p underlying coordinate-gradient classes in Lp, one per i : Fin d | standing |
| W1p membership in weakGradientGraph: integration by parts for every coordinate and smooth periodic test | standing |
| SmoothPeriodic.toFun: scalar Euclidean test function | standing |
| SmoothPeriodic.smooth: ContDiff ℝ ∞ toFun | standing |
| SmoothPeriodic.periodic: invariance under integer lattice shifts | standing |
| i : Fin d in weak-gradient tests | standing |
| φ : SmoothPeriodic d in weak-gradient tests | standing |

## Source, note and Lean

The source citation `defAepsi` is correct; lines 930–931 contain the complete last term. `lean/AnalysisBase/Spec/Sobolev/TorusRegularizerIso.lean:45` defines isoPairing, `:57` isoFluxCoord, `:93` isoFlux, and `:103` regularizerIso. The latter sums coordinate Hölder pairings of the Euclidean radial flux, not separate scalar powers of the derivatives. This distinction matters, for example at p=4 and vector (1,1): the isotropic flux is (2,2), while coordinatewise powers give (1,1).

Definition bodies: PASS for all four; isoPairing is integration against h, isoFluxCoord is the projection of the Euclidean power map, isoFlux is its Lq class, and regularizerIso is the sum of the value and gradient pullbacks. Carriers/types: PASS, the final output is in the continuous dual of W1p. Representative independence: PASS, all gradient coordinates change only on a finite union of null sets; radial flux and its Hölder pairings preserve a.e. equality. Characterization: PASS, the finite coordinate sum equals the Euclidean dot product in the paper. Arbitrary choice: PASS, toLp representatives do not affect the resulting functional. isoFluxCoord itself accepts all p, but its continuity and growth lemmas require p>1.

Independent proof sketch and constants: for p>1, norm(powerMap p w)=norm(w)^(p-1), hence each coordinate has absolute value at most that norm (constant exactly 1). Since p/q=p-1, the growth lemma's `0 + 1 * norm(w)^(p/q)` is the same estimate. The radial map is continuous, including zero. Since Du is in vector Lp, raising the bound to q gives an integrable majorant norm(Du)^p. Holder then makes each flux-times-derivative product integrable and a bounded linear functional of v. This proves all four helper claims, for every p>1, without constants depending on u or a representative. The measure-general isoPairing needs no finite measure. This generality is the reusable p-Laplacian setting of plan.md section 14, with the source recovered at p=gammaBar.

The scalar zero term is well defined even when p<2; zero u gives zero regularizer. The dimension-zero sum is empty. The output is not the derivative of the maximum graph norm to the p-th power: the note correctly uses the isotropic integral energy instead. No L-infinity dual identification, weak L1 compactness, unsupported target-space assumption, or support-density shortcut is used.

## Mechanical checks and scope

`mfg.py coherence` completed with 1401 notes and 0 problems. Its current export includes every requested declaration; the `disguised_theorems` check reports no parameter-free Prop warning for this note. The global notice about 350 upstream declarations without notes is an inventory notice, not a hypothesis of this statement. No challenge is assigned. This is a fidelity review of the current source and exported signatures, not a new build or a proof replay. No other system's comparison or seeded-test fixture was read.

Verdict: PASS

The stated scope agrees with the definitions and quantifiers inspected, with the explicit conventions and recorded setting choices discussed above.
