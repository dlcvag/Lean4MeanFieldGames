# Fidelity audit: Power-Growth-Coordinate-Setting

## Source premises recorded before reading the note or Lean

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, notation (lines 365–372), H1–H3 (380–415), monotonicity (421–429), power growth (458–465), exponents (488–493), and Section 3, equation `defAepsi` (924–934). The source was read from the main checkout's literature directory, which is absent from this worktree.

The spatial variable ranges over the unit flat torus; momentum is Euclidean and mass is strictly positive until the boundary extension is taken. H1 requires measurable H and, outside one null set in x, continuity of H and its momentum gradient in all (p,m) with m>0. Monotonicity quantifies a.e. x BEFORE both positive-mass pairs. Power growth has fixed C>0, alpha>1, beta>0 BEFORE a.e. x and all p,m>0, with H(x,0,m)<=-m^beta/C+C, |DpH|<=C(|p|^(alpha-1)+m^(beta-beta/alpha)+1), H>=|p|^alpha/C-C(m^beta+1). The exponents are b=beta+1, g=alpha*(beta+1)/beta and b'=b/(b-1). They are finite and strictly greater than one.

The source uses the unit torus and Euclidean momentum, scalar functions and vector gradients. Periodic representatives on a unit cell encode torus functions; no values outside that cell may affect an integral. The dot product is the Euclidean coordinate sum.

Source identity checked against `paper_registry/FerreiraGomesUcer2025.toml`: SHA-256 `681a30839b410a8c270d2bc9432d93d8818253fc52ab70bdb92657c58b133293`. The bibliography key is present in `bibliography/mfgv10_nn.bib`; the key retains 2025 while its published bibliographic year is 2026.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | standing |
| X : Type* in IsPeriodic | typing |
| f : Point d → X in IsPeriodic | source |
| k : Fin d → ℤ, universally quantified | standing |
| x : Point d, universally quantified | standing |
| E : Type* in MemLpPer | ruled (plan.md section 14, reusable functional-analysis and measure settings; proof sketch below) |
| [NormedAddCommGroup E] in MemLpPer | typing |
| p : ENNReal in MemLpPer | ruled (plan.md section 14, reusable functional-analysis and measure settings; proof sketch below) |
| f : Point d → E in MemLpPer | ruled (plan.md section 14, reusable functional-analysis and measure settings; proof sketch below) |
| q : Point d in dotFunctional | source |
| w : Point d, dotFunctional argument | source |
| i : Fin d in coordinate sums | typing |

## Source, note and Lean

The source citation is to the standing torus model, not to eight separately printed definitions. `lean/MFG/Spec/Systems/PowerGrowth.lean:42` through `:69` give functions on Fin d with the sup norm, scalar and vector fields, the Ico unit cube, restricted volume, native MemLp, integer periodicity, and the coordinate dot-product functional. Each agrees with the note. MemLpPer does not secretly impose periodicity or require pointwise measurability.

Bodies: PASS for all eight declarations. Carriers/types: PASS; in particular dotFunctional is a continuous real linear functional on the finite-dimensional sup-norm space and its dot product is still Euclidean. Representative independence: PASS where meaningful: MemLp depends only on a.e. values, while IsPeriodic is expressly a pointwise predicate on functions, not a quotient predicate. Characterization: PASS for this coordinate model, as distinguished in Fidelity from literal torus-valued functions. Arbitrary choice: PASS; these are explicit types, sets, restricted measure and sums.

The source/model bridge uses a fundamental domain, not a boundary condition. The quotient of restricted unit-cube volume is normalized Haar measure, and Ico versus Ioc boundaries are null for positive d. At d=0 both cells are the single point and their measure is one. Sup and Euclidean norms satisfy ||p||∞<=||p||2<=sqrt(d)||p||∞ in positive dimension, so integrability classes are unchanged; this is the retained convention in docs/SPEC_CHANGES.md (4 November 2026).

Proof sketch for the MemLp generality of plan.md section 14: no vector duality is involved; a.e. strong measurability and the scalar norm's p-integrability make sense for any normed additive group. On this probability measure the note's p=0 formula imposes no size restriction (norm(f)^0=1), exactly as native MemLp at zero imposes only a.e. strong measurability. At infinity it is essential boundedness. This is useful for real, coordinate and Euclidean fields. The zero field supplies an example for every exponent. The dot functional is bounded by sum_i abs(q_i) times ||w||∞. No divisions, derivatives or Bochner integrals are used to define these objects, and none of the four audit traps is implicated.

## Mechanical checks and scope

`mfg.py coherence` completed with 1401 notes and 0 problems. Its current export includes every requested declaration; the `disguised_theorems` check reports no parameter-free Prop warning for this note. The global notice about 350 upstream declarations without notes is an inventory notice, not a hypothesis of this statement. No challenge is assigned. This is a fidelity review of the current source and exported signatures, not a new build or a proof replay. No other system's comparison or seeded-test fixture was read.

Verdict: PASS

The stated scope agrees with the definitions and quantifiers inspected, with the explicit conventions and recorded setting choices discussed above.
