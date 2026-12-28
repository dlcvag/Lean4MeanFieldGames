# Fidelity audit: Power-Growth-Hypothesis

## Source premises recorded before reading the note or Lean

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, notation (lines 365–372), H1–H3 (380–415), monotonicity (421–429), power growth (458–465), exponents (488–493), and Section 3, equation `defAepsi` (924–934). The source was read from the main checkout's literature directory, which is absent from this worktree.

The spatial variable ranges over the unit flat torus; momentum is Euclidean and mass is strictly positive until the boundary extension is taken. H1 requires measurable H and, outside one null set in x, continuity of H and its momentum gradient in all (p,m) with m>0. Monotonicity quantifies a.e. x BEFORE both positive-mass pairs. Power growth has fixed C>0, alpha>1, beta>0 BEFORE a.e. x and all p,m>0, with H(x,0,m)<=-m^beta/C+C, |DpH|<=C(|p|^(alpha-1)+m^(beta-beta/alpha)+1), H>=|p|^alpha/C-C(m^beta+1). The exponents are b=beta+1, g=alpha*(beta+1)/beta and b'=b/(b-1). They are finite and strictly greater than one.

Assumption onH.powergrowth consists of H1 plus exactly the three bounds above, with one set of constants uniform over all p,m and a full-measure spatial set.

Source identity checked against `paper_registry/FerreiraGomesUcer2025.toml`: SHA-256 `681a30839b410a8c270d2bc9432d93d8818253fc52ab70bdb92657c58b133293`. The bibliography key is present in `bibliography/mfgv10_nn.bib`; the key retains 2025 while its published bibliographic year is 2026.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | standing |
| H : Point d → Point d → ℝ → ℝ | source |
| DpH : Point d → Point d → ℝ → Point d | source |
| HypothesisPowerGrowth.C : ℝ | source |
| HypothesisPowerGrowth.α : ℝ | source |
| HypothesisPowerGrowth.β : ℝ | source |
| HypothesisPowerGrowth.hC : 0 < C | source |
| HypothesisPowerGrowth.hα : 1 < α | source |
| HypothesisPowerGrowth.hβ : 0 < β | source |
| HypothesisPowerGrowth.H_zero_momentum_upper: a.e. x, every m>0 | source |
| HypothesisPowerGrowth.DpH_upper: a.e. x, every p and m>0, sup-norm bound | ruled (docs/SPEC_CHANGES.md, 4 November 2026, retained coordinate-norm convention) |
| HypothesisPowerGrowth.H_lower: a.e. x, every p and m>0, sup-norm lower bound | ruled (docs/SPEC_CHANGES.md, 4 November 2026, retained coordinate-norm convention) |
| x under each almost-everywhere quantifier | source |
| p under DpH_upper and H_lower | source |
| m under each bound | source |
| 0<m under each bound | source |
| structure argument to projections C, α, β | typing |

## Source, note and Lean

Assumption onH.powergrowth includes H1; this note explicitly factors H1 out and describes only the three quantitative bounds. This is a disclosed factorization, not a claim that bounds alone imply differentiability. `lean/MFG/Spec/Systems/PowerGrowth.lean:107` contains exactly the nine inventoried fields. The generated constructor takes these fields, and the three requested projections return its stored constants.

Body: PASS for the structure and generated constructor/projections. Carrier/type: PASS, a data-carrying Type, not just a proposition asserting unspecified constants. Representative independence: PASS under changes on one common spatial null set; the a.e. quantifier precedes all momenta and masses. Characterization: PASS for the bound-only portion explicitly described. Arbitrary choice: PASS, constants are supplied by the caller, not chosen internally; different valid constants need not give identical structures, and subsequent theorems quantify over them.

Separate full-measure sets for the three fields can be intersected finitely to give the source's single full-measure set. The sup-norm convention is recorded in docs/SPEC_CHANGES.md. Its equivalence proof is quantitative: replace Euclidean norm by sup norm using ||p||∞<=||p||2<=sqrt(d)||p||∞ and enlarge C by the required powers of sqrt(d). Enlarging C weakens each inequality for nonnegative m powers, so one common enlarged C works. The d=0 momentum terms vanish.

The positivity fields rule out zero denominators and give beta-beta/alpha>0. H=norm(p)_2^alpha-m^beta with its actual derivative gives a simultaneous witness after enlarging C (e.g. alpha=2,beta=1). Using the nonsmooth sup norm as a Hamiltonian is not being passed off as differentiable; the note explicitly distinguishes its elementary two-bound example from its smooth Euclidean witness. There is no integral, fallback derivative or hidden fixed proposition. This is a hypothesis definition, not an existence theorem replacing the paper's main conclusion.

## Mechanical checks and scope

`mfg.py coherence` completed with 1401 notes and 0 problems. Its current export includes every requested declaration; the `disguised_theorems` check reports no parameter-free Prop warning for this note. The global notice about 350 upstream declarations without notes is an inventory notice, not a hypothesis of this statement. No challenge is assigned. This is a fidelity review of the current source and exported signatures, not a new build or a proof replay. No other system's comparison or seeded-test fixture was read.

Verdict: PASS

The stated scope agrees with the definitions and quantifiers inspected, with the explicit conventions and recorded setting choices discussed above.
