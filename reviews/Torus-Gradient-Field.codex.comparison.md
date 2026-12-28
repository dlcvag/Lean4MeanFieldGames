# Fidelity audit: Torus-Gradient-Field

## Source premises recorded before reading the note or Lean

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, notation (lines 365–372), H1–H3 (380–415), monotonicity (421–429), power growth (458–465), exponents (488–493), and Section 3, equation `defAepsi` (924–934). The source was read from the main checkout's literature directory, which is absent from this worktree.

The spatial variable ranges over the unit flat torus; momentum is Euclidean and mass is strictly positive until the boundary extension is taken. H1 requires measurable H and, outside one null set in x, continuity of H and its momentum gradient in all (p,m) with m>0. Monotonicity quantifies a.e. x BEFORE both positive-mass pairs. Power growth has fixed C>0, alpha>1, beta>0 BEFORE a.e. x and all p,m>0, with H(x,0,m)<=-m^beta/C+C, |DpH|<=C(|p|^(alpha-1)+m^(beta-beta/alpha)+1), H>=|p|^alpha/C-C(m^beta+1). The exponents are b=beta+1, g=alpha*(beta+1)/beta and b'=b/(b-1). They are finite and strictly greater than one.

Df denotes the Sobolev gradient, with one weak partial derivative per coordinate, defined up to almost-everywhere equality. For W1p all these coordinates belong to Lp.

Source identity checked against `paper_registry/FerreiraGomesUcer2025.toml`: SHA-256 `681a30839b410a8c270d2bc9432d93d8818253fc52ab70bdb92657c58b133293`. The bibliography key is present in `bibliography/mfgv10_nn.bib`; the key retains 2025 while its published bibliographic year is 2026.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| d : ℕ | standing |
| p : ℝ≥0∞ | standing |
| [Fact (1 ≤ p)] | standing |
| u : W1p d p | standing |
| W1p underlying value class in Lp | standing |
| W1p underlying coordinate-gradient classes in Lp, one per i : Fin d | standing |
| W1p membership in weakGradientGraph: integration by parts for every coordinate and smooth periodic test | standing |
| SmoothPeriodic.toFun: scalar Euclidean test function | standing |
| SmoothPeriodic.smooth: ContDiff ℝ ∞ toFun | standing |
| SmoothPeriodic.periodic: invariance under integer lattice shifts | standing |
| i : Fin d in weak-gradient tests | standing |
| φ : SmoothPeriodic d in weak-gradient tests | standing |

## Source, note and Lean

The note cites no separate printed result: it unpacks the Sobolev carrier. The source's Df is exactly the collection of weak coordinate derivatives. In `lean/AnalysisBase/Spec/Sobolev/TorusGradientField.lean:32`, `WithLp.toLp 2` wraps these coordinates into EuclideanSpace, rather than leaving them in the sup-norm coordinate type. The carrier `lean/AnalysisBase/Spec/Sobolev/Torus.lean:32` is the graph of integration by parts against all smooth periodic tests; its `value` and `gradient` maps project the value and derivative classes.

Definition body: PASS, all coordinates are the weak derivatives. Carrier/type: PASS, an actual function into Euclidean space whose Lp class is canonical. Representative independence: PASS at the a.e. level stated by the note, not pointwise: take the finite intersection of the coordinate full-measure equality sets. Characterization: PASS, the graph identities are precisely periodic distributional differentiation, and uniqueness of distributional derivatives identifies these classes with Du. Arbitrary choice: PASS, chosen Lp representatives affect point values only; the note explicitly acknowledges them.

The tests' own derivative uses fderiv, but SmoothPeriodic.smooth guarantees differentiability everywhere, so it cannot supply a junk zero derivative. Smooth tests and their derivatives are bounded on the compact torus; Lp embeds into L1 on its probability measure for p>=1, including infinity. Every test product is therefore integrable. The zero Sobolev element and constant functions witness inhabitation. For d=0 the gradient is the unique empty vector and the graph has no coordinate conditions, as required. Both p=1 and infinity are included. No compact-support claim or vector-valued duality theorem is being substituted for the weak gradient.

## Mechanical checks and scope

`mfg.py coherence` completed with 1401 notes and 0 problems. Its current export includes every requested declaration; the `disguised_theorems` check reports no parameter-free Prop warning for this note. The global notice about 350 upstream declarations without notes is an inventory notice, not a hypothesis of this statement. No challenge is assigned. This is a fidelity review of the current source and exported signatures, not a new build or a proof replay. No other system's comparison or seeded-test fixture was read.

Verdict: PASS

The stated scope agrees with the definitions and quantifiers inspected, with the explicit conventions and recorded setting choices discussed above.
