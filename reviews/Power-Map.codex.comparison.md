# Fidelity audit: Power-Map

## Source premises recorded before reading the note or Lean

Source: `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, notation (lines 365–372), H1–H3 (380–415), monotonicity (421–429), power growth (458–465), exponents (488–493), and Section 3, equation `defAepsi` (924–934). The source was read from the main checkout's literature directory, which is absent from this worktree.

The spatial variable ranges over the unit flat torus; momentum is Euclidean and mass is strictly positive until the boundary extension is taken. H1 requires measurable H and, outside one null set in x, continuity of H and its momentum gradient in all (p,m) with m>0. Monotonicity quantifies a.e. x BEFORE both positive-mass pairs. Power growth has fixed C>0, alpha>1, beta>0 BEFORE a.e. x and all p,m>0, with H(x,0,m)<=-m^beta/C+C, |DpH|<=C(|p|^(alpha-1)+m^(beta-beta/alpha)+1), H>=|p|^alpha/C-C(m^beta+1). The exponents are b=beta+1, g=alpha*(beta+1)/beta and b'=b/(b-1). They are finite and strictly greater than one.

The regularization uses the derivative of |z|^p/p, namely |z|^(p-2)z, with finite p>1, extended continuously by zero at z=0. For vector arguments the norm in the paper is Euclidean.

Source identity checked against `paper_registry/FerreiraGomesUcer2025.toml`: SHA-256 `681a30839b410a8c270d2bc9432d93d8818253fc52ab70bdb92657c58b133293`. The bibliography key is present in `bibliography/mfgv10_nn.bib`; the key retains 2025 while its published bibliographic year is 2026.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| E : Type* | ruled (plan.md section 14, reusable functional-analysis and measure settings; proof sketch below) |
| [NormedAddCommGroup E] | typing |
| [NormedSpace ℝ E] | typing |
| p : ℝ | ruled (plan.md section 14, reusable functional-analysis and measure settings; proof sketch below) |
| v : E | ruled (plan.md section 14, reusable functional-analysis and measure settings; proof sketch below) |

## Source, note and Lean

The note explicitly has no single printed source. The paper supplies an identified use of the scalar and Euclidean cases, while the body is a standard radial map. `lean/AnalysisBase/Spec/Monotone/PowerMap.lean:28` is literally norm(v)^(p-2) scalar-multiplied by v, with no hidden order, completeness or inner-product assumption.

Definition body: PASS. Carrier/type: PASS, E to E for any real normed space; it is not asserted to be an element of E's dual. Representative independence: PASS, there is no quotient input. Characterization: PASS, the formula and the stated zero convention determine the map. Arbitrary choice: PASS, real powers are fixed operations, and any scalar multiple of the zero vector is zero.

Proof sketch for the general definition allowed by plan.md section 14: the norm is nonnegative and scalar multiplication is defined for every real exponent's total real-power value, so the displayed map is well typed and agrees with ordinary powers away from zero. At zero the result is exactly zero for every p, as the note expressly says. No theorem of monotonicity on arbitrary normed spaces is claimed: the Behaviour paragraph explicitly requires a real inner product space and p>1. In that regime it is the gradient of the convex energy norm(v)^p/p and is continuous at zero since its norm is norm(v)^(p-1). The zero space and the real line give nonvacuous examples. The normed-space generality is useful as a common formula, not an assertion of general Banach duality. All p are retained in the definition, and the stronger properties have their proper range. No integral, fderiv fallback, or compactness trap occurs.

## Mechanical checks and scope

`mfg.py coherence` completed with 1401 notes and 0 problems. Its current export includes every requested declaration; the `disguised_theorems` check reports no parameter-free Prop warning for this note. The global notice about 350 upstream declarations without notes is an inventory notice, not a hypothesis of this statement. No challenge is assigned. This is a fidelity review of the current source and exported signatures, not a new build or a proof replay. No other system's comparison or seeded-test fixture was read.

Verdict: PASS

The stated scope agrees with the definitions and quantifiers inspected, with the explicit conventions and recorded setting choices discussed above.
