# Fidelity comparison: Cylinder-Rellich-Strong-Weak-Limit

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises, reconstructed before reading the note's Lean

Sources read. (1) Evans, *Partial Differential Equations*, 2nd ed., §5.7, Theorem 1 (Rellich-Kondrachov) on printed p. 286 with its proof and the Remark on p. 289 (`Evans2010.pdf`, PDF pp. 301-304, page images; the text layer is garbled OCR). Printed = PDF - 15 in Chapter 5, confirmed at pp. 267-274, 280-282, 286-291. Appendix D.4, Theorem 3 (weak compactness) is on printed p. 723 (PDF 732; the appendix pages differ from the chapter by a smaller offset, so the cited p. 723 is correct but the PDF offset there is 9, not 15). (2) Brezis, *Functional Analysis, Sobolev Spaces and PDE*: Theorem 9.16 on printed p. 285 (PDF 300), the W^{1,p} definition and Proposition 9.1 on printed pp. 263-264 (PDF 278-279: W^{1,p} is a Banach space for 1 <= p <= infinity, reflexive for 1 < p < infinity, separable for 1 <= p < infinity), and Theorem 3.18 on printed p. 69 (PDF 84-85: in a reflexive Banach space every bounded sequence has a weakly convergent subsequence). Clean text layers; printed = PDF - 15.

What the sources say. Compactness: for U bounded with C^1 boundary, W^{1,p}(U) is compactly embedded in L^p(U) for all 1 <= p <= infinity (Evans Remark p. 289; Brezis Theorem 9.16 p. 285). Weak compactness: a bounded sequence in a reflexive Banach space has a weakly convergent subsequence (Brezis 3.18; Evans D.4 Theorem 3). Reflexivity of W^{1,p} for 1 < p < infinity (Brezis Proposition 9.1). Neither source states the combined conclusion: one subsequence which converges weakly in the Sobolev space to v and strongly on values in L^p, with the same limit v. The note says plainly: "The simultaneous conclusion combines these results; it is not a verbatim statement of one of the cited theorems." So the statement is a derived result with no printed source. I record this as a project lemma with no printed source.

## Setting change, and why it is allowed

The sources use bounded Euclidean domains with C^1 boundary; the note uses the periodic cylinder (0,T) x T^d. That is a change of setting allowed by plan.md section 14, which lists "Differential calculus and Sobolev spaces: Explicit Euclidean, periodic and cylinder settings" and says "Sobolev spaces live on open Omega in R^d, on R^d, on the torus and on space-time cylinders"; the cylinder space was approved as decision D3 in `pending_decisions.md`. The space used is `SobolevGraph d T p` in `lean/AnalysisBase/Spec/Sobolev/Cylinder.lean`: the closed subspace of the finite product (indexed by Option (Option (Fin d))) of L^p(cylinderMeasure) consisting of the jets (value, time derivative, spatial derivatives) satisfying the weak relations against periodic C^1 tests (time tests vanish at t = 0 and t = T, spatial tests have no face condition), with the maximum norm of the components. It is the periodic analogue of W^{1,p}(U), namely W^{1,p}((0,T) x T^d) with no boundary condition. Its norm is equivalent to the sum norm of Brezis, so boundedness agrees.

My own sketch that the adapted statement is true, for 1 < p < infinity. (a) Weak part: G = the graph is a closed subspace (it is an intersection of kernels of bounded linear functionals) of a finite product of L^p(mu) spaces, which are reflexive for 1 < p < infinity; closed subspaces of reflexive spaces are reflexive. So a bounded sequence has a subsequence and v in G with F(u_(phi_1(n))) converging to F(v) for every continuous linear functional F on G (Brezis 3.18, applied in the separable closed span if one wishes). (b) Strong part: the value map V : G to L^p(mu) is compact. Reflect evenly across t = 0 and t = T to the doubled cylinder (-T,2T) x T^d (the even reflection of a W^{1,p} function in time is W^{1,p}), multiply by a smooth cutoff in time, to land in W^{1,p} of the compact manifold R/(3T Z) x T^d, whose unit ball is totally bounded in L^p by the Kolmogorov-Riesz criterion applied to translation estimates abs(tau_h f - f)_p <= abs(h) (norm of the derivative) (Evans's mollification argument pp. 287-288 transposes verbatim). So a subsequence of the values converges strongly in L^p(mu) to some f. (c) Identification: V is bounded linear hence weakly continuous, so V(u_n) converges weakly in L^p to V(v) along the first subsequence, and strongly to f along the second; for every continuous functional on L^p the limits coincide, so f = V(v) by Hahn-Banach separation. Composing the two subsequences gives one strictly increasing phi, along which both convergences hold. This is exactly the note's proof, and the statement is true. The statement fails at the excluded endpoints, as the note shows: at p = 1, ramps u_n(t) = clip(n(t - 1/2)) converge in L^1 to the step function 1_(t > 1/2), which lies in no W^{1,1}(0,1), so no v exists with V(v) equal to the strong limit; at p = infinity, u_n(t) = the integral of the Rademacher function r_n from 0 to t gives values converging uniformly to 0 with bounded W^{1,infinity} norms, while r_n has no weakly convergent subsequence in L^infinity (the span of the r_n is isometric to l^1, so the alternating functional given by Hahn-Banach separates any subsequence). I checked both counterexamples. Reflexivity (Brezis Proposition 9.1, p. 264) is the natural hypothesis for the weak conclusion, so the exponent range 1 < p < infinity is not an arbitrary restriction. Plan.md section 14 ("Endpoints") is therefore satisfied: the finite-exponent hypothesis is kept only where the result fails, with counterexamples in the note.

## Lean (Challenges.AnalysisBase.Sobolev.CylinderRellich, `cylinder_rellich_strong_weak_limit`)

`{d} {T} (hT : 0 < T) {p : ENNReal} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) {u : ℕ → SobolevGraph d T p} (hu : Bornology.IsBounded (Set.range u)) : ∃ v φ, StrictMono φ ∧ Tendsto (fun n => valueMap d T p (u (φ n))) atTop (𝓝 (valueMap d T p v)) ∧ ∀ F : StrongDual ℝ (SobolevGraph d T p), Tendsto (fun n => F (u (φ n))) atTop (𝓝 (F v))`. The note's Lean block matches the challenge. `StrongDual ℝ G` is the space of continuous real linear functionals on the whole graph, as the note states; the convergence is in ℝ, so it is genuine weak convergence in G. The strong convergence is in the norm of L^p(mu), the codomain of `valueMap`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : ℕ | typing | Dimension of the torus; d = 0 is the time interval and is covered. |
| T : ℝ with hT : 0 < T | standing | The cylinder is a nonempty domain; for T <= 0 the space is trivial, so this is the setting's convention, not a restriction. |
| p : ENNReal with Fact (1 ≤ p) | typing | Needed to form the normed Sobolev graph; follows from 1 < p. |
| hp : 1 < p | source | Reflexivity of W^{1,p} for 1 < p < infinity (Brezis Proposition 9.1, p. 264) is needed for weak compactness (Brezis Theorem 3.18, p. 69); the conclusion fails at p = 1 (counterexample above). |
| hp_top : p ≠ ⊤ | source | Same: W^{1,infinity} is not reflexive and the conclusion fails at infinity (Rademacher counterexample above). |
| u : ℕ → SobolevGraph d T p | ruled | The cylinder Sobolev space is the periodic analogue of W^{1,p}(U), a change of setting allowed by plan.md section 14 ("Sobolev spaces live on ... the torus and on space-time cylinders"), decision D3 in `pending_decisions.md`; my sketch shows the adapted statement is true. |
| hu : Bornology.IsBounded (Set.range u) | source | Evans's and Brezis's "bounded sequence in W^{1,p}" (the maximum norm is equivalent to the sum norm). |
| conclusion: v in the graph, strictly increasing phi | source | Existence of a weak limit and a subsequence, as in Brezis 3.18. |
| conclusion: the values converge in L^p(mu) to the value of v | source | The compact embedding of Evans p. 289 and Brezis Theorem 9.16, together with the identification of the limit. |
| conclusion: F(u_(phi n)) converges to F(v) for every F in the continuous dual of the graph | source | Weak convergence in the Sobolev space, Brezis 3.18. |
| valueMap | ruled | Value projection of the graph, a bounded linear map; plan.md section 14 as above. |

## Constants and witnesses

No constants. The witnesses v and phi are existential, depend on the sequence, and the same phi serves both conclusions, as the note says and as I proved.

## Traps of step 4

- Junk values: none. No integral, `fderiv`, division or truncated subtraction appears in the statement. The weak relations defining the graph are integral identities against bounded tests on a finite measure, paired through `lpPairing`, which is well defined for L^p classes with p >= 1, so no integral is replaced by 0 for non-integrability.
- Vacuity: no. The graph contains smooth periodic functions, so bounded sequences of nonzero elements exist.
- Closure in the wrong topology: the conclusion uses the weak topology of the Sobolev graph (via `StrongDual`) for the second part and the norm topology of L^p for the first; both match the note, and the note correctly says it is not strong graph convergence and not weak-star convergence.
- Restriction of class: the sources have no printed statement of the combined conclusion; the exponent range is the one the weak part requires. Not a restriction.
- Statement stands alone: yes, via the linked notes Cylinder-Measure and Cylinder-Sobolev-Space; all mathematics is in LaTeX.
- Mathlib restatement: no. The proof (I read it in `lean/AnalysisBase/Sobolev/CylinderRellich.lean`) uses the project's reflexivity, separability and compactness results and weak-limit extraction, not one or two Mathlib lemmas.
- Fidelity section: accurate. I confirm Brezis Theorem 3.18 on p. 69, Theorem 9.16 on p. 285 and Proposition 9.1 on p. 264, and Evans Appendix D.4 Theorem 3 on p. 723. It says the separable dual is used to get the weak subsequence; the Lean proof does use it, though it is not mathematically necessary.

Verdict: PASS

The statement is a correct combined consequence of the cited compactness and reflexivity theorems on the periodic cylinder, a setting allowed by plan.md section 14, with the exponent range 1 < p < infinity forced by reflexivity (counterexamples verified at both endpoints) and with no hypothesis beyond the source's own.
