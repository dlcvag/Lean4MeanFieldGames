# Fidelity comparison: Ito-Step-Probability-Estimate

## Source premises (recorded first)

Source premises reconstructed before opening the note body, Lean or challenge: Øksendal, literature/books/foundations/Oksendal2003.pdf, pp. 25–27, Definition 3.1.4 and Lemma 3.1.5. On a probability space with scalar Brownian motion and its past filtration, fix a finite deterministic ordered partition and real left-endpoint adapted coefficients e_j. For bounded elementary integrands the square expectation of Σ e_j ΔB_j equals Σ E(e_j²) Δt_j. Consequently for every positive threshold ε, Chebyshev gives P(|Σ e_j ΔB_j| ≥ ε) ≤ ε⁻² Σ E(e_j²) Δt_j. For arbitrary square-integrable coefficients the same conclusion follows by truncation, independence of future increments, and L² convergence. The bound is uniform over the partition and coefficients and uses the exact constant one. Section 3.3, pp. 34–35, permits larger compatible filtrations.

## Verdict and source comparison

Verdict: PASS

The source premises recorded above first give the elementary isometry and ordinary Chebyshev bound. The sharper localized estimate requested by this note is an auxiliary result for section 3.3, p. 35, (3.3.1), not a displayed theorem there. The note explicitly says so, is tagged `project-lemma`, and gives its precise bounded-step scope. The independent localization argument below establishes it under plan.md section 7. The source's p. 35 text asserts convergence in probability of approximating integrals and independence of their limit, but does not give the present estimate or its proof. No claim is made here to have checked the external books to which that paragraph refers.

Checked `Challenges/AnalysisBase/Stochastic/ItoStepEstimate.lean:34` and `lean/AnalysisBase/Spec/Stochastic/FilteredBrownianMotion.lean:34`. The actual Lean hypothesis is `Measurable[ℱ (τ j)] (a j)` for every j, not merely ambient measurability; the note's generated pretty-print suppresses this measurable-space argument but its Statement and Fidelity are accurate. The threshold is inclusive on the left and strictly exceeded in the energy event on the right, exactly as in the note.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| `Ω : Type*`, universe level | typing |
| `mΩ : MeasurableSpace Ω` | standing |
| `B : ℝ≥0 → Ω → ℝ` | source |
| `ℱ : Filtration ℝ≥0 mΩ` | source |
| Filtration sigma algebras, monotonicity and containment in `mΩ` | standing |
| `P : Measure Ω` | source |
| `hB : IsFilteredPreBrownianReal B ℱ P` | source |
| Inherited `toIsPreBrownianReal` and its `hasLaw : ∀ I : Finset ℝ≥0, ...` | source |
| Nested `HasLaw.aemeasurable` for each finite collection | standing |
| Nested `HasLaw.map_eq` to the centered Gaussian projective law | source |
| `hB.adapted`, measurability of B_t for ℱ_t at every time | source |
| `hB.indep_sub`: for all s,t with s≤t, the increment's generated sigma algebra is independent of ℱ_s | source |
| `τ : ℕ → ℝ≥0`, deterministic times | source |
| `hτ : Monotone τ`, for all ordered index pairs | source |
| `a : ℕ → Ω → ℝ`, coefficient family | source |
| `ham : ∀ j, Measurable[ℱ (τ j)] (a j)` | source |
| `M : ℝ`, common bound | source |
| `hab : ∀ j ω, abs (a j ω) ≤ M` | source |
| `N : ℕ`, finite number of cells | source |
| `ε : ℝ` | ruled (plan.md section 7, auxiliary probability estimate; proof below) |
| `δ : ℝ` | ruled (plan.md section 7, auxiliary localization threshold; proof below) |
| `hε : 0 < ε` | ruled (plan.md section 7, auxiliary probability estimate; proof below) |
| `hδ : 0 ≤ δ` | ruled (plan.md section 7, auxiliary probability estimate; proof below) |

## Definitions and filtration scope

Body: PASS. `IsFilteredPreBrownianReal` combines the actual finite-dimensional Brownian laws, adaptedness, and independence of every future increment from the past. It does not assume the desired isometry or probability bound. Independence is against the entire past sigma algebra, not just against individual B_s values. The inherited `HasLaw` includes a.e. measurability, preventing a junk pushforward.

Carrier/type: PASS. Real increments and nonnegative deterministic times match the scalar step setting. Although P is written as an arbitrary measure parameter, a Brownian `hasLaw` into a probability distribution forces its mass to be one. No missing probability typeclass changes the theorem.

Representative independence: PASS for the finite-sum conclusion: changing coefficients or time evaluations on null sets changes neither event probability. Strict measurable representatives for adapted coefficients are the explicitly stipulated domain. Characterization: PASS for Brownian motion relative to a filtration, as the note names it. Section 3.3 phrases compatibility in martingale language, but the stated result is specifically for the stronger Brownian-filtration predicate, not a claim that arbitrary H-martingales have independent increments. The natural filtration in the source and the joint filtration of independent Brownian coordinates both satisfy the predicate.

Arbitrary choice: PASS. No chosen stochastic-integral representative or `itoIntegral` fallback occurs in this target: it is a literal finite sum of real random variables.

## Independent proof, constant dependencies and boundary cases

Put d_j=τ_(j+1)-τ_j≥0 and A_j=Σ_(i≤j) a_i² d_i. Since τ_i≤τ_j for i≤j, A_j is ℱ_(τ_j)-measurable. Set b_j=a_j 1_{A_j≤δ}. The sequence A_j is pointwise nondecreasing. Hence the selected terms form an initial segment (possibly empty or all N terms), and Σ_(j<N)b_j²d_j≤δ pointwise. This includes the case A_j=δ: its cell is retained, and subsequent positive-energy cells are excluded.

The b_j are bounded and past-measurable. For i<j, the product b_i ΔB_i b_j is measurable at τ_j, while ΔB_j is independent of that sigma algebra and centered; thus the cross expectation is zero. For each j, independence and Gaussian variance give E(b_j² ΔB_j²)=E(b_j²)d_j. Boundedness and finite Gaussian moments justify these expectations, so the step isometry gives E[(Σ b_jΔB_j)²]≤δ.

Chebyshev then bounds the probability of abs(Σ b_jΔB_j)≥ε by δ/ε². On A_(N-1)≤δ all coefficients through N−1 are unchanged. The original bad event is therefore contained in the union of {total energy>δ} and the stopped bad event. Subadditivity proves exactly the challenge's inequality, with constant one, independent of B, τ, a, M and N. The only parameter dependence on the right is the displayed δ/ε² and the original energy event.

For N=0 the left event is empty since ε>0. Repeated partition times have zero increments and zero energy. At δ=0, the retained coefficients have zero total energy and their sum is zero almost surely; the same proof applies. No separate M≥0 is needed: the boundedness hypothesis forces it on a nonempty probability space. Finite coefficient lists can be extended by zero and the partition by a constant, so infinite-index notation restricts no finite step process. A standard Brownian motion with a_j=1 and M=1 gives a nontrivial model; zero coefficients supply all degenerate endpoint examples.

## Junk, readability and weak-target checks

Since ε>0, the denominator is nonzero and δ/ε²≥0; `ENNReal.ofReal` does not truncate a negative number. Event measures are probabilities. The conclusion uses no Bochner integral fallback. All variables have ordinary probabilistic meanings, with explicit deterministic partition and bounded adapted coefficients. This proves the claimed finite-step estimate only; it is not misrepresented as the entire construction on W or its density theorem. None of the compact-support, L∞ duality, infinite-dimensional vector-target or weak-L¹-compactness traps applies.

## Mechanical checks and scope

`mfg.py coherence` was run without `--write`. It reported two global problems: the built book edition and built status edition are out of date. It also reported 430 upstream declarations without notes. It printed no statement-specific warning, in particular no argument-free `Prop` warning for this target. Those book problems were not repaired, because this audit may change only its comparisons. Direct inspection of the definitions found no fixed proposition smuggled in as a hypothesis.

The named target declarations are currently in the indicated challenge, with `sorry`; no corresponding solution module exists under `lean/AnalysisBase/Stochastic` in this checkout. This is a fidelity verdict on the statements, not certification of implemented proofs. No build, audit recording, approval, or Git write was performed. No other comparison or seeded-test expectation was read.

The source was checked in the local registered PDF; `MR2001996` resolves to the sixth edition, 2003, in `bibliography/mfgv10_nn.bib`. Source premises above were written before opening the note body, challenge or specification. `mfg.py audit-form` was run on all four requested comparisons and accepted each form (PASS).
