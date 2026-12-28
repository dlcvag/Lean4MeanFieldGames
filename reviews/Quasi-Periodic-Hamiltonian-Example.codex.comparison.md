# Fidelity comparison: Quasi-Periodic-Hamiltonian-Example

## Source reconstruction (written before opening the note or Lean)

Source: literature/books/Tran2021/chapter-almostperiodic.tex:95–123, Definition 5.3 and Example 5.4. Dimension is exactly one. For all real y,p, H(y,p)=|p|-(2-cos(y)-cos(sqrt(2)y)). The claim is almost periodicity in y uniformly for p in each closed ball of arbitrary radius R>0, and coercivity as |p| tends to infinity uniformly over all y. The ambient Hamiltonian is continuous; this example is not claimed convexly smooth or periodic with a common period.

## Binders and hypotheses

Rows apply to each named target in which the binder occurs. Nested rows expand the predicates rather than adding assumptions.

| Binder or hypothesis | Classification |
|---|---|
| No outer theorem binders or hypotheses in either target | typing |
| Fixed dimension `Fin 1` | source |
| `y : EuclideanSpace ℝ (Fin 1)` in H and the infimum | source |
| `p : EuclideanSpace ℝ (Fin 1)` in H and the limit | source |
| `R : ℝ` in `IsAlmostPeriodicInSpace` | source |
| `0 < R` in `IsAlmostPeriodicInSpace` | source |
| Existential bounded continuous restriction `h` on ℝ × closedBall 0 R | source |
| Restriction h: underlying function | source |
| Restriction h: continuity field | source |
| Restriction h: boundedness field | source |
| `y` in the restriction equality | source |
| `p` in the closed-ball subtype in the restriction equality | source |
| Subtype field `p.1` (momentum) | source |
| Subtype membership proof `‖p.1‖ ≤ R` | source |
| Equality `h(y,p) = H(y,p.1)` | source |
| `UniformContinuous h` | source |
| Compact closure of the entire space-translation range | source |
| Translation parameter `z : ℝ` | source |
| Evaluation pair `q` in `translateInSpace` | typing |
| Threshold in the atTop coercivity conclusion | source |

## Source against note; note against Lean

Verdict: PASS

`lean/PDEBase/HamiltonJacobi/AlmostPeriodicHamiltonian.lean:282` and `:309` agree with `Challenges/PDEBase/HamiltonJacobi/AlmostPeriodicHamiltonian.lean:25` and `:36`. The formula is exactly Example 5.4: the Euclidean norm in dimension one is absolute value, `y 0` is the only spatial coordinate, and the sign is norm minus the nonnegative potential 2−cos(y)−cos(√2y). The almost-periodicity target is uniform in bounded momentum, not merely a separate claim for each fixed momentum. The second target takes the infimum over all space before the large-momentum limit, so its coercivity is uniform in space.

The note explicitly says quasi-periodicity itself is the source's reason, while the targets prove its two asserted standing assumptions. It does not claim a proof of the later nonexistence of correctors. Continuity of H is included by the restriction predicate: every point lies in the interior of some positive-radius momentum ball and H agrees there with a continuous restriction.

## Independent argument and dependence

The two cosine terms have positive periods 2π and 2π/√2=√2π. Their translation families are compact in the uniform norm by the phase-parameter compact circles, and their sum and the constant term remain almost periodic by continuous addition. Uniform continuity follows directly from the Lipschitz bounds for cos and its scaled argument. For fixed R>0, the continuous bounded function p↦‖p‖ on the closed ball is unaffected by spatial translation. Adding it to the negatives of the compact translation family for V gives a compact family in the full strip supremum norm, exactly the required uniformity in p.

The elementary bound 0≤V(y)≤4 gives H(y,p)≥‖p‖−4. For any real threshold A choose norm radius max(0,A+4); for every p beyond it and every y, H(y,p)≥A. This is the source's coercivity. The radius depends only on A and the fixed example, never on y. Compact orbit sets and restriction witnesses may depend on R as the definition requires; there is no single uniform bound over all momenta.

## Definitions, junk values and nonvacuity

Body verdict: PASS. `IsAlmostPeriodicInSpace` at `lean/PDEBase/Spec/HamiltonJacobi/AlmostPeriodicHamiltonian.lean:50` quantifies every R>0 and asks for the exact bounded continuous restriction, uniform continuity, and compact closure of its spatial translations. Carrier verdict: PASS. The closed ball is the source's momentum domain; bounded continuous functions on the strip carry the uniform norm, and BUC is closed therein. Representative-independence verdict: PASS. Every restriction witness is fixed pointwise by H, and its bundled proof fields cannot change its values. `translateInSpace` changes y only and leaves the momentum subtype unchanged. Characterization verdict: PASS. These conditions are Definition 5.3, not pointwise-in-p almost periodicity. Choice verdict: PASS. The existential witness merely packages a specified function; no arbitrary `choose` or fallback chooses H.

For the real indexed infimum, there is a pointwise lower bound ‖p‖−4 and a nonempty spatial index set, so the infimum is genuine, not the zero fallback of an unbounded-below family. The infimum is also finite, for example by evaluation at y=0. The filter `comap norm atTop` is nontrivial in dimension one: arbitrarily large norms exist, so the limit is not vacuous through a bottom source filter. The positive square root √2 is an ordinary nonzero real; no division by zero appears in either theorem (the periods used in the argument have positive denominators). There are no derivative or integral defaults. These are unconditional assertions about an explicit Hamiltonian, so no premise can hide a contradiction. They give exactly the two advertised properties with readable definitions.


## Mechanical checks and scope

The citation key `tranHamiltonJacobiEquationsTheory2021` resolves in `bibliography/mfgv10_nn.bib:16365`. The source LaTeX files used above match their SHA-256 entries in `paper_registry/inventory/Tran2021-sources.sha256`; locators refer to the author’s source, as specified in `paper_registry/Tran2021.toml`.

The existing export was checked current against this tree. Its challenge checks record PASS for every target of this note; no new compilation or kernel replay was run for this audit. `mfg.py coherence` reported no statement-specific warnings and the same `disguised_theorems` check on these declarations' exported closures returned none. The command did report an out-of-date `docs/ledger.csv` and the project-wide count of 459 upstream declarations lacking notes. Those are bookkeeping findings, not extra premises or a mathematical refutation; no ledger was changed.

The compact-support/density, scalar-dual identification, and weak compactness of L¹ traps do not occur in these targets. Every differentiation or Rademacher argument used here takes place in finite-dimensional real Euclidean spaces; the bounded-continuous-function spaces, where used, have their standard complete uniform norm. There is no unsupported Banach-valued differentiation claim. Source files were read independently, and no other system's comparison of this note was consulted. This comparison changes no statement or audit record. The completed file is checked with `mfg.py audit-form`.
