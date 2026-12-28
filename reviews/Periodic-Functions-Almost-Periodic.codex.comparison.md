# Fidelity comparison: Periodic-Functions-Almost-Periodic

## Source reconstruction (written before opening the note or Lean)

Source: literature/books/Tran2021/chapter-almostperiodic.tex:58–91, Definition 5.1 and Example 5.2. For each finite dimension n, a real-valued BUC function V on R^n invariant under Z^n translations is almost periodic: its entire translation family is relatively compact in the uniform norm. For every finite family of BUC potentials V_i, with each invariant under (s_i Z)^n for some positive s_i, their sum is almost periodic. No common period or rational relation between the s_i is assumed. BUC means bounded and uniformly continuous; periodicity alone without regularity is not enough.

## Binders and hypotheses

Rows apply to each named target in which the binder occurs. Nested rows expand the predicates rather than adding assumptions.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ` (all three targets) | standing |
| `s : ℝ` in the scaled-period target | ruled (plan.md section 14, The setting; proof sketch below) |
| `hs : 0 < s` | ruled (plan.md section 14, The setting; proof sketch below) |
| `V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ` (first two targets) | source |
| Bundled value function of `V` | source |
| Bundled continuity of `V` | source |
| Bundled boundedness of `V` | source |
| `huc : UniformContinuous V` | source |
| `hper` in the scaled-period target | ruled (plan.md section 14, The setting; proof sketch below) |
| `k : Fin n → ℤ` in each periodicity test | standing |
| `x : EuclideanSpace ℝ (Fin n)` in each periodicity test | standing |
| Coordinate index `i` or `j : Fin n` in lattice vectors | typing |
| `hper : AnalysisBase.Domains.IsPeriodic V` in the unit-period target | source |
| `ι : Type*` in the finite-sum target | typing |
| `s : Finset ι` in the finite-sum target | source |
| `V : ι → EuclideanSpace ℝ (Fin n) →ᵇ ℝ` | standing |
| Each `V i` value function | source |
| Each `V i` bundled continuity | standing |
| Each `V i` bundled boundedness | standing |
| `scale : ι → ℝ` | source |
| `i : ι` in `hpos`, `huc`, `hper` | source |
| `i ∈ s` in those three hypotheses | source |
| `hpos : ∀ i ∈ s, 0 < scale i` | source |
| `huc : ∀ i ∈ s, UniformContinuous (V i)` | standing |
| `hper : ∀ i ∈ s, ∀ k x, V i (x + scale i * k) = V i x` | source |
| `IsAlmostPeriodic`: uniform continuity conjunct | source |
| `IsAlmostPeriodic`: compact closure of the translation range | source |
| Translation parameter `z ∈ ℝⁿ` | source |
| Translation evaluation parameter `x ∈ ℝⁿ` | typing |

## Source against note; note against Lean

Verdict: PASS

Example 5.2 is represented in full. The statement explicitly retains BUC regularity; item 2 of the source omits repeating that convention, not the regularity itself. The extra single scaled-period result is the ingredient already used in the source's finite-sum example and a valid reusable generalization under section 14. The finite index type may contain unused indices: these merely carry arbitrary bounded continuous functions and real scales, and impose no restrictions on the finite family since unused values can be filled by zero.

The signatures at `lean/AnalysisBase/FunctionalAnalysis/AlmostPeriodic.lean:182`, `:232`, and `:243` agree with `Challenges/AnalysisBase/FunctionalAnalysis/AlmostPeriodic.lean:25`, `:36`, and `:46`. All sums are over the given finite set; positivity and periodicity are required only there. The `WithLp.toLp 2` lattice vector is exactly the vector with coordinates `s * k i`, not a different norm or periodicity condition.

## Independent argument and dependence

For a fixed positive s, reduce each coordinate of z modulo s, giving z=sk+r with r in [0,s)ⁿ. Integer invariance implies V(·+z)=V(·+r). Uniform continuity gives continuity of r↦V(·+r) in the supremum norm: a single spatial modulus controls every x. Its image on [0,s]ⁿ is compact and contains every translate, so the closure of the translates is compact. For finitely many V_i, take the product of their compact translation closures and apply the continuous addition map. This works for arbitrary distinct or incommensurable scales, and proves the claimed generalization. There is no assertion that the sum has a common period.

The compact sets and moduli can depend on the functions and their periods. No conclusion asserts a universal modulus, a common period, or a convergence subsequence chosen independently of the input sequence.

## Definitions, vacuity, junk values and readability

Definition body: PASS. `IsAlmostPeriodic` in `lean/AnalysisBase/Spec/FunctionalAnalysis/AlmostPeriodic.lean:45` is uniform continuity plus compactness of the closure of the entire translation range. Carrier: PASS. Bounded continuous real functions carry the uniform norm; BUC is a closed subspace because uniform limits preserve uniform continuity, so compact closure there is equivalent to compact closure in C_b with the uniform-continuity conjunct. Representative independence: PASS. These are actual pointwise functions, and the bundled proof fields do not affect equality. Characterization: PASS. This is precisely Definition 5.1, not mere consistency with it. Choice: PASS. `translate` is pointwise x↦f(x+z); its supplied bound `2 * ‖f‖` is a proof of boundedness and does not alter values. `IsPeriodic` is the integer-translation equation at `lean/AnalysisBase/Spec/Domains/Torus.lean:27`.

Constants, zero, and cosine potentials give witnesses. The empty finite sum gives zero; dimension zero gives functions on a singleton and a compact singleton orbit. Neither boundary case makes the positive-dimensional results vacuous. There are no derivatives, integrals, divisions or unbounded real suprema in the targets. These are the source's examples themselves, not a weak proxy for them; all hypotheses have ordinary mathematical readings.


## Mechanical checks and scope

The citation key `tranHamiltonJacobiEquationsTheory2021` resolves in `bibliography/mfgv10_nn.bib:16365`. The source LaTeX files used above match their SHA-256 entries in `paper_registry/inventory/Tran2021-sources.sha256`; locators refer to the author’s source, as specified in `paper_registry/Tran2021.toml`.

The existing export was checked current against this tree. Its challenge checks record PASS for every target of this note; no new compilation or kernel replay was run for this audit. `mfg.py coherence` reported no statement-specific warnings and the same `disguised_theorems` check on these declarations' exported closures returned none. The command did report an out-of-date `docs/ledger.csv` and the project-wide count of 459 upstream declarations lacking notes. Those are bookkeeping findings, not extra premises or a mathematical refutation; no ledger was changed.

The compact-support/density, scalar-dual identification, and weak compactness of L¹ traps do not occur in these targets. Every differentiation or Rademacher argument used here takes place in finite-dimensional real Euclidean spaces; the bounded-continuous-function spaces, where used, have their standard complete uniform norm. There is no unsupported Banach-valued differentiation claim. Source files were read independently, and no other system's comparison of this note was consulted. This comparison changes no statement or audit record. The completed file is checked with `mfg.py audit-form`.
