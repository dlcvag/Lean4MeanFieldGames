# Fidelity comparison: AG-Relaxed-Compactness

## Source premises reconstructed before reading the note or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`,
Assumptions A2–A3 (lines 611–620 and 726–740), definitions of the relaxed
class and energy (lines 1102–1170), and Proposition 5.2
(`prop:relaxed_dense_compactness`, lines 1248–1308).
The source was read from the shared project's literature directory because
this worktree has no literature directory.

Universally fix a bounded, simply connected planar domain Omega with Lipschitz
boundary, an integrable signed boundary flux j of zero total integral, its
boundary primitive, and one finite-energy lifting psi_b in W^{1,1}(Omega)
whose distributional TD² is integrable and whose trace is that primitive.
Here TD²u = (2 u_xy, u_xx-u_yy). The relaxed class B consists of W^{1,1}
functions with finite vector-measure TD² and u-psi_b in W^{1,1}_0.
The energy is |TD²u|(Omega)/pi. The zero-trace kernel consists of those
W^{1,1}_0 functions annihilated by TD²; P_0 is the prescribed projection
onto that kernel (zero off disks, the q_0 moment projection on disks).

For every sequence psi_n in B with a single finite uniform bound on
|TD²psi_n|(Omega), define psi_hat_n = psi_n-P_0 psi_n. For every n the
normalized function remains in B, has the same distributional TD² and
energy. There exist a strictly increasing subsequence and a limit psi in B
with P_0 psi=0 such that the normalized subsequence converges strongly in
W^{1,1} to psi and the original subsequence's TD² converges weak-* as vector
measures to TD²psi. Off disks normalization is the identity. The subsequence
and limit may depend on the entire sequence, domain and lifting; there is
no universal subsequence or quantitative rate asserted.

## Verdict and correspondence

Verdict: PASS

The note states Proposition 5.2, not merely its normalization lemma. Its
quantifiers and all three invariances agree with the source. Its stated
lifting convention is recorded in `docs/SPEC_CHANGES.md` (10 December 2026,
Section 5 and Proposition 4.4) and `examples/AshrafyanGomes2026/CONVENTIONS.md`.
This convention eliminates j and its primitive as separate parameters; it
does not claim to construct a lifting for arbitrary boundary flux. All the
paper's data are covered. The compactness argument works with any such
finite-energy lifting because it uses only the common trace and the lifting's
finite energy, not an independent regularity property of j.

The bibliography key in the note identifies Ashrafyan and Gomes's 2026
paper in `bibliography/mfgv10_nn.bib`. The registry identifies the authors'
29 November source, later than arXiv v1; the labels and line references
were checked against that local TeX source. No different version was
substituted for it.

The production signature at
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedCompactness.lean:58`
agrees with the challenge at
`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:637`.
The definitions inspected are in that challenge and in
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean`.
The weak-* clause concerns the original subsequence, while strong convergence
concerns the normalized subsequence, exactly as in the paper. The final
non-disk sentence is supplied by the definition of `kernelProj`, as the
note explicitly explains.

## Binder and hypothesis inventory

Rows for predicates below apply at every occurrence, including occurrences
in the conclusion. They expand the sole project-defined structure used by
the statement, `DenseAssumptions`, and the predicates nested in its fields.
Existential witnesses in conclusions are listed separately from assumptions.

| Binder or hypothesis | Classification |
|---|---|
| `Ω : Set (ℝ × ℝ)` | source |
| `ψb : ℝ × ℝ → ℝ`, fixed lifting as datum | ruled (docs/SPEC_CHANGES.md, 10 December 2026, Section 5 and Proposition 4.4) |
| `hA : DenseAssumptions Ω ψb` | source |
| `hA.isOpen` | standing |
| `hA.bounded` | source |
| `hA.connected`, including nonemptiness of the domain | standing |
| `hA.simplyConnected : SimplyConnectedSpace Ω` | source |
| `hA.lipschitz` | source |
| `hA.lifting : ψb ∈ classA Ω ψb` | source |
| `HasLipschitzBoundary`: every boundary point `x` and `x ∈ frontier Ω` | source |
| Chart rigid motion `e`, graph function `φ`, Lipschitz constant `L`, radius `r` | source |
| Chart `LipschitzWith L φ`, `0 < r`, and local equality with the upper epigraph | source |
| `classA` lifting's `MemW11 Ω ψb` | source |
| `classA` density witnesses `g₁`, `g₂` | source |
| `HasTD2Density`: integrability of each density and equality of every test pairing | source |
| `classA` self-trace condition `MemW110 Ω (ψb-ψb)` | typing |
| `ψs : ℕ → ℝ × ℝ → ℝ` | source |
| `hψs`, for every `n : ℕ`, `ψs n ∈ classB Ω ψb` | source |
| `classB`: `MemW11 Ω ψs n` | source |
| `classB`: `TD2Variation Ω (ψs n) < ⊤` | source |
| `classB`: `MemW110 Ω (ψs n-ψb)` | source |
| `hbd`: existential finite uniform variation bound | source |
| Bound witness `M : ENNReal` | source |
| `M < ⊤` | source |
| Every `n : ℕ`, `TD2Variation Ω (ψs n) ≤ M` | source |
| `MemW11`: integrability of the function | source |
| `MemW11`: weak-gradient witnesses `g₁`, `g₂` and their integrability | source |
| `HasWeakGrad`: every smooth compactly supported test `φ` and both integration-by-parts equalities | source |
| `IsTestFn`: `ContDiff ℝ ∞ φ` | source |
| `IsTestFn`: `HasCompactSupport φ` | source |
| `IsTestFn`: `tsupport φ ⊆ Ω` | source |
| `MemW110`: integrable function, integrable gradient witnesses, smooth compactly supported approximating sequence, and convergence of the summed L¹ errors | ruled (docs/SPEC_CHANGES.md, 10 December 2026, adopting CONVENTIONS.md; owner's zero-trace ruling of 29 November 2026 recorded there) |
| `TD2Variation`: test components `Φ₁`, `Φ₂`, their `IsTestFn` conditions and pointwise squared Euclidean norm at most one | source |
| `kernelProj`: disk witnesses `c`, `R`, positive radius and equality `Ω = euclDisk c R` | source |
| Spatial arguments `p`, `x` in representatives, pairings and projections | typing |
| Conclusion's universal `n` and normalized membership in `classB` | source |
| Conclusion's `Φ₁`, `Φ₂`, each with `IsTestFn Ω`, and equality of pairings | source |
| Conclusion's equality of `energyB` | source |
| Conclusion's witness `φ : ℕ → ℕ` | source |
| `StrictMono φ` | source |
| Limit witness `ψ` and membership `ψ ∈ classB Ω ψb` | source |
| `kernelProj Ω ψ = 0` | source |
| `TendstoW11` of the normalized subsequence to `ψ` | source |
| `TendstoW11`: sequence-gradient witnesses `g₁`, `g₂`, limit-gradient witnesses `h₁`, `h₂`, with integrability and weak-gradient identities for each function | source |
| `TendstoW11`: summed L¹ errors tend to zero | source |
| `TD2WeakStar` of the original subsequence to `ψ` | source |
| `TD2WeakStar`: vector-measure witnesses `μs`, `μ` | source |
| `RepresentsTD2`: finite total variation and equality of all smooth test pairings | source |
| `RepresentsTD2`: zero variation on `Ωᶜ`, extending the domain measure by zero | typing |
| `TD2WeakStar`: bound witness `C`, `C < ⊤`, all variations at most `C` | source |
| `TD2WeakStar`: all real test components `Φ₁`, `Φ₂`, continuity of each, compact support of each, and each topological support contained in `Ω` | source |
| `TD2WeakStar`: convergence of each test pairing | source |

The redundant self-trace field of the lifting is automatic: use the zero
smooth sequence and zero gradient for `ψb-ψb`. It adds no analytic premise.
The graph formulation is the usual local definition of a Lipschitz boundary;
its coordinate changes are rigid Euclidean isometries. No compactness
conclusion or assumed BD embedding is hidden in `DenseAssumptions`.

## Definitions, representation and junk-value checks

**Bodies: PASS.** `TD2Pairing` uses the displayed distributional formula with
the factor 2 on the mixed derivative and the correct difference of diagonal
derivatives. `TD2Variation` is its supremum over Euclidean-unit test fields.
The test set is symmetric under negation, so taking `ENNReal.ofReal` of the
pairing rather than its absolute value does not change the supremum.
Finite variation is equivalent by Riesz representation to a finite vector
measure on the open domain. Thus `classB` characterizes the relaxed class,
and `energyB` has the correct factor of pi inverse.

**Carriers: PASS.** Functions on the whole plane represent functions on
Omega. All Sobolev membership and convergence conditions use restricted
Lebesgue measure. The two component absolute values in `TendstoW11` give an
equivalent norm to the Euclidean gradient norm, hence precisely the same
strong topology. Vector measures take values in Euclidean `Plane`; the
product sup norm does not accidentally replace Euclidean variation.

**Independence of representatives: PASS.** All pairings and moments are
invariant under almost-everywhere changes on Omega. Weak gradients are
unique almost everywhere on the open set. The zero-trace approximation
condition is also invariant under these changes. Functions outside Omega
are irrelevant. Measures representing the distribution and vanishing on
the complement are unique, since smooth interior tests determine finite
Radon measures. Pointwise equality `kernelProj Ω ψ = 0` is legitimate: the
output is a globally defined polynomial determined by an integral moment,
not an arbitrary representative of ψ.

**Characterization: PASS.** Smooth compact support explicitly includes
`tsupport ⊆ Ω`. Zero-trace closure agrees with zero trace on these Lipschitz
domains. `TD2WeakStar` includes a uniform total-variation bound, in addition
to continuous compactly supported tests. For any `F ∈ C₀`, approximate it
uniformly by such a test `G`. The pairing error is at most
`(C + |μ|(Ω)) ‖F-G‖∞`; convergence for G therefore gives convergence for F.
Conversely weak-* convergence gives the uniform bound by uniform
boundedness. This is genuine weak-* convergence, not merely vague
convergence. The correction is recorded in `docs/SPEC_CHANGES.md`,
12 December 2026, uniform variation bound in `TD2WeakStar`.

**Choice and fallback values: PASS.** `kernelProj` uses `Classical.choose`
only to select a center and positive radius of a disk. These are unique:
a bounded open Euclidean disk determines its center and radius. The chosen
formula is consequently independent of the witness. On such a disk the
integral of `q₀²` is strictly positive (indeed pi times R⁶ divided by 12).
The numerator is integrable for every W^{1,1} input because q₀ is bounded
on the disk. The zero branch off disks is exactly the source's definition,
not a fallback erasing a conclusion. Pi is nonzero. No `toReal` of infinity
occurs in the target or its definitions.

Classical derivatives occur in pairings only on smooth test functions.
Their derivatives are bounded on their compact supports; multiplication
by integrable ψ is integrable. Weak-gradient and convergence integrals
also have explicit integrability hypotheses. Continuous compactly supported
fields are integrable against finite variation. Thus no nonintegrable
integral or nondifferentiable `fderiv` collapses to zero in the asserted
mathematical content. The unrelated pointwise `TD2` definition is not used
to differentiate a rough Sobolev function here.

## Nonvacuity, proof check and dependencies of witnesses

A concrete admissible instance is the unit disk, zero boundary flux,
`ψb = 0`, and `ψs n = 0`. Take zero gradients, densities, smooth approximants
and representing measures, and `M = 0`. All analytic hypotheses hold and
one can take `φ n = n` and `ψ = 0`. This is a mathematical witness, not a
new Lean compilation claim. Nontrivially, on a disk `ψs n = n q₀` has zero
variation but unbounded W^{1,1} norm; normalization removes exactly that
kernel component. The statement therefore addresses the real obstruction.

The source proof works for the recorded lifting formulation: normalization
preserves the trace and TD²; coercivity gives a uniform W^{1,1} bound;
the rotated weak gradients have bounded BD norm. BD compact embedding
gives a strongly L¹ convergent gradient subsequence. Poincare applied to
differences with zero trace makes the functions Cauchy in L¹ as well.
Completeness and closedness preserve the trace, variation bound and
weak-* limit. Continuity of the moment projection preserves `P₀ψ=0`.
This is also the structure of the inspected production proof.

The subsequence, limit, gradients and representing measures are existential
after the entire input sequence and all domain data. No conclusion demands
that any of these depend on less data than is available. The hypothesis's
bound M is a finite uniform bound, not one bound per n. The resulting
measure bound can use M. There is no extra claimed universal constant,
rate, unique limit or convergence of the whole sequence.

Known traps: compactness does not follow from boundedness in L¹ alone;
the BD bound on rotated gradients supplies it here. The target is finite
dimensional and has the required Euclidean vector norm. No identification
of `(L∞)*` with L¹ is used. Boundary test support is properly interior.
The statement is readable in standard Sobolev/measure terminology and
contains the full source target, with no assumed compactness oracle.

## Mechanical checks and scope

`mfg.py coherence` ran read-only and exited 1 with 1232 project problems,
primarily generated-book mismatches. Its diagnostic for this note was:
`book/Papers/AshrafyanGomes2026/AG-Relaxed-Compactness.tex doesn't match its note`.
That is a generated-output synchronization issue; it does not change the
source, note or Lean signature compared above. No zero-argument Prop warning
or other declaration-specific warning was printed for this statement.
Direct inspection of its definition closure likewise found no such
assumed proposition. The global coherence run is not represented as passing.

No other system's comparison was read. No audit was recorded, no build was
run, and no file other than this comparison was changed. The final comparison
was checked with `mfg.py audit-form`.
