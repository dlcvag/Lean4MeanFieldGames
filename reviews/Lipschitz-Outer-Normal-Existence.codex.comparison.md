# Fidelity comparison — Codex

## Source premises reconstructed before reading the note, Lean, or challenge

Sources inspected in the shared checkout at `literature/` (this worktree has no literature directory). Temam–Strang, *Functions of Bounded Deformation*, 1980, printed pp. 9–19: §1.1 assumes a bounded open subset Ω of R^N, with C¹ boundary locally separating Ω onto one side, and arbitrary finite dimension N. The deformation is the distribution e_ij(u)=(∂_j u_i+∂_i u_j)/2. The functions are identified almost everywhere, and each component measure is finite on Ω. The paper's norm uses the sum of the component total variations, so replacement by a tensor norm must be checked, not silently equated. Its rigid-motion claims require connectedness when one global affine motion is meant.

Evans–Gariepy, *Measure Theory and Fine Properties of Functions* (2015), §4.2 p. 151 and §5.3 p. 204: for bounded open U with locally one-sided Lipschitz graph boundary, Rademacher gives the outward unit normal H^{n−1}-almost everywhere. Theorem 5.6 with f=1 yields ∫_U div φ=∫_{∂U}φ·ν dH^{n−1} for every C¹ vector field. The measure is normalized Hausdorff surface measure. The normal depends on U, not on φ, is measurable and unit almost everywhere; its values on exceptional sets and away from the boundary do not matter.

Source reconstruction recorded before inspection of project statements.

## Binder and hypothesis inventory

Rows for a shared definition apply at each occurrence of that definition in the target. Conjuncts are expanded; no project-defined bundle is treated as an opaque hypothesis.

| Binder or hypothesis | Classification | Meaning / reason |
|---|---|---|
| dimension d, or n with d=n+1 | standing | Finite Euclidean dimension; n+1 covers all positive dimensions. |
| Ω ⊆ E | standing | The domain; ambient representatives are ignored outside Ω. |
| E d / Ambient d | typing | Both abbreviate EuclideanSpace ℝ (Fin d), with the Euclidean norm and Lebesgue measure. |
| coordinate index i : Fin d | typing | Coordinate label. |
| coordinate index j : Fin d | typing | Coordinate label. |
| point x : E d | typing | Evaluation/integration variable. |
| coordDeriv: scalar f, direction i, point x | typing | Directional Fréchet derivative in the standard unit coordinate direction. |
| hΩ : IsOpen Ω | standing | Open Lipschitz domain. |
| hb : Bornology.IsBounded Ω | source | Bounded setting, also used in source §4.2/§5.3. |
| ∃ ν, IsOuterUnitNormal Ω ν | source | One outward normal for every test. |
| hL : HasLipschitzBoundary Ω | source | One-sided Lipschitz graph charts; as in Evans–Gariepy Definition 4.4. |
| HasLipschitzBoundary.x : E | source | Every boundary point. |
| HasLipschitzBoundary.hx : x∈frontier Ω | source | Only boundary points need charts. |
| HasLipschitzBoundary.c : LipschitzChart n | source | A chart may depend on the boundary point. |
| LipschitzChart.motion | source | Affine isometry to ℝ×ℝⁿ with its Euclidean norm. |
| LipschitzChart.graph | source | Lipschitz graph function on ℝⁿ. |
| LipschitzChart.lip : ℝ≥0 | source | Finite Lipschitz constant; may vary by chart. |
| LipschitzChart.radius : ℝ | source | Local neighborhood radius. |
| LipschitzChart.lipschitz | source | LipschitzWith lip graph. |
| LipschitzChart.radius_pos | source | Strictly positive radius. |
| LipschitzChart.Fits | source | Image of Ω∩ball is exactly the region above the graph inside the image ball. |
| graphRegion: graph and chart point | typing | {z : graph(z.snd)<z.fst}; no extra assumption. |
| ChartSpace n | typing | WithLp 2 (ℝ×EuclideanSpace ℝ (Fin n)); Euclidean product, not a max norm. |
| ν : E → E | source | A representative of the outward normal. |
| IsOuterUnitNormal.Measurable ν | typing | Choose a globally Borel representative of the surface-a.e. normal. |
| IsOuterUnitNormal.unit: for boundaryMeasure-a.e. x, ‖ν x‖=1 | source | Unit length only on the boundary almost everywhere. |
| IsOuterUnitNormal.φ : E → E | source | Every vector field tested in the divergence theorem. |
| IsOuterUnitNormal.ContDiff ℝ 1 φ | source | C¹ test, preventing fderiv’s nondifferentiable fallback. |
| IsOuterUnitNormal.HasCompactSupport φ | source | Compact support in E, intentionally not required inside Ω. |
| IsOuterUnitNormal.Integrable ⟪φ,ν⟫ | source | Genuine finite boundary integral. |
| IsOuterUnitNormal.divergence_identity | source | ∫Ω div φ=∫∂Ω ⟪φ,ν⟫ with outward sign. |
| euclidDiv: dimension, φ, x and coordinate i | typing | Trace of the derivative in orthonormal Euclidean coordinates. |
| surfaceHausdorff n | standing | (volume of the n-dimensional unit ball / 2^n) times Mathlib μH[n]. |
| boundaryMeasure Ω | standing | Normalized surfaceHausdorff restricted to frontier Ω. |

The chart bundle contains geometric data only: an affine isometry, a scalar Lipschitz graph and its finite constant, a positive radius, and the one-sided graph equality. It does not contain a trace or compactness theorem. Global graph functions cause no local restriction: a local real-valued Lipschitz graph extends globally, and chart balls can be shrunk. The surface coefficient is positive and finite, including n=0 (unit mass and denominator 1). In dimension 3 it gives π/4 times the unnormalized two-dimensional Hausdorff measure; this is the required normalization, not an extra factor in the Green formula. The divergence field is C¹ and compactly supported; its divergence is continuous and compactly supported, hence volume-integrable even without bounded Ω. Boundary integrability is separately required. No nonintegrable integral is used as zero. A Borel representative can be chosen for the Lipschitz graph gradient; arbitrary off-boundary values do not alter any formula.

## Source against note; note against Lean

Evans–Gariepy Definition 4.4 and the remark on p. 151 give the one-sided Lipschitz graph setting and the a.e. outward normal. Theorem 5.16(ii), p. 236, states the normalized Hausdorff-measure divergence theorem for compactly supported C¹ fields, and its final remark explicitly covers open Lipschitz domains. The note’s §§4.2 and 5.8 citations are accurate. The source writes the measure-theoretic boundary in Theorem 5.16 and proves it differs from the reduced boundary by a null set; the note’s description via reduced boundary is equivalent. For Lipschitz domains the topological boundary agrees up to surface-null sets, so the project’s frontier restriction is legitimate.

No boundary finiteness, connectedness, or chart regularity is secretly bundled into `IsOuterUnitNormal`. The explicit boundary integrability requirement is precisely the ordinary meaning of the source’s finite integral. The normalized surface measure has the necessary ω_n/2^n factor; in one dimension it is endpoint counting measure. The outward sign agrees with ∫ div φ=∫φ·ν. `euclidDiv` differentiates the ith component in the ith direction, not the full derivative applied to the wrong basis coordinate.

## Proof sketch, witnesses, and nonvacuity

By Rademacher, each Lipschitz graph g has a Borel gradient almost everywhere. In coordinates (t,z) where Ω is t>g(z), the outward vector is (−1,∇g)/sqrt(1+|∇g|²); transport it by the inverse isometry. The area formula and Fubini give the divergence identity on a chart. The normal vectors agree a.e. on overlaps; choose a Borel partition of a finite chart cover and fill the exceptional/off-boundary set with a fixed vector. This yields a globally Borel ν, unit surface-a.e. The finite cover and bounded domain give finite boundary measure. A smooth partition of unity patches the divergence formula, and compact support/C¹ regularity ensures all integrals are finite. Nothing requires connectedness. In n=0, bounded one-sided graph domains have finitely many endpoints and the assertion follows from the fundamental theorem of calculus.

The witness ν depends only on Ω and may be chosen through chart data, but only its boundary a.e. class is significant. It is selected before the universal field φ, so the identity cannot use a different favorable normal for each test. There is no arbitrary normal sign left after the divergence condition. The result is exactly the normal-existence theorem stated, not merely existence of some unit measurable field.

For Ω=(0,1) in ℝ take ν(0)=−1 and ν(1)=1, extended Borel elsewhere. The identity reads ∫₀¹φ′=φ(1)−φ(0); this is a concrete nonempty witness and checks the sign and normalization. A higher-dimensional ball has the usual radial boundary normal. For Ω=∅, the boundary measure and volume restriction are zero and any Borel ν works, legitimately. No vector-target or weak-L¹ compactness trap arises here.

## Mechanical checks and audit scope

`python3 tools/mfg.py coherence` was run read-only in this worktree. It exited 1 with 28 repository problems. For this note it reported no note-specific problem. These are dependency-link/task-record problems, not extra mathematical hypotheses; they remain unresolved because only this comparison may be changed. No nullary-Prop / disguised-theorem warning was printed for this statement. The global count of 426 unnoted upstream declarations is not a statement-specific disguised hypothesis. I inspected the relevant project predicates and bundles directly as well.

This is a fidelity audit of the declarations and source, not a claim of a new Lean proof or kernel replay. The theorem targets are currently challenge declarations with `sorry`; the definitions are production definitions. I did not read another system’s comparisons, record an audit, or modify a source/note/challenge. The exact requested `audit-form` command is the final form check.

Verdict: PASS — The existence target matches the cited Lipschitz-domain Gauss–Green result, including normalization, orientation and all test hypotheses.
