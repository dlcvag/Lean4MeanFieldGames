# Fidelity audit: Hahn-Banach-Distance-To-Subspace

Auditor: codex. Date: 2026-11-24.

## Source reconstruction recorded before the note body and Lean

Source checked visually: `literature/books/foundations/Friedman1982.pdf`, Theorem 4.8.3, printed p. 152 (PDF p. 80), and the preceding real/complex Hahn-Banach theorem on printed pp. 150-152. The theorem universally quantifies over a normed linear space X, a linear subspace Y (not necessarily closed), and x0 in X such that d=inf_{y in Y}||y-x0||>0. It concludes there exists a continuous scalar-valued linear functional x* on X with x*(x0)=1, ||x*||=1/d, and x*(y)=0 for every y in Y. No completeness or finite dimension is assumed. The surrounding convention permits real or complex spaces. The functional may depend on X,Y,x0; the norm is exactly prescribed by their distance. The proof defines y+lambda x0 |-> lambda on Y+span{x0}, checks its norm is 1/d using an approximating sequence for the infimum, and extends with unchanged norm by Hahn-Banach. Only citation-discovery front matter was exposed before this reconstruction (it included the note summary); the note body and all Lean remained unopened.

## Comparison and binder inventory

Verdict: PASS

The source, note Statement, production declaration in `lean/AnalysisBase/FunctionalAnalysis/BanachComplements.lean:34`, and challenge declaration in `Challenges/AnalysisBase/FunctionalAnalysis/BanachComplements.lean:19` have the same quantifiers and conclusion. In particular neither closedness of Y nor completeness of E has been smuggled in. The source writes the distance as `inf ||y-x0||`; symmetry of the norm and nonemptiness of a subspace identify it with `Metric.infDist x0 Y`. The cited proposed bibliography key exists and names the inspected book, although front-matter `sources` is still empty; the explicit Fidelity citation is independently verifiable.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe levels for `𝕜` and `E` | typing | No mathematical restriction. |
| `𝕜 : Type*` | source | The real or complex scalar field. |
| `E : Type*` | source | Arbitrary normed linear space X. |
| `[RCLike 𝕜]` | standing | Packages the real/complex scalar conventions used on pp. 150-152. |
| `[NormedAddCommGroup E]` | source | Additive normed-space structure of X. |
| `[NormedSpace 𝕜 E]` | source | The compatible scalar action of X. |
| `Y : Submodule 𝕜 E` | source | Arbitrary scalar-linear subspace, containing zero and closed under addition and scalar multiplication. |
| `x₀ : E` | source | The given point. |
| `hd : 0 < Metric.infDist x₀ Y` | source | Exact assumption d>0, equation (4.8.6). |
| Existential `f : StrongDual 𝕜 E` | source | Continuous scalar-linear functional x*. |
| `f x₀ = 1` | source | Source normalization. |
| `‖f‖ = 1 / Metric.infDist x₀ Y` | source | Exact prescribed norm, not just an inequality. |
| Universal `y : E` in the conclusion | source | Every vector of the subspace. |
| Membership hypothesis `y ∈ Y` | source | Source restricts vanishing to Y. |
| `f y = 0` | source | Source annihilation condition. |

There are no project-defined structures in this statement. `Submodule`, `StrongDual`, the scalar and normed-space classes, and `Metric.infDist` are Mathlib notions, not opaque project assumptions.

**Constants and witnesses.** The witness f depends on E, its scalar field, Y and x0, exactly as in Friedman. Its norm is forced to be the reciprocal of their distance. There is no spurious universal choice independent of x0 and no unquantified constant.

**Independent proof sketch and non-vacuity.** On Y+span{x0}, define f0(y+a*x0)=a. Positivity of the distance gives x0 outside Y, so the decomposition is unique. For a nonzero scalar a, the distance inequality implies ||y+a*x0|| >= |a|d, hence ||f0|| <= 1/d. Points y_k in Y with ||x0-y_k|| approaching d give the reverse inequality. Hahn-Banach extends f0 with exactly this norm, for real or complex scalars. E=R, Y={0}, x0=1 satisfies the assumptions with d=1 and f the identity. A nonclosed Y at positive distance also works because the proof only uses the distance, not attainment or closedness.

**Junk values and definition checks.** `Y.zero_mem` proves the infimum is over a nonempty set, its distance is finite (bounded above by ||x0||), and hd makes division safe. No derivative, integral, finite-dimensional default, or arbitrary zero fallback appears. `StrongDual` is the ordinary continuous dual, not an assertion identifying any L-infinity dual with L1. The only existential choice is the intended Hahn-Banach functional. Bodies/carriers/representative independence/characterization/arbitrary-choice checks for project definitions are not applicable because none occurs.

**Readability and strength.** Every hypothesis has ordinary normed-space language. The note retains both exact norm and vanishing on every y in Y, so it states the full printed theorem. There is no weak compactness inference, hidden target-space restriction, or compact-support claim.

**Mechanical warnings.** The read-only `python3 tools/mfg.py coherence` output inspected for this batch has no warning for this declaration and no no-argument Prop warning. Direct inspection finds no project predicate or bundled theorem assumption. No build or audit-recording command was run for this comparison, and no other comparison was read.
