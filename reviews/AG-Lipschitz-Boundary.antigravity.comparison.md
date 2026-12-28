# Fidelity audit: `AG-Lipschitz-Boundary`

Verdict: PASS

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Lipschitz-Boundary.md`
- **Lean declaration:** `CrowdCollision.HasLipschitzBoundary` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:272-276`; identical copy in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:294-298`)
- **Challenge:** none (definition note)
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Section 2 (`sec:notation`, lines 362–364), Assumption A2 (`ass:dense_boundary`, lines 611–620), Proposition 4.2 (line 846), Proposition 4.4 (line 946)
- **Fingerprint:** `44ed7bdf597c04c7bbc3b33452159eb667e625e43f33ad4fc6d08712ad89e5b0`

## Premises from the source (before reading Lean)

In Section 2 (lines 362–364) and Assumption A2 (`ass:dense_boundary`, lines 611–620), the paper works on a bounded, simply connected planar domain $\Omega \subset \mathbb{R}^2$ with Lipschitz boundary $\Gamma = \partial\Omega$ (and in Propositions 4.2 and 4.4 on a bounded connected Lipschitz domain), invoking standard Lipschitz-domain theorems such as $BD(\Omega) \hookrightarrow\hookrightarrow L^1(\Omega; \mathbb{R}^2)$ and the BD trace / Gauss–Green formula (Barroso–Fonseca–Toader, Theorems 2.10 and 2.3, cited at lines 921–924 and 1979).

The paper does not print an explicit definition of "Lipschitz boundary"; in standard PDE/GMT usage (e.g., Evans Appendix C.1, Evans–Gariepy §4.2, Barroso–Fonseca–Toader), $\Omega \subset \mathbb{R}^2$ has a (strong) Lipschitz boundary when, for every $x \in \partial\Omega$, there exist a rigid motion $e$ of Euclidean $\mathbb{R}^2$, a Lipschitz function $\varphi : \mathbb{R} \to \mathbb{R}$, and a positive radius $r > 0$ (equivalently a rotated rectangle/cylinder around $x$) such that inside the Euclidean ball $B_r(x)$, after applying $e$, $\Omega$ coincides with the strict epigraph of $\varphi$:
$$e(\Omega \cap B_r(x)) = \{y \in \mathbb{R}^2 : y_1 > \varphi(y_2)\} \cap e(B_r(x))$$
(up to coordinate ordering, which is absorbed into the rigid motion). Boundedness, connectedness, and simple connectivity are separate geometric properties of $\Omega$ rather than part of the boundary-regularity predicate itself.

## Binder and hypothesis table

`CrowdCollision.HasLipschitzBoundary` takes one argument `(Ω : Set (ℝ × ℝ))` and uses no project-defined structure or bundle as a parameter (it refers to `Plane` and `toPlane`, audited in `AG-Plane`, and Mathlib's `frontier`, `AffineIsometryEquiv`, `LipschitzWith`, and `Metric.ball`).

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` | `source` | Planar subset $\Omega \subset \mathbb{R}^2$ (Section 2, line 362; Assumption A2, line 613), represented on `ℝ × ℝ` per the package convention and mapped into Euclidean `Plane` by `toPlane`. |

## Definition evaluation

1. **Body:**
   - `∀ x ∈ frontier Ω, ∃ (e : Plane ≃ᵃⁱ[ℝ] Plane) (φ : ℝ → ℝ) (L : ℝ≥0) (r : ℝ), LipschitzWith L φ ∧ 0 < r ∧ e '' (toPlane '' Ω ∩ Metric.ball (toPlane x) r) = {y : Plane | φ (y 1) < y 0} ∩ e '' Metric.ball (toPlane x) r`.
   - Since `toPlane : ℝ × ℝ → Plane` is a homeomorphism, `x ∈ frontier Ω` matches $x \in \partial\Omega$ in Euclidean $\mathbb{R}^2$.
   - `Metric.ball (toPlane x) r` is the open Euclidean ball $B_r(x)$ of radius $r > 0$.
   - `e : Plane ≃ᵃⁱ[ℝ] Plane` is an affine isometric bijection of $\mathbb{R}^2$. Allowing reflections in addition to rotations does not change the defined class: composing an improper isometry with reflection of the second coordinate $(y_0, y_1) \mapsto (y_0, -y_1)$ yields a proper rigid motion and replaces $\varphi(t)$ by $\varphi(-t)$ with the same Lipschitz constant $L$.
   - Requiring $\varphi$ to be globally $L$-Lipschitz on $\mathbb{R}$ does not restrict the local condition, because any function Lipschitz on a neighborhood of $(e(\iota(x)))_1$ extends to a globally Lipschitz function on $\mathbb{R}$ with the same Lipschitz constant, and only values inside $e(B_r(\iota(x)))$ enter the equality.
   - Using Euclidean balls $B_r(x)$ defines the same class of sets as using rotated cylinders/boxes around $x$.
   - `{y : Plane | φ (y 1) < y 0}` uses 0-based `Fin 2` indexing (`y 0` = first coordinate $y_1$, `y 1` = second coordinate $y_2$), matching $\{y \in \mathbb{R}^2 : \varphi(y_2) < y_1\}$ in the note and matching `AnalysisBase.Domains.HasLipschitzBoundary` (at `n = 1`) via `toPlane`.
2. **Carrier or type:**
   - `Set (ℝ × ℝ) → Prop`, matching the package's `ℝ × ℝ` domain representation, without bundling openness, boundedness, connectedness, or simple connectivity into the boundary-regularity predicate.
3. **Representative independence and well-definedness:**
   - Predicate on sets (no quotient or representative issue). The local charts `(e, φ, L, r)` are existentially quantified, invariant under affine isometries of $\mathbb{R}^2$, and independent of proper vs. improper isometries or ball vs. cylinder chart shapes.
4. **Characterization of what the source means (not merely consistency):**
   - Strictly characterizes strong planar Lipschitz boundaries: it holds for open disks, open squares/polygons, half-planes, and annular sectors, and rules out punctured disks, slit domains (domain on both sides of its boundary), outward cusps, two tangent disks meeting at a point, and non-open sets. For bounded $\Omega$, compactness of $\partial\Omega$ automatically yields a finite cover with uniform Lipschitz constant and positive radius.
   - Note on openness (minor prose observation, not a defect): the note's Statement remarks that "For a set that is not open the displayed equality still has a meaning, but then it is not the usual notion of a Lipschitz domain, and a result that uses it asks that $\Omega$ be open as well." In fact, `HasLipschitzBoundary Ω` is *always false* for any non-open $\Omega$: if $x \in \Omega \setminus \operatorname{int}(\Omega) \subseteq \partial\Omega$, the open right-hand side $\{y : \varphi(y_1) < y_0\} \cap e(B_r(\iota(x)))$ pulls back under the homeomorphism $e \circ \iota$ to an open neighborhood of $x$ contained in $\Omega$, contradicting $x \notin \operatorname{int}(\Omega)$. Thus every set satisfying `HasLipschitzBoundary` is already open (including the vacuous clopen cases $\emptyset$ and $\mathbb{R}^2$).
5. **Independence of arbitrary choices:**
   - No `Classical.choose`, division, `fderiv`, `∫`, or junk/fallback values.

## Comparison checks

- **Source against note:** Faithful. The note makes the paper's unprinted standard Lipschitz-boundary notion explicit, accurately reflects that boundedness, connectedness, and simple connectivity are stated separately in `AG-Dense-Assumptions`, and explicitly calls out the vacuous cases $\Omega = \emptyset$ and $\Omega = \mathbb{R}^2$.
- **Note against Lean:** Exact match between the prose formula, `MainTheorems.lean:272-276`, `Spec/Definitions.lean:294-298`, and the library's `AnalysisBase.Domains.HasLipschitzBoundary` at dimension $2$. Docstrings accurately describe the body.
- **Vacuity and junk values:** Non-vacuous (satisfied by disks, squares, half-planes, annular sectors; falsified by punctured disks, slit domains, cusps, closed disks). No junk values occur.
- **Readability:** Clear, standard mathematical definition matching the library convention.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1162 notes, 0 problems` with zero mechanical warnings for `AG-Lipschitz-Boundary` (no zero-argument `Prop` definitions in its closure).
