# Fidelity audit: `AG-Plane`

Verdict: PASS

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Plane.md`
- **Lean declarations:** `CrowdCollision.Plane`, `CrowdCollision.toPlane` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:263,266`; identical copies in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:285,288`)
- **Challenge:** none (definition note)
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Section 2 (`sec:notation`, lines 360–418)
- **Fingerprint:** `e86982f863edb9045bf6e9b33cfd22779d46d8ebb929ebae772285287143b210`

## Premises from the source (before reading Lean)

In Section 2 (`sec:notation`, lines 362–418), the paper works throughout in the two-dimensional Euclidean plane $\mathbb{R}^2$ equipped with:
- Cartesian coordinates $(x, y) \in \mathbb{R}^2$,
- the standard Euclidean norm $|(a, b)| = \sqrt{a^2 + b^2}$ and Euclidean inner product $u \cdot v = u_1 v_1 + u_2 v_2$,
- Euclidean open balls $B_r(x)$ of radius $r > 0$ centered at $x \in \mathbb{R}^2$, and rigid motions / Lipschitz boundary charts of $\mathbb{R}^2$,
- planar Lebesgue measure $\mathcal{L}^2$ and finite $\mathbb{R}^2$-valued Radon measures $\mathcal{M}(\Omega; \mathbb{R}^2)$ whose total variation uses the Euclidean norm on $\mathbb{R}^2$.

No extra hypotheses, restrictions, or parameters qualify $\mathbb{R}^2$. The paper has a single space $\mathbb{R}^2$; any map bridging a product-pair encoding `ℝ × ℝ` (which carries the supremum norm in Mathlib) to `EuclideanSpace ℝ (Fin 2)` is purely a Lean typing/representation bridge.

## Binder and hypothesis table

`CrowdCollision.Plane` takes no binders, hypotheses, or project-defined structures/bundles. `CrowdCollision.toPlane` takes a single argument `(p : ℝ × ℝ)` and uses no project-defined structures/bundles.

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `p : ℝ × ℝ` (argument of `CrowdCollision.toPlane`) | `typing` | Coordinate-pair representation of a point $(x, y) \in \mathbb{R}^2$, needed only to bridge the package's `ℝ × ℝ` coordinate type (supremum norm in Mathlib) to `EuclideanSpace ℝ (Fin 2)` (Euclidean norm) where vector measures or Euclidean isometries are stated. |

## Definition evaluation

Both declarations are checked against the five definition criteria:

1. **Body:**
   - `abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)` unfolds to `WithLp 2 (Fin 2 → ℝ)`, whose norm is $\|(a, b)\| = (|a|^2 + |b|^2)^{1/2} = \sqrt{a^2 + b^2}$ and whose inner product is the standard Euclidean dot product. Exact match.
   - `def toPlane (p : ℝ × ℝ) : Plane := !₂[p.1, p.2]` unfolds to `WithLp.toLp 2 ![p.1, p.2]`, placing `p.1` at index `0` and `p.2` at index `1` with no coordinate swap or sign flip. Exact match.
2. **Carrier or type:**
   - `Plane : Type` (universe `0`, matching `ℝ : Type`). Declaring it as `abbrev` transparently exposes all Mathlib normed, inner-product, metric, topological, and measurable instances of `EuclideanSpace ℝ (Fin 2)`.
   - `toPlane : ℝ × ℝ → Plane` is total on all of `ℝ × ℝ` and bijective onto `Plane`.
3. **Representative independence and well-definedness:**
   - Neither definition takes equivalence-class representatives or quotients; `Plane` is a concrete type and `toPlane` is a canonical pointwise bijection uniquely determined by `(p.1, p.2)`.
4. **Characterization of what the source means (not merely consistency):**
   - `Plane` directly instantiates the Euclidean plane $\mathbb{R}^2$ with norm $|(a, b)| = \sqrt{a^2 + b^2}$, and `toPlane` is the canonical coordinate identification $(x, y) \mapsto (x, y)$ between the package's pair type and `Plane`. Together they characterize the source space without omission or distortion.
5. **Independence of arbitrary choices:**
   - Neither declaration uses `Classical.choose`, division, `fderiv`, `∫`, or any junk/fallback branch. Both are completely constructive and choice-free.

## Comparison checks

- **Source against note:** The note accurately states that `Plane` is $\mathbb{R}^2$ with the Euclidean norm $|(a, b)| = \sqrt{a^2 + b^2}$ and `toPlane` ($\iota$) sends $(x, y) \in \mathbb{R} \times \mathbb{R}$ to $(x, y) \in \text{Plane}$ without restriction, and transparently explains in both Statement and Fidelity why the package splits `ℝ × ℝ` (supremum norm) from `Plane` (Euclidean norm) for `AG-TD2-Measure` and `AG-Lipschitz-Boundary`. Nothing is restricted, generalized, or lost.
- **Note against Lean:** Exact match between the prose note, `MainTheorems.lean:263,266`, and `Spec/Definitions.lean:285,288`. Docstrings match the bodies.
- **Vacuity and junk values:** Non-vacuous (`0 : Plane`, `toPlane (1, 0)` has norm `1`; `toPlane` is bijective on all of `ℝ × ℝ`). No junk values occur.
- **Readability:** Standard mathematical language and idiomatic Mathlib `EuclideanSpace ℝ (Fin 2)` / `!₂[...]` notation.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1162 notes, 0 problems` with zero mechanical warnings for `AG-Plane` (no zero-argument `Prop` definitions in its closure).
