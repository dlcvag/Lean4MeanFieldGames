# Fidelity comparison by codex

## Source premises reconstructed before reading the note or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`,
SHA-256 `c493b0e2e0f7fea4b3a20808b763f4057cdd44aeb08636cffef443bddb5fecf2`,
the registered authors' version. Section 2, lines 360–419, fixes the
Euclidean plane, its Lebesgue measure, boundary Gamma = boundary(Omega),
arclength ds, and the outward unit normal nu, defined arclength almost
everywhere on a Lipschitz boundary. The tangent is (-nu_2, nu_1).
Assumption A2 (lines 611–620) makes Omega a bounded simply connected
Lipschitz domain and takes an integrable signed boundary flux j with
integral zero. Its boundary primitive is fixed up to a chosen additive
constant. A3 (lines 726–740) fixes a W^{1,1} lifting psi_b of that primitive
with distributional TD² psi_b in L¹, where TD² psi = (2 psi_xy,
psi_xx - psi_yy). Zero trace means W^{1,1}_0, and M denotes finite
vector-valued Radon measures. These are source assumptions, not conclusions
inferred from the formalization.

The definition under review should characterize the geometric outward
unit normal at almost every boundary point of each such domain. In local
orthonormal graph coordinates with the domain above y = f(x), this is
(f'(x), -1) / sqrt(1 + f'(x)^2), transported back by the inverse isometry.
It must be independent almost everywhere of the graph chart and of values
assigned off the boundary or at exceptional nondifferentiability points.
The paper does not choose a global chart or prescribe a normal at corners.

## Source against note; note against Lean

Verdict: PASS

The note defines the source's geometric normal, with its almost-everywhere
scope and exceptional values explicitly explained. The source reconstruction
used a graph with the second coordinate vertical; the note and Lean instead
use the first coordinate as vertical. For the epigraph x > phi(s), the
outward vector is (-1, phi'(s)), not (1, -phi'(s)). Its scalar product with
the tangent (phi'(s), 1) is zero. Its length is sqrt(1 + phi'(s)^2).
The inverse LINEAR isometry rotates this vector back; applying the inverse
affine map would incorrectly add a translation, and the code does not do that.

Checked `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:382`
and `:395`, including `Plane` and `toPlane` at lines 285–288. The latter
transfers the product coordinates to a Euclidean metric before taking chart
balls, frontier and Hausdorff measure. In the note's one-based notation
s = (e y)_2; Lean's `(e y) 1` is precisely that coordinate.
`IsOutwardNormal` takes Omega in product coordinates, exactly as its note's
identification of the plane means. The relevant definitions were also
compared textually with their challenge copies and are identical.

The predicate quantifies over every fitting chart, not merely a selected
chart. It does not require the ball's center x to be on the frontier. This
is harmless and agrees with the note: wherever a fitting ball meets the
frontier, that frontier is the graph inside the ball. Away from the frontier
the almost-everywhere condition has no force. The library analogue was
checked in `lean/AnalysisBase/Spec/Domains/OutwardNormal.lean:53`.
No library bundle is imported into this definition; the chart data are
spelled out explicitly.

## Binder and hypothesis table

“Standing” below includes the usual local graph description of a Lipschitz
boundary and the Euclidean outward-normal convention in source Section 2.
These data implement that convention; they are not extra assumptions on a
field in Proposition 5.8.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `chartNormal.e : Plane ≃ᵃⁱ[ℝ] Plane` | standing | Rigid orthonormal graph coordinates. |
| `chartNormal.phi : ℝ → ℝ` | standing | The boundary graph function; the helper formula is total. |
| `chartNormal.y : Plane` | typing | Point at which the helper formula is evaluated. |
| `IsOutwardNormal.Omega : Set (ℝ × ℝ)` | standing | The planar domain. |
| `IsOutwardNormal.nu : Plane → Plane` | standing | Representative of the outward normal. |
| `Measurable nu` | standing | A Borel representative of the a.e. geometric normal; such a representative exists. |
| Universal chart `e` in the predicate | standing | Every rigid chart must describe the same normal. |
| Universal graph `phi` in the predicate | standing | Every Lipschitz graph fitting the boundary. |
| Universal Lipschitz constant `L : ℝ≥0` | typing | Witness recording a finite Lipschitz bound. |
| Universal radius `r : ℝ` | standing | Size of a local graph neighborhood. |
| Universal center `x : ℝ × ℝ` | standing | Location of that neighborhood. |
| `LipschitzWith L phi` | standing | The source's Lipschitz-boundary convention. |
| `0 < r` | standing | Genuine neighborhood. |
| Equality of the transformed domain in the ball with the strict epigraph | standing | Includes the interior side, so fixes the outward sign. |
| A.e. boundary point `y` for `arclength.restrict (frontier (toPlane '' Omega))` | standing | Source normal is specified ds-a.e. on Gamma. |
| `y ∈ Metric.ball (toPlane x) r` | standing | Restricts each chart requirement to where the chart applies. |
| `nu y = chartNormal e phi y` | standing | Characterizing condition for the geometric normal. |
| `Plane = EuclideanSpace ℝ (Fin 2)` | typing | Concrete two-dimensional Euclidean carrier, not the product sup norm. |
| `toPlane.p : ℝ × ℝ` | typing | Coordinate identification with that carrier. |

There is no project-defined structure with further hidden fields in this
closure. The affine isometry type is Mathlib's, not a project bundle.
`arclength` has no explicit binder and is checked in its own comparison.

## Definition verdicts

- **Body: PASS.** The formula is orthogonal to the graph tangent, has unit
  length, and points to the complementary side. The predicate imposes this
  formula in all local charts, using the source's boundary measure.
- **Carrier/type: PASS.** Both vectors and boundary geometry use the
  Euclidean plane. The formula is a total helper on arbitrary functions;
  its use as a normal requires the Lipschitz and fitting hypotheses in the
  predicate. The note explicitly states this scope.
- **Representative independence: PASS.** At differentiability points,
  overlapping charts give the unique unit normal pointing out of the same
  local domain. Rademacher's exceptional parameter sets have zero length;
  Lipschitz graph maps send them to H¹-null sets. A countable chart cover
  then gives equality of any two normal fields boundary-a.e. Modifications
  outside the boundary or on boundary-null sets do not affect the geometric
  meaning, among measurable representatives.
- **Characterization: PASS.** Necessity follows from tangent orthogonality
  and the exterior sign. Conversely, every field satisfying the predicate
  equals that outward normal a.e. on each chart, hence on the whole
  Lipschitz boundary. A countable chart cover and Borel patching construct
  a representative satisfying all charts by their a.e. compatibility;
  existence is not being assumed as a disguised analytic theorem.
- **Arbitrary choice/junk: PASS.** Neither definition uses `Classical.choose`.
  For every real derivative value a, sqrt(1+a²) is at least 1, so inverse
  zero is impossible. `deriv` returns 0 at nondifferentiability points,
  yielding the unit fallback E^{-1}(-1,0); those points are null on a
  Lipschitz graph and the note describes the fallback. For arbitrary
  non-Lipschitz helper inputs no geometric assertion is made.

## Vacuity, readability, warnings and traps

For a flat chart phi = 0 and identity motion, the normal is (-1,0).
On the unit disk the radial boundary normal is a measurable representative
satisfying the predicate; corners on a polygon may receive arbitrary Borel
values. These are mathematical witnesses, not newly compiled Lean proofs.
For a set without any local charts the predicate may impose no boundary
condition, and for empty frontier every measurable field qualifies. The
note expressly discloses this; Proposition 5.8 supplies Lipschitz boundary
and a nonempty open domain through `DenseAssumptions`.

All conditions have ordinary geometric meanings. This is a definition,
not a weaker replacement for the optimality theorem. There is no compact
support, duality, L¹ compactness or infinite-dimensional target issue.
The finite-dimensional Euclidean target is the one required by the source.

`mfg.py coherence` returned `coherence: 1165 notes, 0 problems`, with no
warning for these declarations or their closure and no argument-free
Prop warning. Its sole informational notice concerned 447 upstream
declarations without notes across the project; it was not a warning that
this definition assumes any theorem. No other system's comparison was read.
The source citation and version hash were checked against the registry and
`bibliography/mfgv10_nn.bib:16356`.

## Form and scope verification

Validated this comparison with `mfg.py audit-form`. Only the three requested
comparison files were written. No audit record, approval record, source,
note, Lean file or git metadata was changed.
