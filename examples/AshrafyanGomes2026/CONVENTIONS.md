# How the paper is read

Each choice of how the paper's objects are formalized, and each ruling of the owner, with its
date. Every place where the paper says something else is a finding in `../FINDINGS.md`.

## Owner's rulings, 29 November 2026

- `W^{1,1}_0` is the closure of `C_c^∞(Ω)` (below).
- **BD theory is proved in the library**, not assumed: the compact embedding `BD(Ω) ↪ L¹`, the BD
  trace and the Gauss–Green formula on bounded Lipschitz domains, from Temam. The results that use
  them (P4.4, P5.2, C5.3, T5.4, P5.8, and P6.1, P6.3 through P5.8) wait for that work.
- **Order:** the elementary parts first: P3.2, R3.3, the energy identities (4.3)–(4.6) and (4.12),
  L4.1, P4.2, and the explicit computations of Section 6. Then the relaxation (L5.1, T5.5, T5.6)
  and duality (P5.7).

## Readings (proposed 29 November 2026)

- **Plane.** `ℝ²` is `ℝ × ℝ` in every file (the earlier proposal of `EuclideanSpace ℝ (Fin 2)`
  was not used); `x, y` are the coordinates `.1, .2`, partial derivatives are `dx`, `dy`
  (`fderiv` applied to `(1, 0)`, `(0, 1)`), and Lebesgue measure is `volume`. Because `ℝ × ℝ`
  carries the sup norm, Euclidean norms and disks are written out: `euclNorm`, `euclDisk c R`.
  Balls of the sup norm appear only inside proofs.
- **`TD²` as a distribution.** For `ψ ∈ L¹(Ω)` and a test field `Φ ∈ C_c^∞(Ω; ℝ²)`, the pairing is
  `∫_Ω ψ (2∂_{xy}Φ₁ + (∂_{xx} − ∂_{yy})Φ₂)` (line 1112). `TD²ψ ∈ L¹` means a `g ∈ L¹(Ω; ℝ²)` with
  that pairing equal to `∫ g · Φ`.
- **`|TD²ψ|(Ω)`** is the supremum of that pairing over test fields with `|Φ| ≤ 1` (Euclidean norm),
  in `ℝ≥0∞`, as the library's `AnalysisBase.BoundedVariation.variation` does for `Du`. Then
  `𝒳_T(Ω)` is `ψ ∈ W^{1,1}(Ω)` with that supremum finite, and `𝒥[ψ] = π⁻¹ · sup`. A result that
  speaks of the measure itself (weak-* convergence in L5.1, P5.2, T5.5) also states it with a
  finite vector measure representing the pairing, as `HasBVGradient` does. Equality of the two
  readings is the Riesz representation theorem, proved once.
- **`W^{1,1}(Ω)`** is `MemW11`: `u` and a weak gradient `(g₁, g₂)` integrable on `Ω`, tested against
  `C_c^∞(Ω)`, stated in the challenge with Mathlib only. (The proposal of 29 November to use the
  library's `MemW1pOn` was not taken, since a paper's challenge may not import the library.)
- **`W^{1,1}_0(Ω)`** is the `W^{1,1}` closure of `C_c^∞(Ω)`: `u` with weak gradient `g` is in it
  when some `φₙ ∈ C_c^∞(Ω)` have `‖φₙ − u‖_{L¹(Ω)} + ‖Dφₙ − g‖_{L¹(Ω)} → 0` (owner's ruling,
  29 November 2026). It agrees with "zero trace" on a Lipschitz domain, which is what the paper
  says (line 199).
- **Boundary data.** Every result of Sections 4–6 uses the flux `j` and its primitive `j̄` only
  through the lifting `ψ_b`. The statements take `ψ_b` as the datum, and A2–A3 become hypotheses
  on `ψ_b` and `Ω`. Whether `j̄` has a lifting is not stated.
- **Disk.** "`Ω` is a disk" is `∃ c R, 0 < R ∧ Ω = euclDisk c R`, the open Euclidean disk.
- **Lemma 3.1** (proposed 5 December 2026). `F_r(x)` (`influx`) is written in the parametrization
  `y = x + r e(θ)`, `ν = e(θ)`, `ds = r dθ` that the paper's proof uses, with `e(θ) = (cos θ, sin θ)`
  and the Euclidean inner product, so the circle is Euclidean although `ℝ × ℝ` carries the sup
  norm. Assumption A1 is read on compact sets: `v ∈ C¹(Ω)` and, on every compact `K ⊆ Ω`, `Dv` is
  `α`-Hölder and `m` Lipschitz; `m ≥ 0` is assumed as in A1 but not used. The paper's uniformity
  range `0 < r < ρ_K = dist(K, ∂Ω)/2` becomes `0 < r < ρ` for any `ρ > 0` whose closed
  (sup-norm) `ρ`-neighbourhood of `K` lies in `Ω`. `ρ_K` is such a radius, since a point at
  sup-distance `≤ ρ_K` from `K` is at Euclidean distance `≤ √2 ρ_K < 2ρ_K`; and the form also
  covers `Ω = ℝ²`, where `dist(K, ∂Ω)` is undefined.
- **Section 4.3** (proposed 7 December 2026). `P₀` is stated on the disk only (`diskProj`); off
  disks it is `0` by definition and the normalization is the identity. Since 20 December 2026
  equation (4.16) is also stated for `kernelProj` on any set (`normalization_invariance`,
  `normalization_energy`), and the assertion of Proposition 4.4 that `P₀` is a continuous linear
  projection onto `𝒦₀` is `kernelProj_isProjection`: continuity is the bound
  `‖P₀u‖_{W^{1,1}} ≤ C ‖u‖_{L¹}`, and "projection" is `P₀u ∈ 𝒦₀` with `P₀q = q` a.e. for
  `q ∈ 𝒦₀`. Example 4.3 states that the
  `L¹` norm of `ψ_n` tends to infinity, which implies the paper's `W^{1,1}` claim.
- **`BD(Ω)`** (proposed 7 December 2026). `|Ew|(Ω)` (`symGradVariation`) is the supremum of
  `-∫_Ω w · div Σ` over symmetric `Σ ∈ C_c^∞(Ω)` with Frobenius norm at most `1`, in `[0, ∞]`, and
  `‖w‖_BD = ∫_Ω |w| + |Ew|(Ω)` with the Euclidean norm of `w`. `D^⊥ψ = (ψ_y, -ψ_x)` (line 374) is
  `(g₂, -g₁)` for the weak gradient `(g₁, g₂)`.
- **Lipschitz boundary in Proposition 4.2 and Corollary 6.2** (proposed 2 December 2026). The
  proofs use the Lipschitz property only through `hext : frontier Ω ⊆ closure (interior Ωᶜ)`
  (every boundary point is a limit of exterior points), which every Lipschitz domain satisfies,
  so the statements take `hext` instead: they are stronger than the paper's. Without some such
  condition Proposition 4.2 is false (a punctured disk has `𝒦₀ = span{q₀}`, as points have zero
  `W^{1,1}`-capacity in the plane). Simple connectivity is not used.
- **Lemma 4.1** takes `u ∈ W^{1,1}(Ω)` as in the version of 29 November 2026, and, since the
  authors' revision of 21 December 2026, also `u ∈ L¹_loc(Ω)` (`LocallyIntegrableOn`,
  `eq_kernelPoly_of_TD2VanishesOn_loc`), as the revision states.
- **Classes and energies of Corollary 6.2.** `𝒜` (`classA`) is `ψ ∈ W^{1,1}(Ω)` with a density
  `(g₁, g₂) ∈ L¹` of `TD²ψ` and `ψ - ψ_b ∈ W^{1,1}_0(Ω)`; `J[ψ]` (`energyA`) is
  `π⁻¹ ∫_Ω |(g₁, g₂)|` for a density chosen by `Classical.choose` (densities agree a.e.). `ℬ`
  (`classB`) is `ψ ∈ W^{1,1}(Ω)` with `|TD²ψ|(Ω) < ∞` and `ψ - ψ_b ∈ W^{1,1}_0(Ω)`, and
  `𝒥 = π⁻¹ |TD²ψ|(Ω)` (`energyB`, in `ℝ≥0∞`), with `|TD²ψ|(Ω)` the supremum reading above.
  Minimizers are stated as "zero energy", which is the same since both minima are `0`.
- **Polar formulas** of Section 6 are stated in Cartesian coordinates, with the branch
  `sectorAngle α`, `θ = α/2 + arg((x + iy) e^{-iα/2})`, with values in `(α/2 - π, α/2 + π]`, for every
  `0 < α < 2π`; it is smooth on a neighbourhood of the closed sector (corrected 21 December 2026:
  this line said that `Complex.arg` itself is used when `α < π`, which the definition never did).
- **Section 5** (proposed 10 December 2026). Weak-* convergence of `TD²ψₙ` is tested against continuous
  compactly supported fields in `Ω`, through finite vector measures with values in the Euclidean plane
  that represent the pairing (`RepresentsTD2`, `TD2WeakStar`), together with a uniform bound on
  their total variations. Since `C_c(Ω; ℝ²)` is dense in `C₀(Ω; ℝ²)`, that is weak-* convergence in
  `C₀(Ω; ℝ²)*`; without the bound it would be the weaker vague convergence (corrected 12 December
  2026). The Riesz reading `|TD²ψ|(Ω) < ∞`
  iff such a measure exists, with unique measure and total variation `|TD²ψ|(Ω)`, is the target
  `representsTD2_iff`. The `W^{1,1}` norm is `∫|u| + ∫|Du|` with Euclidean `|Du|` (`TendstoW11` sums
  the two components, an equivalent norm). Corollary 5.3 states the unboundedness of `ℬ_M` on a disk in
  `L¹`, which implies it in `W^{1,1}`. `inf_ℬ 𝒥 = inf_𝒜 J` (Theorem 5.6) is stated apart from
  attainment (Theorem 5.4). Lemma 5.1 and Theorems 5.5–5.6 and Proposition 5.7 are stated on any open `Ω`,
  since their proofs use no more; `DenseAssumptions` (A2–A3, with the datum given by `ψ_b`) is used by
  Proposition 5.2, Corollary 5.3 and Theorem 5.4. Proposition 5.8 (added 10 December 2026) reads `ν` as any measurable outward unit normal given by Lipschitz graph charts (`IsOutwardNormal`, equal to the chart normal arclength-almost everywhere, `deriv` being `0` only on a null set) and `ds` as `ℋ¹` on the Euclidean plane (`arclength`), with `∫ Z · d(TD²h)` the pairing with a representing measure; its proof waits for the library's BD trace. Proposition 4.4,
  Proposition 5.2, Corollary 5.3 and Theorem 5.4 depend on the library's BD compact embedding, not yet proved.
