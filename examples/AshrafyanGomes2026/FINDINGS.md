# Findings

Gaps, errors and repairs found while checking the proofs. One entry per finding: where in the
draft, what is wrong or missing, and the repair or counterexample.

Every explicit formula in Sections 3, 4.2 and 6 checked in Lean agrees with the paper.

The authors revised the paper on 21 December 2026, after this formalization, and posted the
revision as arXiv:2611.07837v2. Where a statement changed, the revision brought it to what the
Lean already proved, and the row of that result in `paper_registry/AshrafyanGomes2026.toml` says
so:

- **Example 4.3 and Corollary 5.3.** The unboundedness on a disk is in `L¹`; the version of
  29 November said `W^{1,1}`.
- **Lemma 4.1.** The revision assumes `u ∈ L¹_loc(Ω)`; the version of 29 November assumed
  `u ∈ W^{1,1}(Ω)`.
- **Corollary 6.2.** The revision drops simple connectivity, which the Lean never used.
- **The claim on compactness with a fixed trace** is new in the revision, in the subsection on
  normalization and coercivity, and two later proofs use it.

## Departures from the paper's proofs

- **Proposition 3.2.** The paper diagonalizes `A` and integrates `(λ₁cos²θ + λ₂sin²θ)⁻`. The proof
  here writes `eᵀAe = c + d cos(2θ − φ)` with `c = tr A/2`, `d = √(c² − det A)`, which is the same
  rotation, and then treats the same three cases.
- **Proposition 6.1.** The paper computes `TD²ψ_*` and the equation for `Z` in polar coordinates.
  The proof here computes them in Cartesian coordinates from `∂_xθ = −y/r²`, `∂_yθ = x/r²`. The
  energy uses the polar change of variables, as in the paper.
- **Lemma 4.1** (owner's choice, 2 December 2026). The paper differentiates `TD²u = 0` to third
  order and applies "zero gradient implies constant" to the distributions `u_xx`, `u_yy`. The
  proof here mollifies: on each ball `B_r(c)` with `B_{2r}(c) ⊆ Ω`, `u ⋆ ρₙ` is smooth with
  `TD² = 0`, hence such a polynomial by the classical argument (the same chain: third
  derivatives vanish, `u_xx = u_yy = α`, `u_x = αx + β`, `u_y = αy + γ`); `u ⋆ ρₙ → u` in `L¹`,
  and the polynomials form a closed subspace of `L¹(B_r(c))`. Connectedness then glues the balls.
- **Proposition 4.2, "`q` vanishes on `Γ` by continuity and the zero trace"** (line 862). This
  step needs a trace theorem in the paper's reading. Here, with `W^{1,1}_0` the closure of
  `C_c^∞`, it is proved directly: `∫_Ω ∂_i(qψ) = 0` for every `ψ ∈ C_c^∞(ℝ²)`; near a boundary
  point with `q ≠ 0` this makes `1_Ω` have zero weak gradient, so `1_Ω` is a.e. constant there,
  which fails at a point that is a limit of exterior points. Only that last property of the
  boundary is used (see CONVENTIONS). Not an error in the paper, but the step is longer than
  the paper's one line.
- **Proposition 4.2, maximum principle** (line 868). For `q₀` the paper cites the strong maximum
  principle via `Δq₀ = 2`; here it is the elementary fact that `α/2|x|² + βx + γy + δ` with
  `α ≥ 0`, `(α, β, γ) ≠ 0` has no local maximum. The same argument gives "an affine function
  with zero boundary values vanishes".
- **Corollary 6.2.** The characterization (minima `0`, minimizers `q + 𝒦₀`, all in `𝒜`) holds on
  any bounded open `Ω`; simple connectivity and the Lipschitz property are used only through
  Proposition 4.2.
- **`TD²ψ ∈ 𝓜(Ω; ℝ²)` and the Riesz representation** (Section 5.1). The paper uses the measure
  `TD²ψ` directly. Here `|TD²ψ|(Ω)` is the supremum of pairings (CONVENTIONS), and
  `representsTD2_iff` proves once that it is finite exactly when a finite vector measure, unique
  and with that total variation, represents `TD²ψ`. The proof
  (`RelaxedRepresent`) extends the pairing by Hahn–Banach and uses two theorems of the library,
  `vector_riesz_representation` and `measure_eq_zero_of_test` in `AnalysisBase.FunctionalAnalysis`,
  for existence and uniqueness. They are stated on `EuclideanSpace ℝ (Fin 2)` and are carried to
  `ℝ × ℝ` by the linear homeomorphism `toPlane`.
- **`𝒥 = J` on `𝒜`** (line 1160). The paper identifies `|TD²ψ|(Ω)` with `∫|TD²ψ|`. Here
  `g dx` represents `TD²ψ`, so by uniqueness of the representing measure its mass `∫_Ω|g|` is
  `|TD²ψ|(Ω)`.
- **Lemma 5.1** (lines 1177–1231). The paper extracts weak-* convergent subsequences by
  Banach–Alaoglu. The proof here uses no compactness: `|TD²ψ|(Ω) ≤ liminf |TD²ψₙ|(Ω)` follows
  from the `L¹` continuity of each pairing with a fixed test field, Riesz gives the measure of
  `ψ`, and weak-* convergence of the whole sequence is proved directly: for test fields by `L¹`
  convergence, for continuous fields with compact support by uniform approximation with test
  fields and the uniform mass bound. Closedness of `W^{1,1}_0` is a diagonal argument.
- **Proposition 5.7** (lines 1821–1924). The paper applies Hahn–Banach on `L¹/M`, `M` the closure
  of `{TD²h : h ∈ 𝒱₀}`, and represents the functional through `(L¹(Ω; ℝ²))* = L^∞(Ω; ℝ²)`. Here
  Hahn–Banach extends `s + tg ↦ t·dist(g, M)` from the span of `{TD²h}` and `g`, dominated by
  the Euclidean `L¹` seminorm, so no quotient or closure is needed (the distance to a subspace is
  the distance to its closure). This is the library's `AnalysisBase.Lp.exists_norming_field`: the
  functional is represented by applying the scalar `L¹`–`L^∞` duality to each component, and `|Z| ≤ 1` (Euclidean) is recovered by testing against
  `w (|Z| − 1)⁺ Z / |Z|` with `w > 0` integrable. Attainment of the dual maximum follows from
  the ε-approximants of the infimum.
- **Proposition 5.8** (lines 1942–2047). The proof follows the paper's three steps: the zero-trace
  flux `w·ν = 0`, the Gauss–Green formula applied to the field `S` of `Z`, and the calibration
  `|Z| ≤ 1`. The departures are these.
  - **The bridge to bounded deformation** (`SmoothBD`). The paper writes `w = D^⊥h ∈ BD(Ω)` by
    equation (4.12). Here no BD norm is used: the library's `HasBDDerivative` is checked directly
    for `w = (g₂, −g₁)` on `toPlane '' Ω`, with the signed measures `ε₁₁ = μ₀/2`, `ε₁₂ = −μ₁/2`,
    `ε₂₂ = −μ₀/2` taken from the components of the vector measure `μ` representing `TD²h`
    (`TD²h = (2h_xy, h_xx − h_yy)`). The identity `∫(wᵢ∂ⱼφ + wⱼ∂ᵢφ)/2 = −∫φ dεᵢⱼ` for the four
    pairs `(i, j)` follows from `RepresentsTD2`, the weak gradient of `h` and the symmetry of
    second derivatives. The library's trace theorem `bd_trace_theorem` then applies to `w` on
    `toPlane '' Ω`, with `SmoothPlane` and `SmoothNormal` transporting the Lipschitz boundary, the
    outward normal and arclength (which is the library's surface measure in dimension one).
  - **The weak gradient of `h ∈ W^{1,1}_0`** (`SmoothMeasure`). The paper integrates by parts "in
    `h`" and uses "the zero trace of `h`". Here `W^{1,1}_0` is the closure of `C_c^∞(Ω)`, so
    `∫_Ω(h ∂ψ + g ψ) = 0` for every `C¹` field `ψ` with compact support in the plane (the proof of
    `integral_W110_mul_eq_zero` with `C¹` fields). No trace of `h` appears.
  - **The flux `w·ν = 0`.** The paper tests the Gauss–Green formula with `η ∈ C^∞(Ω̄)`. Here it is
    tested with `φ ∈ C_c^∞(ℝ²)`: since `ε₁₁ + ε₂₂ = 0` and `∫_Ω w·∇φ = ∫_Ω(h_yφ_x − h_xφ_y) = 0`
    (integration by parts in `h` and the symmetry of `φ_xy`), the formula gives
    `∫_Γ φ (γw·ν) ds = 0`, and the fundamental lemma on the finite measure `H¹⌞Γ` gives
    `γw·ν = 0` almost everywhere.
  - **The two Green formulas instead of `S`.** The paper pairs the matrix `S = [[Z₁, −Z₂], [−Z₂,
    −Z₁]]` with `dEw`. Here `Z` is cut off to `Y = χZ`, a `C²` field with compact support equal to
    `Z` on `Ω̄`, and the formula is used for `(i, j) = (1, 1)` with `φ = Y₁` and `(1, 2)` with
    `φ = Y₂`; since `ε₂₂ = −ε₁₁` this is the same pairing `tr(S dEw) = 2Z₁ε₁₁ − 2Z₂ε₁₂`. The
    boundary integrand is `2Z₁a₀ν₀ − Z₂(a₀ν₁ + a₁ν₀)` with `a = γw`, which vanishes from
    `a·ν = 0`, `|ν| = 1` and the natural boundary condition by an algebraic identity
    (`boundary_algebra`), instead of "`Sν` is normal to `Γ`".
  - **The interior term.** `∫_Ω(−2g₂∂_xY₁ + g₂∂_yY₂ − g₁∂_xY₂) = 0` by `C¹` integration by parts in
    `h` three times and the interior equation, which holds in `Ω`, where `Y = Z` (`interior_zero`).
  - **The calibration.** The paper writes `πJ[ψ] ≥ ∫Z·d(TD²ψ)`. Here `|TD²ψ|(Ω)` is the
    supremum of pairings, and `representsTD2_iff` identifies it with the mass of the representing
    measure. `|∫Z·dμ| ≤ |μ|` needs `|Z| ≤ 1` on the whole plane, but `Z` is bounded only on `Ω̄`: the
    cutoff field is truncated to the unit disc, which does not change it on `Ω̄`, where the
    measures live (`measurePairing_le`). The relaxed and dense energies agree on `𝒜` by
    `energyB_eq_energyA`.
- **Theorem 5.5** (lines 1398–1660). The construction is the paper's, with these changes.
  - **Partition of unity.** Built from an increasing sequence of cutoffs `χᵢ` along a compact
    exhaustion of `Ω`, as `φᵢ = χᵢ₊₁ − χᵢ`, which is locally finite in `Ω` up to the boundary.
  - **Mollified measure.** No convolution of a measure is defined. The identity
    `TD²ψ_δ = ρ_δ * μ̃` (line 1452) is used only in dual form: `⟨TD²ψ_δ, Φ⟩ = ⟨TD²ψ, ρ̌_δ ⋆ Φ⟩`
    with `ρ̌_δ(w) = ρ_δ(−w)`, where `ρ̌_δ ⋆ Φ` is again a test field. Evenness of `ρ` is not needed.
  - **Energy bound** (line 1616). The paper bounds `‖M_k‖_{L¹}` through `ρ_δ * |μ̃|` and Tonelli.
    Here `⟨TD²ψ_k, Φ⟩` is moved onto `μ` as the pairing with the single continuous field
    `Σᵢ ρ̌ᵢ ⋆ (φᵢΦ)`, whose Euclidean norm is at most `Σᵢ ρ̌ᵢ ⋆ φᵢ ≤ 1 + η`; the remainders use
    `Σᵢ ℛ_{φᵢ}[ψ] = 0` near the support of `Φ`.
  - **`ψ_k = ψ + Σᵢ φᵢ(ψ_{δᵢ} − ψ)`**, equal to the paper's `Σᵢ φᵢ ψ_{δᵢ}` on `Ω`, so that the
    series converges in `W^{1,1}` directly.
  - **`TD²ψ_k ∈ L¹`**, stated by the paper, is proved: on each open `U ⋐ Ω` the representing
    measure and `TD²ψ_k dx` represent the same distribution, so they agree, and `U ↑ Ω`.
  - The three choices of `δ_{k,i}` (lines 1475–1485) are made at once from a single summable
    error. Convergence of the variations is lower semicontinuity together with
    `|TD²ψ_k|(Ω) ≤ (1 + η)|TD²ψ|(Ω) + η`, as in the paper.
- **Proposition 4.4** (lines 944–1033) and **Proposition 5.2** (lines 1248–1308). The proofs are
  the paper's, with these changes.
  - **One compactness lemma.** The step "`D^⊥zₙ` bounded in `BD`, so `Dzₙ` converges in `L¹`, and
    Poincaré gives convergence in `W^{1,1}`" is proved once (`compactness_W11`) and used for both
    propositions.
  - **Poincaré's inequality** for `W^{1,1}_0` (line 1010, "Poincaré's inequality") is proved:
    for `φ ∈ C_c^∞(Ω)` by the fundamental theorem of calculus along horizontal lines, with
    `‖φ‖_{L¹} ≤ 2R ‖∂ₓφ‖_{L¹}` on `Ω ⊆ {|x| ≤ R}`, then by the closure defining `W^{1,1}_0` and
    uniqueness of weak gradients.
  - **`TD²z = 0` and `z ∈ W^{1,1}_0`** (lines 1015–1020). The paper says "distributional
    convergence". Here the limit of the normalized sequence is put through Lemma 5.1
    (`relaxed_closedness`) with `ψ_b = 0`, which gives `z ∈ ℬ` and `𝒥[z] ≤ liminf 𝒥[zₙ] = 0`, hence
    `TD²z = 0` (`energyB_eq_zero_iff`); `z ∈ W^{1,1}_0` is the closedness of `W^{1,1}_0`.
  - **`P₀` is not shown to be a continuous linear map on `W^{1,1}`.** The proof uses only that
    it is linear, kills `u - P₀u`, and has `P₀z = 0` for an `L¹` limit `z` of functions with
    `P₀zₙ = 0` (continuity of `u ↦ ∫ u q₀` for `L¹` convergence).
  - **Proposition 4.2 with `hext`.** Proposition 4.4 applies `zeroTraceKernel_ae_eq_zero`, which
    needs `frontier Ω ⊆ closure (interior Ωᶜ)`; this is proved from `HasLipschitzBoundary` (the
    point `e⁻¹(y₀ - t e₀)` lies below the graph, for small `t > 0`).
  - **The compact embedding** is the library's `bd_compact_embedding` on `ℝ^{n+1}`, `n = 1`. The
    challenge's `bdNorm`, `symGradVariation` and `HasLipschitzBoundary` on `ℝ × ℝ` are transported
    to it along `toPlane` (`PlaneBridge`): `toPlane` is a measure preserving linear isometry onto
    `EuclideanSpace ℝ (Fin 2)`, a Lipschitz boundary in the challenge's form is one in the
    library's, and the library's total deformation of the transported field is at most
    `symGradVariation`, which is the inequality the compactness needs.
- **Corollary 5.3 and Theorem 5.4** (lines 1310–1385). As in the paper. In Theorem 5.4 the
  minimizing sequence is chosen with `𝒥[ψₙ] < m + 1/(n+1)`, and `liminf 𝒥[ψₙ] ≤ m` is the
  convergence of the bound. For the disk, `ψ + t q₀` with `t = (|C| + ‖ψ‖_{L¹} + 1)/‖q₀‖_{L¹}`
  has `‖ψ + t q₀‖_{L¹} > C`.
