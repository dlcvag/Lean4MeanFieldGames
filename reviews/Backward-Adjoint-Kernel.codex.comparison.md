# Fidelity comparison (codex)

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter-weakkam.tex`. Chapter standing
assumptions (lines 17–23): positive finite dimension, unit flat torus,
H in C²(Tⁿ × Rⁿ), and a positive θ with θI ≤ H_pp ≤ θ⁻¹I everywhere.
All space points and momentum vectors are universally quantified.

Lines 1336–1362 fix ε>0, the preceding regularized solution w, and any x₀ on the torus. The adjoint solves −εσ_t−div(H_p(x,Dw)σ)=ε⁴Δσ on the open cylinder and has terminal measure δ_{x₀}. It is positive inside; its mass is one at each interior time. Terminal convergence is weak convergence against continuous periodic tests, not pointwise equality of a density with a Dirac mass.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, finite Euclidean dimension, including n = 0 | ruled (plan.md, section 14, explicit Euclidean settings; zero-dimensional check below) |
| H : ℝⁿ → ℝⁿ → ℝ | source |
| ε : ℝ (positive in the source application) | source |
| w : ℝⁿ × ℝ → ℝ, regularized solution parameter | source |
| x₀ : ℝⁿ, terminal pole | source |
| σ : ℝⁿ × ℝ → ℝ, candidate kernel | source |
| ContinuousOn σ on ℝⁿ × [0,1) | standing |
| Every t in [0,1): spatial periodicity of σ | standing |
| IsPeriodic: every integer vector k and every x, f(x+k)=f(x) | standing |
| Every x and t in [0,1): σ(x,t) ≥ 0 | source |
| IntegrableOn σ on euclideanCell n × (0,1) | standing |
| φ : ℝⁿ × ℝ → ℝ, arbitrary test | source |
| ContDiff ℝ 2 φ | standing |
| Every t: spatial periodicity of φ | standing |
| For every such test: displayed space-time identity with terminal evaluation and initial trace | source |


Verdict: PASS

At `lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:114`, integration
by parts gives ∫σ(εφ_t+b·Dφ−ε⁴Δφ)=εφ(x₀,1)−ε∫σ(x,0)φ(x,0).
Both the time-boundary signs and the powers of ε agree with `eq:sig`.
The initial trace is not prescribed independently; the terminal Dirac
condition determines it through the backward equation. `σ(x,1)` is never
used, so a function-valued density is not wrongly equated to a Dirac measure.
The arbitrary pole is any lift, with no restriction to a chosen cell.

Separate definition verdicts:

- Body: PASS; the complete weak identity, including both time boundaries, matches the note.
- Carrier/type: PASS; continuous densities strictly before terminal time, integrable in space-time, with unrestricted endpoint/outside values.
- Representative independence: PASS; changing the pole by an integer leaves the test evaluation invariant, and changing values at t=1 has no effect on the integrals.
- Characterization: PASS as the weak terminal-value problem on the declared positive-viscosity smooth-drift domain. Spatially and temporally localized smooth periodic tests recover the interior distributional equation. Tests reaching t=1 recover the terminal trace; they are not forced to vanish there. Nonnegativity is part of the class; strict positivity follows for its fundamental solution and is not silently assumed.
- Arbitrary choice/junk: PASS on that domain. σ is expressly space-time integrable. For a regularized solution its spatial gradient is bounded; with C² periodic H the drift is bounded and measurable. The test derivatives are bounded on a compact cell and time strip, so the weighted integrand is integrable. At t=0 the initial product is continuous on the torus. No arbitrary choice is used.

Mass is not missing: taking φ=f(t) reduces the identity to
∫m(t)f'(t)=f(1)−m(0)f(0). Compactly supported f first makes m constant
in the interior; continuity extends that constant to 0, and arbitrary
endpoint tests force it to be 1. The terminal weak trace is encoded, not
asserted by a pointwise formula. The periodized heat kernel for H=|p|²/2,
w=0 and ε>0 witnesses nonvacuity, with diffusivity ε³ in backward time.
In dimension zero σ=1 on [0,1) satisfies the identity by the fundamental
theorem of calculus. This verifies the dimension extension.

At ε=0, σ=0 satisfies the body without a terminal Dirac mass, and arbitrary
nondifferentiable H or w can trigger gradient defaults. The note expressly
excludes these inputs from its source interpretation; the predicate alone
must not be used to infer an adjoint equation for them. This disclosure is
accurate, rather than a concealed junk-value argument. The definition does
not assert existence or uniqueness for arbitrary parameters. The source's
extra argument in D_pH in the mass proof is recorded in
`paper_registry/misprints/Tran2021.md`; the definition follows `eq:sig` itself.

## Checks shared by this comparison

The cited bibliography key is present in `bibliography/mfgv10_nn.bib:16365` and
identifies Tran's book. I checked the supplied LaTeX, not an inventory's paraphrase.
Some line numbers in the note are slightly displaced from this source copy; the
labels and displayed equations identify the intended passages unambiguously.
No other auditor's comparison was read. This is a statement audit, not a proof
certification or a fresh Lean build.

`mfg.py coherence` ran without `--write`. It reported stale generated book text
for Standard-Mollifier, Regularized-Cauchy-Solution, Backward-Adjoint-Kernel and
Stationary-Adjoint-Density, and a stale ledger. It printed no nullary-Prop warning
for these statements. Inspection of the definitions used here also found no
argument-free proposition assumed as a theorem. The generated-file failures are
reported, not repaired: only the requested comparisons may change.

The known traps concerning L∞ duality, vector-valued integration and L¹ weak
subsequence compactness do not occur in these statements. Spatial derivatives
are on finite-dimensional real Euclidean space. Periodic lifts and the cell
(0,1]ⁿ implement the torus convention of `pending_decisions.md`, D1, and
`plan.md` section 14; translation by an integer changes neither a periodic
function nor its derivatives, and cell-boundary changes have measure zero.
No quotient representative is chosen in these predicates.
