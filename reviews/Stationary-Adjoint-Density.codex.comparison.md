# Fidelity comparison (codex)

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter-weakkam.tex`. Chapter standing
assumptions (lines 17–23): positive finite dimension, unit flat torus,
H in C²(Tⁿ × Rⁿ), and a positive θ with θI ≤ H_pp ≤ θ⁻¹I everywhere.
All space points and momentum vectors are universally quantified.

Lines 1038–1055 fix ε>0 and a smooth periodic viscous cell solution u^ε. The stationary adjoint solves −div(H_p(x,Du^ε)σ)−εΔσ=0 on the torus. It is nonnegative and has integral one; the source asserts uniqueness of this normalized density.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, finite Euclidean dimension, including n = 0 | ruled (plan.md, section 14, explicit Euclidean settings; zero-dimensional check below) |
| H : ℝⁿ → ℝⁿ → ℝ | source |
| ε : ℝ (positive in the source application) | source |
| u : ℝⁿ → ℝ, viscous solution parameter | source |
| σ : ℝⁿ → ℝ, candidate density | source |
| Continuous σ | standing |
| IsPeriodic σ | standing |
| IsPeriodic: every integer vector k and every x, f(x+k)=f(x) | standing |
| Every x: 0 ≤ σ x | source |
| Integral of σ on euclideanCell n is 1 | source |
| φ : ℝⁿ → ℝ, arbitrary test function | source |
| ContDiff ℝ 2 φ | source |
| IsPeriodic φ | source |
| For every such φ: integral of (H_p·Dφ−εΔφ)σ equals zero | source |


Verdict: PASS

At `lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:67` the weak
form has the correct signs: multiplying −div(bσ)−εΔσ=0 by φ gives
∫(b·Dφ−εΔφ)σ=0. The source itself uses this tested equation at
`chapter-weakkam.tex:1080–1084`. There is no accidental plus sign in the
diffusion term, and the mass is normalized on a volume-one cell.

Separate definition verdicts:

- Body: PASS; continuity, periodicity, sign, mass and every C² periodic test are included.
- Carrier/type: PASS; continuous periodic densities rather than an abstract probability measure, as disclosed.
- Representative independence: PASS; integer translations preserve the cell integral and test identity.
- Characterization: PASS as a weak normalized stationary adjoint in the declared smooth positive-viscosity application. The test equation is the distributional adjoint equation, not an energy inequality that would admit unrelated densities. Uniqueness and regularity are separate PDE results, not assumed in this predicate.
- Arbitrary choice/junk: PASS on that domain; no arbitrary choice in the body, and continuity on the compact torus makes σ integrable. For C² u and C² H the drift and the tested integrand are continuous and integrable.

The unrestricted type alone does not guarantee this interpretation. For
H(x,p)=|p|, u=0, ε=1 and σ=1 in dimension one, the gradient default
at p=0 makes the predicate true even though the classical drift is undefined.
The note explicitly describes this example and restricts its mathematical
interpretation. I do not count the raw predicate as characterizing a
classical linearization for nonsmooth inputs. There is no corresponding
loophole for the intended Tonelli Hamiltonian and C² viscous solution.

For H=|p|²/2 and u=0, σ=1 is a genuine density: periodic integration of
Δφ vanishes. In dimension zero the mass condition forces σ=1 and the
weak equation is zero=zero, exactly the stationary adjoint on a singleton.
This also checks nonvacuity and the dimension extension. This is the full
weak definition, not a substitute theorem. The source's word “smooth”
should not be read as an extra C∞ assumption when its H is only C²;
the note correctly identifies the weak class it formalizes.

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
