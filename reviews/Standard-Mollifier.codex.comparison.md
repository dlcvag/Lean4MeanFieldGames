# Fidelity comparison (codex)

## Source premises reconstructed before reading the note or Lean

Source: `literature/books/Tran2021/chapter-weakkam.tex`. Chapter standing
assumptions (lines 17–23): positive finite dimension, unit flat torus,
H in C²(Tⁿ × Rⁿ), and a positive θ with θI ≤ H_pp ≤ θ⁻¹I everywhere.
All space points and momentum vectors are universally quantified.

Lines 1177–1186 fix a nonnegative smooth compactly supported Euclidean mollifier ρ, of mass one, rescale it by δ⁻ⁿρ(x/δ) for every δ>0, and convolve the periodic Lipschitz u. Standard unit-ball support convention is made explicit elsewhere in the book (chapter2-HJ.tex, standard mollifier paragraph). No radial symmetry is required by this passage.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, finite Euclidean dimension, including n = 0 | ruled (plan.md, section 14, explicit Euclidean settings; zero-dimensional check below) |
| ρ : ℝⁿ → ℝ | source |
| ContDiff ℝ ∞ ρ | source |
| Every x: 0 ≤ ρ x | source |
| tsupport ρ ⊆ ball 0 1 | source |
| Integral of ρ equals 1 | source |


Verdict: PASS

The body at `lean/PDEBase/Spec/HamiltonJacobi/ViscousAdjoint.lean:82`
now uses **topological support in the open ball**. This agrees with
`appendix-HJ-notions.tex:146–149`, whose ball is expressly open at line 60,
and with the note's mathematical Statement. Compact support follows because
the topological support is closed and bounded in finite dimension. Merely
requiring support in the closed ball would be different: the full-radius
normalized bump has topological support equal to that closed ball. That
counterexample is excluded by the present definition. The repair is recorded
in `docs/SPEC_CHANGES.md`, 13 December 2026, IsStandardMollifier entry.

Separate definition verdicts:

- Body: PASS; smoothness, sign, support and mass are all present, with no radial-symmetry addition.
- Carrier/type: PASS; ordinary scalar functions, with Euclidean volume.
- Representative independence: PASS; no quotient or almost-everywhere representative occurs.
- Characterization: PASS; precisely the appendix's class, rather than a condition merely satisfied by one kernel.
- Arbitrary choice/junk: PASS; no choice operator. Smooth compact support implies integrability, so mass one is a true integral.

A normalized bump supported in the closed radius-1/2 ball witnesses
nonvacuity in positive dimension. In dimension zero the space is a singleton,
volume is one, and ρ=1 meets every condition. This verifies the harmless
zero-dimensional extension directly. The compact-support trap is addressed
by the actual `tsupport` inclusion, not by compactness relative to a restricted
measure. The definition is readable and is the intended full definition;
there is no theorem-sized assertion concealed in it.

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
