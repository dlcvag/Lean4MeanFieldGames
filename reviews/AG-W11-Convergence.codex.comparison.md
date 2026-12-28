# Fidelity comparison: AG-W11-Convergence

## Source premises, recorded before reading the note or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`,
the authors' version identified by `paper_registry/AshrafyanGomes2026.toml`.
The worktree has no literature directory; the source was read from the main
checkout's literature directory. Section 2 (lines 361–405) fixes a bounded,
simply connected planar Lipschitz domain, Lebesgue measure, Sobolev spaces
modulo almost-everywhere equality, and zero trace for W^{1,1}_0.
A2 (lines 611–631) fixes an integrable boundary flux of integral zero and a
boundary primitive with its additive constant fixed. A3 (lines 726–740)
fixes a W^{1,1} lifting psi_b of that trace with distributional TD2 psi_b in L1.
TD2 psi = (2 psi_xy, psi_xx - psi_yy), with Euclidean norm (lines 702–717).

Section 5, Lemma 5.1 (lines 1177–1195), uses strong W^{1,1} convergence of a sequence psi_n to psi. Each term and the limit must be in W^{1,1}; strong convergence means convergence of the L1 norm of the functions and their weak gradients. No trace or energy condition belongs to the definition of convergence itself; those are separate premises of the lemma.

The premises above were written before opening the audited notes, their Lean,
or their challenge. Comparison and verdict follow after that inspection.

## Comparison

Lean: `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:322`.
The note states exactly the existential integrable gradients and convergence
in that definition. These include membership of every term, not merely an
eventual membership condition. There is no extra regularity, zero trace,
energy bound, or assumption of the desired convergence hidden in a bundle.

The source uses the Euclidean gradient norm. If A is the integral of the
absolute function difference plus the Euclidean gradient difference, and B
is the integral written in Lean, then A <= B <= sqrt(2) A. Consequently
A tends to zero iff B does. This is equality of convergence predicates,
not a claim that the two norms have equal numerical values. No endpoint is
lost. On any open planar set, the fundamental lemma identifies both weak
derivatives uniquely almost everywhere. This same proof works without
boundedness or boundary regularity; the general open-set version is used
by the section 5 closedness and recovery results, consistent with plan.md
section 14. The note explicitly describes its total extension to nonopen
sets and does not identify that extension with Sobolev convergence.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| `Ω : Set (ℝ × ℝ)`: planar domain; the Sobolev reading is on open sets | standing |
| `ψs : ℕ → ℝ × ℝ → ℝ`: arbitrary sequence | source |
| `ψ : ℝ × ℝ → ℝ`: proposed limit | source |
| Existential gradient sequence `g₁` | source |
| Existential gradient sequence `g₂` | source |
| Existential limit gradient `h₁` | source |
| Existential limit gradient `h₂` | source |
| `IntegrableOn ψ Ω` | source |
| `IntegrableOn h₁ Ω` | source |
| `IntegrableOn h₂ Ω` | source |
| `HasWeakGrad Ω ψ h₁ h₂` | source |
| Every index `n : ℕ` | source |
| `IntegrableOn (ψs n) Ω` for every n | source |
| `IntegrableOn (g₁ n) Ω` for every n | source |
| `IntegrableOn (g₂ n) Ω` for every n | source |
| `HasWeakGrad Ω (ψs n) (g₁ n) (g₂ n)` | source |
| Limit of the sum of the three L1 distances is zero | source |
| `HasWeakGrad`: scalar function `u` | source |
| `HasWeakGrad`: first component `g₁` | source |
| `HasWeakGrad`: second component `g₂` | source |
| `HasWeakGrad`: every test `φ` satisfying `IsTestFn Ω φ` | source |
| `HasWeakGrad`: x integration-by-parts identity | source |
| `HasWeakGrad`: y integration-by-parts identity | source |
| `IsTestFn`: scalar test function `φ` (each of `Φ₁`, `Φ₂` where applicable) | source |
| `IsTestFn.1`: `ContDiff ℝ ∞ φ` | source |
| `IsTestFn.2.1`: `HasCompactSupport φ` | source |
| `IsTestFn.2.2`: `tsupport φ ⊆ Ω` | source |
| Integration/evaluation variable `p : ℝ × ℝ` | typing |
| `dx`/`dy`: function argument and point argument; coordinate directions `(1,0)` and `(0,1)` | typing |

## Separate definition verdicts

- Body: PASS. Three L1 distances tend to zero, with all required
  integrability and weak derivative identities present.
- Carrier/type: PASS. A predicate on ordinary representatives is appropriate;
  the note states the open-set scope and the behavior outside it. Coordinate
  L1 sums give the same topology as the source's Euclidean norm.
- Independence of representatives: PASS. Changing functions or gradients
  almost everywhere on Ω leaves all integrals and identities unchanged.
  Uniqueness of gradients on open sets makes existential choice immaterial.
- Characterization: PASS. Extract the gradients from Sobolev membership in
  one direction; use the integrability clauses and weak identities in the
  other, then the norm inequalities above. This is an iff characterization,
  not just a sufficient convergence criterion.
- Arbitrary choice/junk values: PASS. No `Classical.choose` or division is
  used. Every distance integrand is integrable. Weak identities multiply
  integrable functions by bounded smooth tests or their derivatives, and
  therefore do not exploit the zero value of a nonintegrable integral.

Vacuity: the constant zero sequence and zero limit satisfy the definition
with all four gradient witnesses zero, on every open Ω. Nonzero fixed
smooth compactly supported functions give further witnesses. Test supports
are required to lie inside Ω, not just to be compact for a restricted
measure. The derivatives are applied only to globally smooth test functions,
so `fderiv` has its intended value. There is no L-infinity duality claim,
abstract vector-space trap, or extraction of a subsequence from L1
boundedness. This is a convergence definition, not a weakened replacement
for the compactness theorem, and all clauses are standard mathematical
conditions.

Verdict: PASS
The note and definition characterize the source's strong W^{1,1}
convergence on its stated domain, including representative independence
and integrability; the norm change does not change convergence.

## Mechanical checks and scope of this audit

`mfg.py coherence` completed with exit code 0: 1168 notes, 0 problems.
Its current exported closure was also checked with the same
`coherence.disguised_theorems` function: no warning for this note, including
no argument-free Prop definition used as an assumed theorem. Generated
proof constants are theorems, not hidden assumptions. No build, proof
certification, audit record, or git write was performed. The source SHA-256
matches the registry, and the bibliography key resolves to the named paper.
No other system's comparison or seeded-test fixture was read.

Form validation: `mfg.py audit-form` passed for all five requested comparisons.
