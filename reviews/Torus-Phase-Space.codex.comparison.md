# Fidelity comparison: Torus-Phase-Space

Auditor: codex (OpenAI), 13 December 2026. Scope: `PDEBase.Control.TorusPhase`,
`PDEBase.Control.torusPhaseLift`, `PDEBase.Control.torusPhaseProj`; no challenge.

## Source premises reconstructed before reading Lean

The source is Tran, *Hamilton--Jacobi Equations: Theory and Applications* (2021),
bibliography key `tranHamiltonJacobiEquationsTheory2021`.
`literature/books/Tran2021/chapter-periodic.tex:96` defines the flat torus as
ℝⁿ/ℤⁿ. In `chapter-weakkam.tex:17–29`, n is the fixed spatial dimension,
H is C² on 𝕋ⁿ × ℝⁿ, and there exists θ > 0 such that θI ≤ D²ppH ≤ θ⁻¹I
at every position and momentum. Its Legendre Lagrangian L satisfies the analogous
C² and uniform convexity bounds in velocity, after possibly reducing θ.
These are standing assumptions for the dynamics, not prerequisites for the
underlying phase space to exist.

At `literature/books/Tran2021/chapter-weakkam.tex:310–333`, the Euler–Lagrange
initial datum consists of an arbitrary position x and velocity v; time ranges
over all real numbers. Definition 7.8 takes a Radon probability μ on
𝕋ⁿ × ℝⁿ and tests flow invariance against every bounded continuous ψ
(with the flow indexed by every real t). Thus the first factor is a quotient
position and the second an unrestricted real velocity, not a quotient velocity.
There is no restriction to an energy surface or to solutions of a cell problem.
The product carrier itself depends only on n, not H, L, θ, μ, ψ, or t.

The book does not specify a global section of the quotient. A half-open-cell
section is an explicit representation convention, not an extra dynamical
assumption. The note was opened initially to locate its citation; this source
reconstruction is written before opening any Lean or challenge. The local
worktree has no literature directory; the source was read from the shared
checkout's literature tree, identified here by its repository-relative name.

## Binder and hypothesis inventory

Every dimension below is the same n; the auxiliary definitions call it d.
The table includes the subtype fields in the section's range. There is no
project-defined dynamical bundle in the closure of these three definitions.

| Binder or hypothesis | Classification |
| --- | --- |
| `TorusPhase (n : ℕ)`: arbitrary dimension, including 0 | ruled (plan.md section 14, concrete finite-dimensional setting; zero-dimensional verification below) |
| `torusPhaseLift (n : ℕ)` | ruled (plan.md section 14, same dimension convention) |
| `torusPhaseLift (q : TorusPhase n)` | source |
| `q.1`: arbitrary quotient position | source |
| `q.2`: arbitrary real velocity | source |
| `torusPhaseProj (n : ℕ)` | ruled (plan.md section 14, same dimension convention) |
| `torusPhaseProj (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))` | ruled (docs/SPEC_CHANGES.md, 13 December 2026, Chapter 7 batch C; explicit lift/projection convention) |
| `z.1`: arbitrary lifted real position | ruled (docs/SPEC_CHANGES.md, 13 December 2026, Chapter 7 batch C) |
| `z.2`: arbitrary real velocity | source |
| `Cell (d : ℕ)` | typing |
| `Cell.val : Fin d → ℝ` | typing |
| `Cell.property : ∀ i, val i ∈ Ioc 0 (0 + 1)` | ruled (plan.md section 14, adopted hybrid torus with half-open-cell bridge) |
| Coordinate `i : Fin d` in the cell property and quotient | typing |
| `cellEquiv (d : ℕ)` and its torus input | typing |
| `torusSection (d : ℕ) (x : UnitAddTorus (Fin d))` | typing |
| `torusQuotient (d : ℕ) (x : EuclideanSpace ℝ (Fin d))` | typing |

No hypotheses on H, L, θ, differentiability, integrability, or existence of a
flow have been silently discarded: those objects are not parameters of the
source's product space. The source's dimension convention is extended explicitly
to n = 0 in the note. My verification of that extension is direct: both empty
coordinate spaces are singletons, both products are singletons, the cell
predicate has no coordinates to check, and both maps are the unique maps between
these singletons. Thus all carrier, section, projection, and measurability
claims remain true. It also gives a uniform dimension-indexed interface for the
later phase-space definitions. No analytic theorem is generalized here.

## Source against note

The citation is accurate: the product in Definition 7.8 has torus positions and
Euclidean velocities. The earlier flat-torus convention is precisely period
one in each coordinate. The note correctly distinguishes the quotient space
from its lift; it does not impose a preferred representative on the carrier
itself. The section is additional implementation data, explicitly acknowledged
in Fidelity item 2, and authorized by the adopted hybrid model and the batch-C
entry of `docs/SPEC_CHANGES.md:1207`. The owner's decision 1 in
`docs/proposals/TRAN-CH7-STATEMENTS.md:883` confirms the quotient phase space.
No misprint listed in `paper_registry/misprints/Tran2021.md` changes this carrier.

The explanatory example is correct with its stated scope: for V ≠ 0,
L = |v − V|²/2 has zero action exactly at velocity V. A finite invariant
probability on that lifted velocity slice would give a probability on the real
line invariant under all translations after projecting x onto V, which is
impossible by translating equal-length intervals. On the torus Haar × δV
works. The note expressly allows nonminimizing lifted invariant measures such
as δ(0,0); it does not claim that all lifted invariant probabilities are absent.

## Note against Lean and separate definition verdicts

The inspected bodies are `lean/PDEBase/Spec/Control/LagrangianFlow.lean:73`,
`:79`, and `:84`. Their only project prerequisites here are the cell equivalence,
section, and quotient at `lean/AnalysisBase/Spec/Domains/Torus.lean:36–52`.
The unrelated flow's `Classical.choose` and fallback are not dependencies of
these three bodies.

* **Bodies — PASS.** `TorusPhase` is exactly the product stated in the note.
  The lift applies `torusSection` to the first component and preserves the
  second. The projection applies `torusQuotient` to the first and preserves
  the second. Neither silently exchanges position and velocity.
* **Carriers/types — PASS.** `UnitAddTorus (Fin n)` is the coordinate unit
  torus, canonically ℝⁿ/ℤⁿ, and `EuclideanSpace ℝ (Fin n)` has the Euclidean
  norm. `WithLp.toLp 2` transfers coordinates without changing their values;
  it does not replace the Euclidean metric by a sup norm.
* **Well-definedness independently of input representatives — PASS.** The
  lift takes a quotient point directly. `cellEquiv` is Mathlib's measurable
  equivalence with the half-open unit cell. Its inverse is coordinatewise
  quotienting, as verified in `Mathlib/Analysis/Fourier/AddCircleMulti.lean:148–167`
  in the pinned dependency. Therefore quotient(section(q)) = q. Integer
  translates of a real position have the same projection. Taking the product
  with the unchanged velocity gives proj(lift(q,v)) = (q,v).
* **Characterization — PASS.** The carrier contains all and only torus-position,
  real-velocity pairs. The lift is the unique representative of the position
  in (0,1]ⁿ with the given velocity: two representatives in that cell differing
  by an integer vector coincide coordinatewise. The projection is precisely
  quotienting positions, not selecting a trajectory or an energy shell.
* **Arbitrary choices/junk — PASS.** The section depends on the explicitly
  fixed fundamental cell, as it must. It is not invariant under changing that
  convention as a real-valued map, and no such claim is made. At an integer
  class its coordinate is 1, not 0. There is no arbitrary `Classical.choose`
  witness or default branch in these definitions; the cell representative is
  unique. Periodic evaluation is independent of changing representatives.

Measurability follows by composing the measurable equivalence, subtype
projection and the finite-dimensional coordinate equivalence, then pairing with
velocity. For n ≥ 1 the section is not continuous: quotient positions with
first coordinate 1/k and all others zero converge to the zero quotient, while
the first lifted coordinate tends to 0, whereas that of the lift at zero is 1.
For n = 0 it is continuous. The note's current Statement says exactly this.
The Lean lift docstring at lines 76–78 still says simply “not continuous”; that
sentence needs the qualifier n ≥ 1. This is a documentation defect, not a
restriction or defect of the definition body or the corrected note Statement.

## Vacuity, weak targets, known traps, and mechanical checks

There are no theorem witnesses or constants whose dependency order could hide
a weakening. These are intentionally definitions, not substitutes for existence
or invariance theorems. For every n, `(0,0)` inhabits the phase space. The section
and projection are total for mathematical reasons; no empty existential or
inconsistent bundle is involved. There are no derivatives, integrals, inverses
of potentially singular matrices, or division operations in their relevant
closure. The compact-support, L∞-duality, vector-target, and weak-L¹-compactness
traps do not apply. All binders have elementary geometric meanings.

`mfg.py coherence` was run read-only. It reported one problem:
`book/PDEBase/Control/Torus-Phase-Space.tex` does not match its note. Inspection
shows that the generated book still has the older unqualified “not continuous”
sentence; the note now includes the n = 0 exception. Counterexample to that
older sentence: n = 0 gives a map between singletons, necessarily continuous.
The generated book needs regeneration, outside this audit's permitted edits.
The command also reported the global informational count of 367 upstream
declarations without notes; it printed no zero-argument-Prop warning for these
statements. The inspected closure contains no such proposition. The coherence
command exited 1, so this comparison does not claim that the repository's
coherence gate passes. No build or kernel replay was performed for this textual
fidelity audit, and no other panel comparison was read.

Verdict: PASS

The three definitions and the current note faithfully express the cited phase
space and the recorded representative convention, including the zero-dimensional
case. The stale book rendering and the unqualified lift docstring are documented
above; neither changes the audited definition bodies or the current note.

Form validation: `mfg.py audit-form` passed: “the form is right (PASS).”
