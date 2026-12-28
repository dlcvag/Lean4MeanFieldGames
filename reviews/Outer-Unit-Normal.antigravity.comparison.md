# Audit comparison: `Outer-Unit-Normal`

Verdict: PASS

Rechecked on 10 December 2026; the statement is unchanged.

## Source reconstruction (before reading note and Lean)

- **Source:** L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, rev. ed. (2015), §4.2–4.3 and §5.8 (Generalized Gauss–Green theorem, Theorem 5.16, `literature/books/foundations/EvansGariepy2015.pdf`).
- **Definition in source:** For a set $\Omega \subseteq \mathbb{R}^{n+1}$ with surface measure $\sigma = \mathcal{H}^n \llcorner \partial\Omega$ (normalized as in Evans–Gariepy §2.1), a Borel-measurable vector field $\nu : \mathbb{R}^{n+1} \to \mathbb{R}^{n+1}$ is an outer unit normal of $\Omega$ when $\|\nu\| = 1$ $\sigma$-a.e. and for every $\varphi \in C_c^1(\mathbb{R}^{n+1}; \mathbb{R}^{n+1})$, $\langle \varphi, \nu \rangle$ is $\sigma$-integrable and
  $$\int_\Omega \operatorname{div} \varphi \, dx = \int_{\partial\Omega} \langle \varphi, \nu \rangle \, d\sigma.$$

## Binder table

Target declarations in `AnalysisBase.Spec.Domains.OuterNormal`:
`euclidDiv` and `IsOuterUnitNormal`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{d : ℕ}` (`euclidDiv`) | source | Euclidean dimension $d$ of $\mathbb{R}^d$. |
| `(φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))` (`euclidDiv`) | source | Vector field whose divergence $\sum_i \partial_i \varphi_i$ is taken. |
| `(x : EuclideanSpace ℝ (Fin d))` (`euclidDiv`) | source | Evaluation point $x \in \mathbb{R}^d$. |
| `{n : ℕ}` (`IsOuterUnitNormal`) | ruled | Ambient Euclidean dimension $n + 1 \ge 1$ matching `boundaryMeasure` and `plan.md` section 14. |
| `(Ω : Set (Ambient (n + 1)))` (`IsOuterUnitNormal`) | ruled | Domain $\Omega \subseteq \mathbb{R}^{n+1}$; openness/boundedness/Lipschitz regularity are left to theorems (`plan.md` section 14). |
| `(ν : Ambient (n + 1) → Ambient (n + 1))` (`IsOuterUnitNormal`) | source | Candidate outer unit normal field $\nu$. |

## Definition verdicts

1. **Body:** PASS. `euclidDiv φ x = ∑ i, fderiv ℝ (fun y => φ y i) x (EuclideanSpace.single i 1)` is the exact Euclidean divergence for differentiable `φ`. `IsOuterUnitNormal Ω ν` requires `Measurable ν`, `∀ᵐ x ∂boundaryMeasure Ω, ‖ν x‖ = 1`, and for every `φ ∈ C_c^1`, `Integrable (fun x => ⟪φ x, ν x⟫) (boundaryMeasure Ω)` and `∫ x in Ω, euclidDiv φ x = ∫ x, ⟪φ x, ν x⟫ ∂boundaryMeasure Ω`.
2. **Carrier or type:** PASS. `euclidDiv` has type `(EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ`; `IsOuterUnitNormal` has type `Set (Ambient (n + 1)) → (Ambient (n + 1) → Ambient (n + 1)) → Prop`.
3. **Well-definedness independent of representatives:** PASS. Depends on `ν` only `boundaryMeasure Ω`-a.e. (among Borel-measurable fields) and on `Ω` through `volume.restrict Ω` and `boundaryMeasure Ω`.
4. **Characterization vs. mere consistency:** PASS. For bounded Lipschitz domains (where the reduced boundary has full $\mathcal{H}^n$-measure in $\partial\Omega$), the divergence-theorem identity uniquely characterizes the outer unit normal $\mathcal{H}^n$-a.e. on $\partial\Omega$.
5. **Arbitrary choice / junk values:** PASS. Inside `IsOuterUnitNormal`, `euclidDiv φ` is evaluated only on `ContDiff ℝ 1 φ` (so `fderiv` is genuine), `HasCompactSupport φ` makes `euclidDiv φ` integrable on `Ω`, and `Integrable (fun x => ⟪φ x, ν x⟫) (boundaryMeasure Ω)` is explicitly required. No `Classical.choose` or division by 0 occurs.

## Coherence warnings

`mfg.py coherence` currently flags `Outer-Unit-Normal: statement depends on Lipschitz-Boundary, but doesn't link to it` and `task BD-DEFINITIONS points to note Bounded-Deformation` (housekeeping items, not mathematical fidelity issues).

## Verdict

Definition verdict: **PASS**. `euclidDiv` and `IsOuterUnitNormal` faithfully formalize the Euclidean divergence and the divergence-theorem characterization of the outer unit normal from Evans–Gariepy §5.8.
