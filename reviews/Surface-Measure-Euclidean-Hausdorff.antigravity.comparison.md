# Audit comparison: `Surface-Measure-Euclidean-Hausdorff`

Verdict: PASS

## Source reconstruction (before reading note and Lean)

- **Source:** Project lemma (`tags: ["project-lemma"]`) connecting Evans and Gariepy (2015), §2.1 Definition 2.1 and §2.2 Theorem 2.5 ($\mathcal{H}^n = \mathcal{L}^n$ on $\mathbb{R}^n$ with normalization $\alpha(n)/2^n = \omega_n / 2^n$), with Mathlib's `Measure.euclideanHausdorffMeasure n` (`μHE[n]`), which is defined by normalizing `μH[n]` so that it agrees with Lebesgue measure on $\mathbb{R}^n$.
- **Proof sketch (for project lemma, `plan.md` section 7):** Both `surfaceHausdorff n` and `μHE[n]` on $\mathbb{R}^{n+1}$ are scalar multiples of `μH[(n : ℝ)]`, with constants $\omega_n / 2^n$ and `(μH[n] (unit cube in ℝ^n))⁻¹` respectively. On $\mathbb{R}^n$, both multiples equal Lebesgue measure `volume` (Evans–Gariepy Theorem 2.5 and Mathlib's definition of `μHE[n]`). Evaluating on the unit ball of $\mathbb{R}^n$ (which has positive finite measure) forces the two constants to be equal, hence the two measures coincide on $\mathbb{R}^{n+1}$ for all $n \ge 0$.

## Binder table

Target declaration: `AnalysisBase.Domains.surfaceHausdorff_eq_euclideanHausdorffMeasure` in `Challenges.AnalysisBase.Domains.LipschitzArea`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `(n : ℕ)` | `ruled` | Project lemma (`plan.md` section 7, 22 November 2026; verified by proof sketch above): Hausdorff dimension $n \ge 0$ in ambient space $\mathbb{R}^{n+1}$. |

## Theorem verdicts (constants and witnesses)

- No existential constants or witnesses; exact measure equality `surfaceHausdorff n = (μHE[n] : Measure (Ambient (n + 1)))`.

## Source vs. note vs. Lean

- **Source against note:** Transparently tagged `project-lemma` and states in Fidelity that no source prints this normalization identity, explaining its relation to Evans–Gariepy Theorem 2.5 and Mathlib's `μHE[n]`.
- **Note against Lean:** Matches `surfaceHausdorff_eq_euclideanHausdorffMeasure` in `Challenges.AnalysisBase.Domains.LipschitzArea` verbatim.
- **Vacuity and junk values:** Unconditional identity valid for all $n \in \mathbb{N}$ (including $n = 0$, where both equal counting measure). No partial operations or junk values.

## Mechanical warnings

`mfg.py coherence` reports `1069 notes, 0 problems` and no warnings for `Surface-Measure-Euclidean-Hausdorff`.
