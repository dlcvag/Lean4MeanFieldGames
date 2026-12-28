# Fidelity Audit: `ABGU-Rectangle`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), Problem Formulation, line 281.

- Standing domain: for time horizon $T > 0$, the open space-time rectangle $\Omega := (0, T) \times (0, 1)$ (time $t$ first, space $x$ second), its closure $\bar\Omega = [0, T] \times [0, 1]$, and its boundary $\partial\Omega = \bar\Omega \setminus \Omega$.

## Binder and hypothesis table

Declarations audited: `RankingMFPChallenge.SpaceTime`, `RankingMFPChallenge.closedRect`, `RankingMFPChallenge.openRect`, `RankingMFPChallenge.boundaryRect` (in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`, identical to `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `SpaceTime` (no binders) | standing | Ambient space-time plane $\mathbb{R} \times \mathbb{R}$ with time first, space second. |
| `closedRect`: `T : ℝ` | standing | Time horizon $T$ defining $\bar\Omega = [0, T] \times [0, 1]$ (theorems supply $0 < T$). |
| `openRect`: `T : ℝ` | standing | Time horizon $T$ defining $\Omega = (0, T) \times (0, 1)$ (theorems supply $0 < T$). |
| `boundaryRect`: `T : ℝ` | standing | Time horizon $T$ defining $\partial\Omega = \bar\Omega \setminus \Omega$ (theorems supply $0 < T$). |

## Definition verdicts

- **Body:** PASS. `SpaceTime := ℝ × ℝ`, `closedRect T := Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1`, `openRect T := Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) 1`, and `boundaryRect T := closedRect T \ openRect T` match $\bar\Omega$, $\Omega$, and $\partial\Omega$ verbatim for every $T > 0$.
- **Carrier / type:** PASS. `abbrev SpaceTime := ℝ × ℝ` and `ℝ → Set SpaceTime` are clean, idiomatic Mathlib types.
- **Well-definedness / independence of representatives:** PASS. Purely set-theoretic definitions with no quotient or representative dependence.
- **Characterization vs. consistency:** PASS. For $T > 0$, `closedRect T` is the topological closure of `openRect T` and `boundaryRect T` is its exact topological boundary (all four sides including corners).
- **Vacuity, junk values, and arbitrary choices:** PASS. No `Classical.choose` or junk arithmetic. For $T \le 0$, `openRect T = ∅` while for $T = 0$, `closedRect 0 = boundaryRect 0 = {0} × [0, 1]`; both the Statement (line 20) and Fidelity (line 34) disclose this explicitly, and every theorem of the paper assumes $0 < T$.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Rectangle.md` matches all four Lean definitions accurately and clearly notes the $T \le 0$ degeneracy.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Rectangle`.
