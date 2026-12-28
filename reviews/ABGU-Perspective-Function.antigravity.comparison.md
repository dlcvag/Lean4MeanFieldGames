# Fidelity Audit: `ABGU-Perspective-Function`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), equations `gen_pers_func` and `non-sing pers func` (lines 323–329), Remark 2.1 equation `eq:pers-derivatives` (lines 438–444), Problem 2 (line 337), and Lemma 2.4 (lines 502–503).

- Perspective function (`gen_pers_func`, line 324): $F(x, j, m) = \sup_{p \in \mathbb{R}} (-jp - m H(x, p))$ for $x \in [0, 1]$, $j \in \mathbb{R}$, $m \ge 0$ (equals $m L(x, j/m)$ for $m > 0$).
- Perspective derivatives for $m > 0$ (`eq:pers-derivatives`, lines 441–442):
  - $F_j(x, j, m) = D_v L(x, j/m)$,
  - $F_m(x, j, m) = -D_v L(x, j/m) \cdot (j/m) + L(x, j/m)$.
- Evaluation along a potential $f(t, x)$ on $\bar\Omega$ (lines 337, 502–503): $F_j(x, -f_t(t, x), f_x(t, x))$ and $F_m(x, -f_t(t, x), f_x(t, x))$.

## Binder and hypothesis table

Declarations audited: `RankingMFPChallenge.perspective`, `RankingMFPChallenge.Fj`, `RankingMFPChallenge.Fm`, `RankingMFPChallenge.FjAlong`, `RankingMFPChallenge.FmAlong` (in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`, identical to `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `perspective`, `Fj`, `Fm`: `H : ℝ → ℝ → ℝ` | source | Hamiltonian $H(x, p)$ from `gen_pers_func` and `eq:pers-derivatives`. |
| `perspective`, `Fj`, `Fm`: `x : ℝ` | source | Spatial coordinate $x$ (used on $[0, 1]$). |
| `perspective`, `Fj`, `Fm`: `j : ℝ` | source | Flux argument $j \in \mathbb{R}$. |
| `perspective`, `Fj`, `Fm`: `m : ℝ` | source | Density argument $m$ (meaningful for $m > 0$ in `Fj`, `Fm`, and where the supremum is finite in `perspective`). |
| `FjAlong`, `FmAlong`: `T : ℝ` | standing | Time horizon defining $\bar\Omega = [0, T] \times [0, 1]$ for `partialT` and `partialX`. |
| `FjAlong`, `FmAlong`: `H : ℝ → ℝ → ℝ` | source | Hamiltonian $H(x, p)$. |
| `FjAlong`, `FmAlong`: `f : SpaceTime → ℝ` | source | Potential function $f(t, x)$ on $\bar\Omega$. |
| `FjAlong`, `FmAlong`: `z : SpaceTime` | source | Point $z = (t, x)$ at which $F_j(x, -f_t, f_x)$ or $F_m(x, -f_t, f_x)$ is evaluated. |

## Definition verdicts

- **Body:** PASS. `perspective H x j m := ⨆ p : ℝ, (-(j * p) - m * H x p)` matches `gen_pers_func` (line 324); `Fj H x j m := DvL H x (j / m)` and `Fm H x j m := -(DvL H x (j / m)) * (j / m) + lagrangian H x (j / m)` match `eq:pers-derivatives` (lines 441–442) verbatim; `FjAlong` and `FmAlong` evaluate `Fj` and `Fm` at `(z.2, -(partialT T f z), partialX T f z)` matching Problem 2 and Lemma 2.4.
- **Carrier / type:** PASS. Real-valued total functions are clean and appropriate for the $m > 0$ classical/test-potential regime of the paper.
- **Well-definedness / independence of representatives:** PASS. `perspective`, `Fj`, `Fm` depend only on the slice `H x : ℝ → ℝ`; for `z ∈ closedRect T`, `FjAlong` and `FmAlong` depend only on `H z.2` and on `f` restricted to `closedRect T`.
- **Characterization vs. consistency:** PASS. All five are explicit computational definitions matching the paper's formulas (`Fj` and `Fm` are defined by `eq:pers-derivatives`, which under Assumption 1 and $m > 0$ equal the partial derivatives of `perspective`).
- **Vacuity, junk values, and arbitrary choices:** PASS. Real `sSup` returns `0` when unbounded above (e.g. `perspective` at $m = 0, j \ne 0$), and Lean's `j / 0 = 0` gives meaningless values for `Fj` and `Fm` at $m = 0$ (and `FjAlong`, `FmAlong` where `f_x = 0`). Both the vault note (lines 19, 21, 30, 41–42) and the Lean docstrings disclose these defaults explicitly with concrete counterexamples; `perspective` enters no target statement, and downstream predicates (`IsClassicalPotential`, `IsTestPotential`) enforce `f_x > 0` on `closedRect T`. No `Classical.choose` is introduced.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Perspective-Function.md` matches all five Lean definitions accurately and thoroughly documents the `sSup = 0` and `j / 0 = 0` defaults and their exact domain of validity.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Perspective-Function`.
