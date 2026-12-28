# Fidelity Audit: `ABGU-Lagrangian-Growth`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), Assumption 3 (`assump:L-growth`, "Growth Conditions on the Lagrangian", lines 959–965).

- Object: Hamiltonian $H : [0, 1] \times \mathbb{R} \to \mathbb{R}$, with Lagrangian $L$ and velocity derivative $D_v L$ determined from $H$.
- Constants: there exist $c > 0$ and $l > 1$.
- Bound: for all $(x, v) \in [0, 1] \times \mathbb{R}$, $|D_v L(x, v)| \le c |v|^{l - 1} + c$.

## Binder and hypothesis table

Declarations audited: `RankingMFPChallenge.HypothesisLGrowth`, `RankingMFPChallenge.HypothesisLGrowth.mk`, `RankingMFPChallenge.HypothesisLGrowth.c`, `RankingMFPChallenge.HypothesisLGrowth.l` (in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`, identical to `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `H : ℝ → ℝ → ℝ` | source | Hamiltonian $H(x, p)$ determining $D_v L$ in Assumption 3. |
| `c : ℝ` | source | Growth constant $c$ from Assumption 3. |
| `l : ℝ` | source | Growth exponent $l$ from Assumption 3. |
| `c_pos : 0 < c` | source | Positivity $c > 0$ from Assumption 3 (line 960). |
| `one_lt_l : 1 < l` | source | Exponent lower bound $l > 1$ from Assumption 3 (line 960). |
| `bound : ∀ x ∈ Icc (0 : ℝ) 1, ∀ v : ℝ, abs (DvL H x v) ≤ c * (abs v) ^ (l - 1) + c` | source | Polynomial growth bound on $D_v L$ on $[0, 1] \times \mathbb{R}$ from Assumption 3 (lines 962–964). |

## Definition verdicts

- **Body:** PASS. All five fields match Assumption 3 (`assump:L-growth`, lines 959–965) verbatim, with `DvL H x v` computed from `H`.
- **Carrier / type:** PASS. `HypothesisLGrowth (H : ℝ → ℝ → ℝ) : Type` bundles the witnesses `c, l : ℝ` together with their ranges and the bound, following the project's bundled-hypotheses convention for paper challenges (`plan.md` section 2).
- **Well-definedness / independence of representatives:** PASS. Depends only on `H` restricted to `[0, 1] × ℝ` (via `DvL H x v`), independent of values outside `[0, 1] × ℝ`.
- **Characterization vs. consistency:** PASS. Nonemptiness of `HypothesisLGrowth H` is logically equivalent to Assumption 3 for $H$.
- **Vacuity, junk values, and arbitrary choices:** PASS. Because `1 < l`, `l - 1 > 0`, so `|0| ^ (l - 1) = 0` in Mathlib with no `0 ^ 0` or negative-exponent ambiguity. Under Assumption 1 (`HypothesisH`), `DvL H x v` is an honest derivative everywhere on `[0, 1] × ℝ`. Non-vacuous: for $H(x, p) = p^2 / 2$, $D_v L(x, v) = v$, so $c = 1, l = 2$ satisfies all fields. No `Classical.choose` is used.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Lagrangian-Growth.md` matches both Assumption 3 in `main.tex` and `RankingMFPChallenge.HypothesisLGrowth` in every detail.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Lagrangian-Growth`.
