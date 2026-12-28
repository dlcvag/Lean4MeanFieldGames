# Fidelity Audit: `ABGU-Lagrangian-Lower-Bound`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), Assumption 4 (`assump:low_bnd_L`, "Lower bound on the Lagrangian", lines 972–978).

- Object: Hamiltonian $H : [0, 1] \times \mathbb{R} \to \mathbb{R}$, with Lagrangian $L$ determined from $H$.
- Constants: there exist $c > 0$ and $\kappa > 1$ (independent of the constant $c$ in Assumption 3).
- Bound: for all $(x, v) \in [0, 1] \times \mathbb{R}$, $L(x, v) \ge \frac{1}{c} |v|^\kappa - c$.

## Binder and hypothesis table

Declarations audited: `RankingMFPChallenge.HypothesisLLowerBound`, `RankingMFPChallenge.HypothesisLLowerBound.mk`, `RankingMFPChallenge.HypothesisLLowerBound.c`, `RankingMFPChallenge.HypothesisLLowerBound.κ` (in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`, identical to `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `H : ℝ → ℝ → ℝ` | source | Hamiltonian $H(x, p)$ determining $L$ in Assumption 4. |
| `c : ℝ` | source | Constant $c$ from Assumption 4 (independent of Assumption 3's constant). |
| `κ : ℝ` | source | Coercivity exponent $\kappa$ from Assumption 4. |
| `c_pos : 0 < c` | source | Positivity $c > 0$ from Assumption 4 (line 973). |
| `one_lt_κ : 1 < κ` | source | Exponent lower bound $\kappa > 1$ from Assumption 4 (line 973). |
| `bound : ∀ x ∈ Icc (0 : ℝ) 1, ∀ v : ℝ, (abs v) ^ κ / c - c ≤ lagrangian H x v` | source | Coercivity lower bound on $L$ on $[0, 1] \times \mathbb{R}$ from Assumption 4 (lines 975–977). |

## Definition verdicts

- **Body:** PASS. All five fields match Assumption 4 (`assump:low_bnd_L`, lines 972–978) verbatim, with `lagrangian H x v` computed from `H`.
- **Carrier / type:** PASS. `HypothesisLLowerBound (H : ℝ → ℝ → ℝ) : Type` bundles the witnesses `c, κ : ℝ` together with their ranges and the bound, following the project's bundled-hypotheses convention for paper challenges (`plan.md` section 2).
- **Well-definedness / independence of representatives:** PASS. Depends only on `H` restricted to `[0, 1] × ℝ`, independent of values outside `[0, 1] × ℝ`.
- **Characterization vs. consistency:** PASS. Nonemptiness of `HypothesisLLowerBound H` is logically equivalent to Assumption 4 for $H$.
- **Vacuity, junk values, and arbitrary choices:** PASS. `c_pos : 0 < c` prevents division by `0` in `|v| ^ κ / c`, and `one_lt_κ : 1 < κ` ensures `|0| ^ κ = 0` cleanly. Under Assumption 1 (`HypothesisH`), `lagrangian H x v` is an honest finite supremum everywhere on `[0, 1] × ℝ`. Non-vacuous: for $H(x, p) = p^2 / 2$, $L(x, v) = v^2 / 2$, so $c = 2, \kappa = 2$ satisfies all fields. No `Classical.choose` is used.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Lagrangian-Lower-Bound.md` matches both Assumption 4 in `main.tex` and `RankingMFPChallenge.HypothesisLLowerBound` accurately.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Lagrangian-Lower-Bound`.
