# Fidelity Audit: `ABGU-Reconstructed-Value`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), equation `solutions` in Lemma 2.4 (lines 498–506; also announced at lines 351–352).

- Given time horizon $T > 0$, Hamiltonian $H : [0, 1] \times \mathbb{R} \to \mathbb{R}$, and classical potential $\varphi \in \mathcal{C}^2(\bar\Omega)$ with $\varphi_x > 0$ on $\bar\Omega$:
- The reconstructed value function $u(t, x)$ normalized by $u(0, 0) = 0$ is
  $$u(t, x) = -\int_0^x F_j(y, -\varphi_t(t, y), \varphi_x(t, y))\,dy - \int_0^t F_m(0, -\varphi_t(s, 0), \varphi_x(s, 0))\,ds.$$

## Binder and hypothesis table

Declaration audited: `RankingMFPChallenge.reconstructU` (in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`, identical to `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `T : ℝ` | standing | Time horizon defining $\bar\Omega = [0, T] \times [0, 1]$ for `FjAlong` and `FmAlong`. |
| `H : ℝ → ℝ → ℝ` | source | Hamiltonian $H(x, p)$ entering $F_j$ and $F_m$. |
| `φ : SpaceTime → ℝ` | source | Potential function $\varphi(t, x)$ from which $u$ is reconstructed (`SpaceTime := ℝ × ℝ`). |
| `z : SpaceTime` | source | Space-time point $z = (t, x)$ where $u(t, x)$ is evaluated. |

## Definition verdicts

- **Body:** PASS. `-(∫ y in (0 : ℝ)..z.2, FjAlong T H φ (z.1, y)) - ∫ s in (0 : ℝ)..z.1, FmAlong T H φ (s, 0)` matches `solutions` (lines 502–503) verbatim, with `z.1 = t`, `z.2 = x`, both minus signs, and evaluation of `FmAlong` at `(s, 0)`. At `z = (0, 0)` both interval integrals vanish, giving `reconstructU T H φ (0, 0) = 0`.
- **Carrier / type:** PASS. `ℝ → (ℝ → ℝ → ℝ) → (SpaceTime → ℝ) → SpaceTime → ℝ` is clean and standard.
- **Well-definedness / independence of representatives:** PASS. For `0 < T` and `z = (t, x) ∈ closedRect T`, the first integral accesses `(t, y) ∈ closedRect T` for `y ∈ [0, x] ⊆ [0, 1]`, and the second accesses `(s, 0) ∈ closedRect T` for `s ∈ [0, t] ⊆ [0, T]`. Thus on `closedRect T`, `reconstructU` depends only on `φ` restricted to `closedRect T` and `H` restricted to `[0, 1] × ℝ`.
- **Characterization vs. consistency:** PASS. Explicit computational formula matching the paper's reconstruction formula uniquely.
- **Vacuity, junk values, and arbitrary choices:** PASS. Bochner `intervalIntegral` returns `0` if an integrand is not interval-integrable, and `FjAlong`, `FmAlong` divide by `0` where `φ_x = 0`. The vault note (lines 19, 29) explicitly discloses this junk-value behavior (with a concrete non-integrable example) and notes that under Assumption 1 (`HypothesisH`) and `IsClassicalPotential` (`φ ∈ C²(Ω̄)` with `φ_x > 0` on `Ω̄`), both integrands are continuous on the closed intervals of integration, so both integrals are honest. No `Classical.choose` is introduced.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Reconstructed-Value.md` matches `RankingMFPChallenge.reconstructU` accurately and transparently documents the Bochner-integral default and its domain of validity.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Reconstructed-Value`.
