# Fidelity Audit: `ABGU-Test-Potential`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), Definition 1.4 (`def:weak_solution`, line 373) and the following Remark (lines 392–395).

- Setting: closed rectangle $\bar\Omega = [0, T] \times [0, 1]$ with $T > 0$, boundary densities $m_0, m_T$, reference potential $\varphi^0$.
- Admissible test function $\eta$:
  - $\eta \in \mathcal{C}^1(\bar\Omega)$,
  - $\eta_x > 0$ on $\bar\Omega$ (Remark lines 393–395 evaluates $F_m(0, -\eta_t(t, 0), \eta_x(t, 0)) = L(0, 0)$ using $m > 0$ on the boundary, and continuity/boundedness of $F_j[\eta], F_m[\eta]$ on $\bar\Omega$ requires $\eta_x > 0$ on the compact set $\bar\Omega$),
  - $\eta = \varphi^0$ on $\partial\Omega$.

## Binder and hypothesis table

Declarations audited: `RankingMFPChallenge.IsTestPotential`, `RankingMFPChallenge.IsTestPotential.mk` (in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`, identical to `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `T : ℝ` | standing | Time horizon defining $\bar\Omega = [0, T] \times [0, 1]$ and $\partial\Omega$ (theorems supply $0 < T$). |
| `m₀ : ℝ → ℝ` | source | Initial density $m_0$ entering $\varphi^0$. |
| `mT : ℝ → ℝ` | source | Terminal density $m_T$ entering $\varphi^0$. |
| `η : SpaceTime → ℝ` | source | Test potential function $\eta(t, x)$ (`SpaceTime := ℝ × ℝ`). |
| `contDiffOn : ContDiffOn ℝ 1 η (closedRect T)` | source | Stated in Definition 1.4 ($\eta \in \mathcal{C}^1(\bar\Omega)$, line 373). |
| `partialX_pos : ∀ z ∈ closedRect T, 0 < partialX T η z` | source | Stated in Definition 1.4 ($\eta_x > 0$, line 373; evaluated on $\partial\Omega$ in Remark lines 393–395). |
| `boundary : ∀ z ∈ boundaryRect T, η z = phi0 T m₀ mT z` | source | Stated in Definition 1.4 ($\eta = \varphi^0$ on $\partial\Omega$, line 373). |

## Definition verdicts

- **Body:** PASS. All three fields faithfully match the admissible test-function class of Definition 1.4 (`def:weak_solution`, line 373).
- **Carrier / type:** PASS. `η : SpaceTime → ℝ` constrained on `closedRect T` and `boundaryRect T` is clean and standard.
- **Well-definedness / independence of representatives:** PASS. All three fields query `η` only on `closedRect T` and `m₀, mT` only on `[0, 1]` via `phi0`.
- **Characterization vs. consistency:** PASS. Exactly characterizes the test-function class of Definition 1.4.
- **Vacuity, junk values, and arbitrary choices:** PASS. Non-vacuous: for any $T > 0$ and $(m_0, m_T)$ satisfying Assumption 2 (`HypothesisData`), $\varphi^0$ itself satisfies all three fields since $\varphi^0_x(t, x) = \frac{T - t}{T} m_0(x) + \frac{t}{T} m_T(x) > 0$ on $\bar\Omega$. Under $T > 0$ and `HypothesisData`, `partialX` and `phi0` are honest with no junk values. No `Classical.choose` is used.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Test-Potential.md` accurately matches both Definition 1.4 in `main.tex` and `RankingMFPChallenge.IsTestPotential`, and transparently flags for the author whether $\eta_x > 0$ is meant on the closed rectangle.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Test-Potential`.
