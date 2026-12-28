# Fidelity Audit: `ABGU-Weak-Solution`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: Almadeh, Bakaryan, Gomes, and Ucer, *Ranking Mean-Field Planning Games* (`literature/papers/AlmadehBakaryanGomesUcer2026/main.tex`, SHA-256 `f4f0e3d56445...`), Definition 1.4 (`def:weak_solution`, lines 370–381).

- Setting: time horizon $T > 0$, open rectangle $\Omega = (0, T) \times (0, 1)$, Hamiltonian $H : [0, 1] \times \mathbb{R} \to \mathbb{R}$ with Lagrangian $L$ and perspective derivatives $F_j, F_m$, boundary densities $m_0, m_T$ with reference potential $\varphi^0$.
- A function $\varphi \in BV(\Omega)$ is a weak solution to Problem 2 if:
  1. $D_x \varphi$ is a nonnegative Radon measure on $\Omega$;
  2. In the sense of traces: $\varphi(0, \cdot) = \varphi^0(0, \cdot)$ on $(0, 1)$, $\varphi(T, \cdot) = \varphi^0(T, \cdot)$ on $(0, 1)$, $\varphi(\cdot, 0) \ge 0$ on $(0, T)$, and $\varphi(\cdot, 1) \le 1$ on $(0, T)$;
  3. For every test function $\eta \in \mathcal{C}^1(\bar\Omega)$ with $\eta_x > 0$ and $\eta = \varphi^0$ on $\partial\Omega$,
     $$\int_\Omega \bigl[-F_j(x, -\eta_t, \eta_x)\eta_t + F_m(x, -\eta_t, \eta_x)\eta_x + \eta\eta_x\bigr]\,d\Omega - \biggl[\int_\Omega -F_j(x, -\eta_t, \eta_x)\,D_t\varphi + \int_\Omega F_m(x, -\eta_t, \eta_x)\,D_x\varphi + \int_\Omega \eta\,D_x\varphi + L(0, 0)\int_0^T \varphi(t, 0)\,dt + (L(1, 0) + 1)\int_0^T (1 - \varphi(t, 1))\,dt\biggr] \ge 0.$$

## Binder and hypothesis table

Declaration audited: `RankingMFPChallenge.IsWeakSolution` (in `examples/AlmadehBakaryanGomesUcer2026/lean/Papers/AlmadehBakaryanGomesUcer2026/Spec/Definitions.lean`, identical to `Challenges/Papers/AlmadehBakaryanGomesUcer2026/MainTheorems.lean`).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `T : ℝ` | standing | Time horizon defining $\Omega = (0, T) \times (0, 1)$ (theorems supply $0 < T$). |
| `H : ℝ → ℝ → ℝ` | source | Hamiltonian $H(x, p)$ entering $L$, $F_j$, $F_m$ in Definition 1.4. |
| `m₀ : ℝ → ℝ` | source | Initial density $m_0$ entering $\varphi^0$ and the test class. |
| `mT : ℝ → ℝ` | source | Terminal density $m_T$ entering $\varphi^0$ and the test class. |
| `φ : SpaceTime → ℝ` | source | Candidate $BV(\Omega)$ weak solution (`SpaceTime := ℝ × ℝ`). |

## Definition verdicts

- **Body:** PASS. Every clause and sign matches Definition 1.4 (`def:weak_solution`, lines 370–381) term for term:
  - `IsBVRect T φ μt μx (fun x => phi0 T m₀ mT (0, x)) (fun x => phi0 T m₀ mT (T, x)) φL φR` encodes $\varphi \in BV(\Omega)$ with distributional derivatives $\mu_t, \mu_x$ carried by $\Omega$ and temporal traces equal to $\varphi^0(0, \cdot)$ and $\varphi^0(T, \cdot)$.
  - `∀ A, MeasurableSet A → 0 ≤ μx A` encodes $D_x \varphi \ge 0$.
  - `∀ᵐ t ∂(volume.restrict (Ioo 0 T)), 0 ≤ φL t` and `φR t ≤ 1` encode the lateral one-sided trace inequalities $\varphi(\cdot, 0) \ge 0$ and $\varphi(\cdot, 1) \le 1$.
  - The Minty variational inequality matches lines 375–378 in every term, sign, and coefficient (`lagrangian H 0 0` and `lagrangian H 1 0 + 1`).
- **Carrier / type:** PASS. `ℝ → (ℝ → ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (SpaceTime → ℝ) → Prop` is clean and standard.
- **Well-definedness / independence of representatives:** PASS. `IsBVRect` depends only on the `volume`-a.e. equivalence class of `φ` on `openRect T`, and the Gauss–Green identities determine `μt, μx` uniquely and `φL, φR` uniquely up to a.e. equality on `(0, T)`. Thus `IsWeakSolution` is invariant under changing `φ` on a null set or outside `openRect T`, and depends only on `m₀, mT` on `[0, 1]` and `H` on `[0, 1] × ℝ`.
- **Characterization vs. consistency:** PASS. Existentially quantifying the BV derivative measures and lateral traces (which are uniquely determined by $\varphi$ via `IsBVRect`) characterizes Definition 1.4 faithfully.
- **Vacuity, junk values, and arbitrary choices:** PASS. Under $0 < T$, `HypothesisH`, and `IsTestPotential`, all integrands in the Minty inequality are continuous on the compact `closedRect T` (hence bounded and integrable against both `volume.restrict (openRect T)` and the finite signed measures `μt, μx` carried by `openRect T`), and `φL, φR` are integrable on `(0, T)` by `IsBVRect`. The vault note (line 27) explicitly discloses the Bochner-integral default outside those hypotheses with a concrete counterexample. Non-vacuous: smooth classical solutions such as the stationary example $\varphi(t, x) = (8 - 3x)x/5$ satisfy `IsWeakSolution`. No `Classical.choose` is used.

## Note vs. Lean comparison

The vault note `vault/Papers/AlmadehBakaryanGomesUcer2026/ABGU-Weak-Solution.md` matches `RankingMFPChallenge.IsWeakSolution` in every detail and clearly documents the trace encoding and Bochner-integral conventions.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `ABGU-Weak-Solution`.
