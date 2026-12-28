# Fidelity Audit: `AG-BD-Norm-Identity`

Verdict: PASS

Rechecked on 21 December 2026; the statement is unchanged (moved unchanged to Challenges.Papers.AshrafyanGomes2026.Supplementary).

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §2 (Notation, lines 362–415), §4.2 (lines 698–717), and §4.4, equation `eq:dense_BD_norm` (lines 912–920).

- **Standing assumptions (§2, lines 362–415):**
  - $\Omega \subset \mathbb{R}^2$ is a bounded simply connected domain with Lipschitz boundary $\Gamma = \partial\Omega$.
  - $D f = (\partial_x f, \partial_y f)$ and $D^\perp f = (\partial_y f, -\partial_x f)$.
  - For $w \in L^1(\Omega; \mathbb{R}^2)$, $Ew = (Dw + Dw^\top)/2$ in the sense of distributions.
  - $BD(\Omega) := \{ w \in L^1(\Omega; \mathbb{R}^2) : Ew \in \mathcal{M}(\Omega; \mathbb{R}^{2\times 2}_{\mathrm{sym}}) \}$, where $\mathbb{R}^{2\times 2}_{\mathrm{sym}}$ carries the Frobenius norm, and $\|w\|_{BD(\Omega)} := \|w\|_{L^1(\Omega)} + |Ew|(\Omega)$.
  - $TD^2\psi := (2\psi_{xy}, \psi_{xx} - \psi_{yy})$ in the sense of distributions (§4.2, eq. `eq:TD2_definition_dense`).
- **Explicit premises of `eq:dense_BD_norm` (§4.4, lines 912–920):**
  - $\psi \in W^{1,1}(\Omega)$ with $TD^2\psi \in \mathcal{M}(\Omega; \mathbb{R}^2)$.
- **Conclusion of `eq:dense_BD_norm`:**
  - $D^\perp\psi \in BD(\Omega)$ and
    $$\|D^\perp\psi\|_{BD(\Omega)} = \|D\psi\|_{L^1(\Omega)} + \frac{1}{\sqrt{2}} |TD^2\psi|(\Omega).$$

## 2. Table of binders and hypotheses

The statement `CrowdCollision.bdNorm_perpGrad` uses the paper-package predicates/definitions `HasWeakGrad`, `symGradVariation`, `bdNorm`, `TD2Variation` (all defined in `Papers.AshrafyanGomes2026.Spec.Definitions` and duplicated verbatim in `Challenges.Papers.AshrafyanGomes2026.Supplementary`). Every binder and hypothesis is classified below:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{Ω : Set (ℝ × ℝ)}` | `standing` | Planar domain $\Omega \subset \mathbb{R}^2$ (§2, line 362). |
| `(hΩ : IsOpen Ω)` | `standing` | Openness of the domain $\Omega$ (§2, line 362; strictly weaker than the paper's standing assumption of a bounded simply connected Lipschitz domain, and sufficient because distributional pairings against $C_c^\infty(\Omega)$ require only openness). |
| `{ψ : ℝ × ℝ → ℝ}` | `source` | Scalar stream function $\psi$ (§4.4, line 912). |
| `{g₁ : ℝ × ℝ → ℝ}` | `source` | First weak partial derivative $\partial_x \psi$ of $\psi$ (§4.4, line 912). |
| `{g₂ : ℝ × ℝ → ℝ}` | `source` | Second weak partial derivative $\partial_y \psi$ of $\psi$ (§4.4, line 912). |
| `(hψ : IntegrableOn ψ Ω)` | `source` | $\psi \in L^1(\Omega)$, part of $\psi \in W^{1,1}(\Omega)$ (§4.4, line 912). |
| `(hg₁ : IntegrableOn g₁ Ω)` | `source` | $\partial_x \psi \in L^1(\Omega)$, part of $\psi \in W^{1,1}(\Omega)$ (§4.4, line 912). |
| `(hg₂ : IntegrableOn g₂ Ω)` | `source` | $\partial_y \psi \in L^1(\Omega)$, part of $\psi \in W^{1,1}(\Omega)$ (§4.4, line 912). |
| `(hg : HasWeakGrad Ω ψ g₁ g₂)` | `source` | $(g_1, g_2)$ is the weak gradient $D\psi$ of $\psi$ on $\Omega$, part of $\psi \in W^{1,1}(\Omega)$ (§4.4, line 912). |

## 3. Constants and witnesses in the conclusion

The conclusion is an exact identity with the explicit constant $1/\sqrt{2}$ (`ENNReal.ofReal (1 / √2)`), matching equation `eq:dense_BD_norm` verbatim. There are no unspecified constants or existential witnesses.

## 4. Source against note

- **Setting and generalization:** The paper assumes $\Omega$ is a bounded simply connected Lipschitz domain and $TD^2\psi \in \mathcal{M}(\Omega; \mathbb{R}^2)$. The note and Lean omit boundedness, simple connectedness, Lipschitz boundary, and finiteness of $|TD^2\psi|(\Omega)$, stating the identity in $[0, \infty]$ (`ENNReal`) for any open $\Omega \subseteq \mathbb{R}^2$ and any $\psi \in W^{1,1}(\Omega)$. This is strictly stronger than the paper's statement: whenever $|TD^2\psi|(\Omega) < \infty$, the first conjunct gives $|E(D^\perp\psi)|(\Omega) = 2^{-1/2}|TD^2\psi|(\Omega) < \infty$, hence $D^\perp\psi \in BD(\Omega)$, and the second conjunct gives `eq:dense_BD_norm`.
- **Definitions:**
  - `symGradPairing` is $-\int_\Omega (w_1(\partial_x\sigma_{11} + \partial_y\sigma_{12}) + w_2(\partial_x\sigma_{12} + \partial_y\sigma_{22}))$, matching $\langle Ew, \Sigma \rangle = -\int_\Omega w \cdot \operatorname{div}\Sigma$.
  - `symGradVariation` takes the supremum of `ENNReal.ofReal (symGradPairing ...)` over symmetric $C_c^\infty(\Omega)$ fields with $\sigma_{11}^2 + 2\sigma_{12}^2 + \sigma_{22}^2 \le 1$ (Frobenius norm $\le 1$). By $\Sigma \mapsto -\Sigma$ symmetry, this equals $|Ew|(\Omega)$ in $[0, \infty]$.
  - `TD2Pairing` is $\int_\Omega \psi (2\partial_{xy}\Phi_1 + (\partial_{xx} - \partial_{yy})\Phi_2)$, and `TD2Variation` takes the supremum over $\Phi \in C_c^\infty(\Omega; \mathbb{R}^2)$ with $\Phi_1^2 + \Phi_2^2 \le 1$, matching $|TD^2\psi|(\Omega)$ in $[0, \infty]$.
  - `bdNorm` adds `ENNReal.ofReal (∫ p in Ω, √(w₁ p ^ 2 + w₂ p ^ 2))` to `symGradVariation`, matching $\|w\|_{BD(\Omega)} = \|w\|_{L^1(\Omega)} + |Ew|(\Omega)$.

## 5. Note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-BD-Norm-Identity.md`, the challenge signature in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean`, and the proved theorem signature `CrowdCollision.bdNorm_perpGrad` in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/BDNorm.lean` agree on every binder, hypothesis, and both conjuncts of the conclusion.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous (e.g., $\Omega = (0,1)^2$, $\psi(x,y) = xy$, $g_1(x,y) = y$, $g_2(x,y) = x$, where $|TD^2\psi|(\Omega) = 2$ and $|E(D^\perp\psi)|(\Omega) = \sqrt{2}$).
- **Junk values:** Since $g_1, g_2$ are `IntegrableOn` $\Omega$, $\sqrt{g_1^2 + g_2^2} \le |g_1| + |g_2|$ is `IntegrableOn` $\Omega$, so the Bochner integral `∫ p in Ω, √(g₁ p ^ 2 + g₂ p ^ 2)` is genuine and non-junk. All pairings integrate $L^1$ functions against smooth compactly supported test functions, so all integrals in `symGradPairing` and `TD2Pairing` are genuine.
- **Definitions:** Faithful to the paper's definitions of $D^\perp$, $TD^2$, $Ew$, and $BD(\Omega)$.
- **Readability:** Clear and concise.
- **Weak targets / known traps:** None.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1859 notes, 0 problems` and no warnings for `AG-BD-Norm-Identity` / `CrowdCollision.bdNorm_perpGrad`.
