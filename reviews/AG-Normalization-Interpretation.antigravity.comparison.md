# Fidelity Audit: `AG-Normalization-Interpretation`

Verdict: PASS
Rechecked on 15 December 2026; the statement is unchanged.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §4.4, Remark 4.5 (`rem:dense_normalization_interpretation`, lines 1054–1074), with $\widehat\psi := \psi - P_0\psi$ (line 1038) and $q_0(x, y) = \frac{(x - x_0)^2 + (y - y_0)^2 - R^2}{2}$ (line 858).

- **Explicit premises:**
  - $\Omega = B_R(c)$ is an open disk of center $c = (x_0, y_0) \in \mathbb{R}^2$ and radius $R > 0$.
  - $\psi \in W^{1,1}(\Omega)$ (in fact $\psi \in L^1(\Omega)$ suffices for $P_0 \psi$ and uniqueness in $\psi + \mathcal{K}_0$).
- **Conclusions (lines 1056–1066):**
  1. $\int_\Omega \widehat\psi q_0 \, dx\,dy = 0$, $\widehat\psi \in \psi + \mathcal{K}_0$, and among functions in $\psi + \mathcal{K}_0$, $\widehat\psi$ is the unique one (up to a.e. equality) satisfying $\int_\Omega \widehat\psi q_0 \, dx\,dy = 0$.
  2. $D^\perp q_0(x, y) = (\partial_y q_0, -\partial_x q_0)(x, y) = (y - y_0, -(x - x_0))$.

## 2. Table of binders and hypotheses

The note covers two theorems (`CrowdCollision.diskNormalization_unique` and `CrowdCollision.perpGrad_diskGenerator`), using `euclDisk`, `diskProj`, `diskGenerator`, `zeroTraceKernel`, `dx`, `dy`. Every binder and hypothesis is classified below:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(c : ℝ × ℝ)` (both theorems) | `source` | Center $(x_0, y_0)$ of the open disk (Remark 4.5, lines 1056 and 1064). |
| `{R : ℝ}` / `(R : ℝ)` (both theorems) | `source` | Radius $R$ of the disk (Remark 4.5, line 1056). |
| `(hR : 0 < R)` (`diskNormalization_unique`) | `source` | Positivity of radius $R > 0$ (Proposition 4.2, line 852; Remark 4.5, line 1056). |
| `{ψ : ℝ × ℝ → ℝ}` (`diskNormalization_unique`) | `source` | Stream function $\psi$ (Remark 4.5, line 1060). |
| `(hψ : IntegrableOn ψ (euclDisk c R))` (`diskNormalization_unique`) | `source` | Weakening of $\psi \in W^{1,1}(\Omega)$ (lines 1035 and 1060) to $\psi \in L^1(\Omega)$, making the theorem strictly stronger. |
| `(p : ℝ × ℝ)` (`perpGrad_diskGenerator`) | `source` | Point $(x, y) \in \mathbb{R}^2$ (Remark 4.5, line 1064). |

## 3. Constants and witnesses in the conclusion

Both theorems are exact statements with no unspecified constants or existential witnesses: `diskNormalization_unique` asserts orthogonality, membership $\widehat\psi - \psi \in \mathcal{K}_0$, and a.e. uniqueness in $\psi + \mathcal{K}_0$; `perpGrad_diskGenerator` asserts the exact pointwise identity $(\partial_y q_0(p), -\partial_x q_0(p)) = (p_2 - c_2, -(p_1 - c_1))$.

## 4. Source against note

- Relaxing $\psi \in W^{1,1}(\Omega)$ to $\psi \in L^1(\Omega)$ in `diskNormalization_unique` strictly strengthens the source statement.
- Stating uniqueness up to a.e. equality on `euclDisk c R` matches the function-level representation of $W^{1,1}_0(\Omega)$ and $\mathcal{K}_0(\Omega)$.
- `perpGrad_diskGenerator` matches `D^⊥ q₀ = (y - y₀, -(x - x₀))` (line 1064) verbatim.

## 5. Note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Normalization-Interpretation.md`, the challenge signatures in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean`, and the proved theorem signatures in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Normalization.lean` agree completely.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous (e.g., $c = (0, 0), R = 1, \psi \equiv 1$).
- **Junk values:** Since $R > 0$, $\int_{B_R(c)} q_0^2 > 0$, so the denominator in `diskProj` is nonzero. Since $\psi \in L^1(B_R(c))$ and $q_0$ is bounded on $B_R(c)$, all integrals are genuine. Since `diskGenerator` is a polynomial, `dx` and `dy` are genuine partial derivatives everywhere.
- **Definitions:** `diskProj`, `diskGenerator`, `euclDisk`, `zeroTraceKernel`, `dx`, `dy` match the paper verbatim.
- **Readability:** Clear and concise.
- **Weak targets / known traps:** None.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Normalization-Interpretation`.
