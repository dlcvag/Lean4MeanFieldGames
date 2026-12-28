# Fidelity Audit: `AG-Disk-Coercivity-Failure`

Verdict: PASS
Rechecked on 21 December 2026; the statement is unchanged (moved unchanged to Challenges.Papers.AshrafyanGomes2026.Supplementary).
Rechecked on 15 December 2026; the statement is unchanged.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §4.4, Example 4.3 (`ex:dense_disk_kernel`, lines 926–942), referencing Assumption `ass:dense_lifting` (`eq:dense_lifting_assumption`, lines 726–740), `eq:unrelaxed_class_A` (lines 746–755), and `eq:dense_disk_kernel_generator` (lines 849–859).

- **Explicit premises:**
  - $\Omega = B_R(c) = \{(x, y) \in \mathbb{R}^2 : (x - x_0)^2 + (y - y_0)^2 < R^2\}$ is an open disk of center $c = (x_0, y_0) \in \mathbb{R}^2$ and radius $R > 0$.
  - $q_0(x, y) = \frac{(x - x_0)^2 + (y - y_0)^2 - R^2}{2}$ is the disk kernel generator.
  - $\psi_b$ is a lifting satisfying Assumption `ass:dense_lifting`: $\psi_b \in W^{1,1}(\Omega)$ and $TD^2\psi_b \in L^1(\Omega; \mathbb{R}^2)$.
- **Conclusion:**
  - Setting $\psi_n = \psi_b + n q_0$:
    1. $\psi_n \in \mathcal{A}$ for every $n$,
    2. $J[\psi_n] = J[\psi_b]$ for every $n$,
    3. $\|\psi_n\|_{W^{1,1}(\Omega)} \to +\infty$ as $n \to \infty$.

## 2. Table of binders and hypotheses

The statement `CrowdCollision.disk_coercivity_failure` uses the paper-package definitions `euclDisk`, `MemW11`, `HasTD2Density`, `diskGenerator`, `classA`, `energyA` (defined in `Papers.AshrafyanGomes2026.Spec.Definitions` and duplicated verbatim in `Challenges.Papers.AshrafyanGomes2026.Supplementary`). Every binder and hypothesis is classified below:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(c : ℝ × ℝ)` | `source` | Center $(x_0, y_0)$ of the open disk $\Omega$ (Proposition 4.2, line 850; Example 4.3, line 928). |
| `{R : ℝ}` | `source` | Radius of the open disk $\Omega$ (Proposition 4.2, line 851). |
| `(hR : 0 < R)` | `source` | Positivity of the radius $R > 0$ (Proposition 4.2, line 852). |
| `{ψb : ℝ × ℝ → ℝ}` | `source` | Fixed lifting $\psi_b$ (Assumption `ass:dense_lifting`, line 730; Example 4.3, line 930). |
| `(hψb : MemW11 (euclDisk c R) ψb)` | `source` | $\psi_b \in W^{1,1}(\Omega)$ (`eq:dense_lifting_assumption`, line 730). |
| `(hTD : ∃ g₁ g₂, HasTD2Density (euclDisk c R) ψb g₁ g₂)` | `source` | $TD^2\psi_b \in L^1(\Omega; \mathbb{R}^2)$ (`eq:dense_lifting_assumption`, line 732). |

## 3. Constants and witnesses in the conclusion

The conclusion has no unspecified constants or existential witnesses: it asserts membership in $\mathcal{A}$, exact energy equality $J[\psi_n] = J[\psi_b]$ for all $n \in \mathbb{N}$, and divergence of $\|\psi_n\|_{L^1(\Omega)}$ to $+\infty$.

## 4. Source against note

- **Hypotheses:** The lifting $\psi_b$ is assumed directly to satisfy $\psi_b \in W^{1,1}(B_R(c))$ and $TD^2\psi_b \in L^1(B_R(c); \mathbb{R}^2)$, which is the exact content of Assumption `ass:dense_lifting` needed to define $\mathcal{A}$ (the boundary datum $\bar j$ plays no further role once $\psi_b$ is fixed).
- **Conclusion:** Proving $\|\psi_n\|_{L^1(\Omega)} \to +\infty$ is strictly stronger than $\|\psi_n\|_{W^{1,1}(\Omega)} \to +\infty$ (since $\|\psi_n\|_{W^{1,1}(\Omega)} \ge \|\psi_n\|_{L^1(\Omega)}$). Membership $\psi_n \in \mathcal{A}$ and equality $J[\psi_n] = J[\psi_b]$ match Example 4.3 verbatim.

## 5. Note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Disk-Coercivity-Failure.md`, the challenge signature in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/Supplementary.lean`, and the proved theorem signature `CrowdCollision.disk_coercivity_failure` in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Normalization.lean` agree completely.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous (e.g., $c = (0, 0)$, $R = 1$, $\psi_b \equiv 0$, which belongs to $W^{1,1}(B_1(0))$ with $TD^2 \psi_b = 0 \in L^1$).
- **Junk values:** Both $\psi_b$ and $\psi_b + n q_0$ admit a `HasTD2Density` on the open disk, so `energyA` never takes its `else 0` junk branch (and the density is unique a.e. on an open set, so `Classical.choose` gives a well-defined integral). Both $\psi_b$ and $q_0$ are integrable on `euclDisk c R`, so the $L^1$ integral `∫ p in euclDisk c R, |ψb p + n * diskGenerator c R p|` is genuine.
- **Definitions:** `euclDisk`, `diskGenerator`, `classA`, `energyA`, `MemW11`, `HasTD2Density` match the paper's definitions.
- **Readability:** Clear and concise.
- **Weak targets / known traps:** None.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1859 notes, 0 problems` and no warnings for `AG-Disk-Coercivity-Failure`.
