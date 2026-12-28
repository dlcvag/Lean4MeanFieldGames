# Fidelity Audit: `AG-Disk-Projection`

Verdict: PASS

Rechecked on 10 December 2026: the Lean definition `CrowdCollision.diskProj` is unchanged; the note's Statement was refined to clarify that $P_0$ is the $L^2$ projection on $L^2(B_R(c))$ and its continuous extension to $L^1(B_R(c))$. Every row of the binder table and every definition verdict still holds.

Rechecked on 9 December 2026: the Lean definition `CrowdCollision.diskProj` is unchanged; the note's Statement and Fidelity sections were updated to state explicitly the intended domain ($R > 0$, $u$ integrable on $B_R(c)$) and the total-definition convention outside it. Every row of the binder table and every definition verdict still holds.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §4.4, `eq:dense_kernel_projection` (lines 948–960).

- On an open disk $\Omega = B_R(c)$ ($R > 0$), with $q_0(x, y) = \frac{(x - x_0)^2 + (y - y_0)^2 - R^2}{2}$,
  $$P_0 u := \frac{\int_\Omega u q_0 \, dx\,dy}{\int_\Omega q_0^2 \, dx\,dy} q_0.$$
  (Off disks, $P_0 u := 0$.)

## 2. Table of binders and hypotheses

The definition `CrowdCollision.diskProj` has four parameters:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(c : ℝ × ℝ)` | `source` | Center of the disk $B_R(c)$ (`eq:dense_kernel_projection`, line 954). |
| `(R : ℝ)` | `source` | Radius of the disk $B_R(c)$ (`eq:dense_kernel_projection`, line 954). |
| `(u : ℝ × ℝ → ℝ)` | `source` | Function $u$ being projected (`eq:dense_kernel_projection`, line 949). |
| `(p : ℝ × ℝ)` | `source` | Evaluation point $p \in \mathbb{R}^2$ (`eq:dense_kernel_projection`, line 953). |

## 3. Definition verdicts

- **Body:** `(∫ x in euclDisk c R, u x * diskGenerator c R x) / (∫ x in euclDisk c R, diskGenerator c R x ^ 2) * diskGenerator c R p` matches the disk case of `eq:dense_kernel_projection` verbatim.
- **Carrier / type:** Returns `ℝ` (as a function `ℝ × ℝ → ℝ` when partially applied to `c R u`).
- **Well-definedness independently of representatives:** Modifying `u` on a Lebesgue-null subset of `euclDisk c R` leaves the integral unchanged, so `diskProj c R u` depends only on the a.e. equivalence class of `u` on `euclDisk c R`.
- **Characterization vs. consistency:** Exact characterization of $P_0$ on a disk (the only nontrivial case; off disks $P_0 = 0$ is transparently documented in the Fidelity section).
- **Arbitrary choice / junk values:** No `Classical.choose`. At $R = 0$ (empty disk), division by `0` gives `0`; for non-integrable `u`, Bochner integration gives `0`. All theorems using `diskProj` require `0 < R` (making the denominator strictly positive) and integrability of `u`.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Disk-Projection.md` and `CrowdCollision.diskProj` match `eq:dense_kernel_projection` faithfully.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Disk-Projection`.
