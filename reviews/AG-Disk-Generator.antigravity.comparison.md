# Fidelity Audit: `AG-Disk-Generator`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §4.3, Proposition 4.2 (`eq:dense_disk_kernel_generator`, line 858).

- On an open disk $B_R(c)$ centered at $c = (x_0, y_0) \in \mathbb{R}^2$ with radius $R > 0$,
  $$q_0(x, y) := \frac{(x - x_0)^2 + (y - y_0)^2 - R^2}{2}.$$

## 2. Table of binders and hypotheses

The definition `CrowdCollision.diskGenerator` has three parameters:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(c : ℝ × ℝ)` | `source` | Center $(x_0, y_0)$ of the disk (`eq:dense_disk_kernel_generator`, line 858). |
| `(R : ℝ)` | `source` | Radius $R$ of the disk (`eq:dense_disk_kernel_generator`, line 858). |
| `(p : ℝ × ℝ)` | `source` | Point $(x, y) \in \mathbb{R}^2$ (`eq:dense_disk_kernel_generator`, line 858). |

## 3. Definition verdicts

- **Body:** `((p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 - R ^ 2) / 2` matches `eq:dense_disk_kernel_generator` verbatim.
- **Carrier / type:** Returns `ℝ`.
- **Well-definedness independently of representatives:** Explicit polynomial expression in `(c, R, p)`; no representatives involved.
- **Characterization vs. consistency:** Exact characterization of $q_0$.
- **Arbitrary choice / junk values:** No `Classical.choose` and no junk values.

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Disk-Generator.md` and `CrowdCollision.diskGenerator` match `eq:dense_disk_kernel_generator` verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Disk-Generator`.
