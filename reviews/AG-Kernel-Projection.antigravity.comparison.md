# Fidelity audit: `AG-Kernel-Projection`

Verdict: PASS

- **Note:** `vault/Papers/AshrafyanGomes2026/AG-Kernel-Projection.md`
- **Lean declaration:** `CrowdCollision.kernelProj` (`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:293-296`; identical copy in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:315-318`)
- **Challenge:** none (definition note)
- **Source:** `ashrafyanQuantifyingMinimizingCollision2026`, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, Proposition 4.2 (`prop:dense_kernel_geometry`, lines 849–859) and Proposition 4.4 (`prop:dense_coercivity`, equation `eq:dense_kernel_projection`, lines 948–960)
- **Fingerprint:** `747c3be7e54eba7a878ceb7643a1cb1ce0e0485e4ad08e3801288b6757c8a3f4`

## Premises from the source (before reading Lean)

In Proposition 4.4 (`prop:dense_coercivity`, equation `eq:dense_kernel_projection`, lines 948–960), for a bounded connected Lipschitz domain $\Omega \subset \mathbb{R}^2$ and $u \in W^{1,1}(\Omega)$, the kernel projection $P_0 u$ is defined piecewise by
$$P_0 u := \begin{cases} \dfrac{\int_\Omega u q_0\,dx\,dy}{\int_\Omega q_0^2\,dx\,dy}\,q_0, & \text{if } \Omega \text{ is a disk}, \\[2mm] 0, & \text{otherwise}, \end{cases}$$
where "$\Omega$ is a disk" means $\Omega = \{(x, y) \in \mathbb{R}^2 : (x - x_0)^2 + (y - y_0)^2 < R^2\}$ for some $(x_0, y_0) \in \mathbb{R}^2$ and $R > 0$ (Proposition 4.2, lines 849–853), and $q_0(x, y) = \frac{(x - x_0)^2 + (y - y_0)^2 - R^2}{2}$ (equation `eq:dense_disk_kernel_generator`, line 858).

Key mathematical properties from the source:
- An open Euclidean disk $B_R(c)$ with $R > 0$ uniquely determines its center $c = (x_0, y_0)$ and radius $R > 0$ (e.g., $\sup_{p \in \Omega} p_i = c_i + R$ and $\inf_{p \in \Omega} p_i = c_i - R$), so $q_0$ is uniquely determined by $\Omega$.
- For $R > 0$, $q_0$ is bounded and strictly negative on $B_R(c)$, with $\int_{B_R(c)} q_0^2\,dx\,dy = \pi R^6 / 12 > 0$, so the denominator never vanishes.
- For any $u \in L^1(\Omega)$ (in particular $u \in W^{1,1}(\Omega)$), $u q_0 \in L^1(\Omega)$, so the numerator integral is finite and depends only on the a.e. equivalence class of $u$ on $\Omega$.

## Binder and hypothesis table

`CrowdCollision.kernelProj` takes three curried arguments and uses no project-defined structures or bundles (it calls `euclDisk` and `diskProj`, defined earlier in `MainTheorems.lean:153-159, 202-204`).

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `Ω : Set (ℝ × ℝ)` | `source` | Planar domain $\Omega \subset \mathbb{R}^2$ in equation `eq:dense_kernel_projection` (line 948). |
| `u : ℝ × ℝ → ℝ` | `source` | Function $u$ on which $P_0$ acts (line 949). |
| `p : ℝ × ℝ` | `typing` | Point $(x, y) \in \mathbb{R}^2$ at which the resulting function $P_0 u : \mathbb{R}^2 \to \mathbb{R}$ is evaluated (curried function return type). |

## Definition evaluation

1. **Body:**
   - `if h : ∃ cR : (ℝ × ℝ) × ℝ, 0 < cR.2 ∧ Ω = euclDisk cR.1 cR.2 then diskProj (Classical.choose h).1 (Classical.choose h).2 u p else 0`.
   - Unfolding `diskProj c R u p` gives `(∫ x in euclDisk c R, u x * diskGenerator c R x) / (∫ x in euclDisk c R, diskGenerator c R x ^ 2) * diskGenerator c R p`, where `euclDisk c R = {p | (p.1 - c.1)^2 + (p.2 - c.2)^2 < R^2}` and `diskGenerator c R p = ((p.1 - c.1)^2 + (p.2 - c.2)^2 - R^2) / 2`.
   - Matches equation `eq:dense_kernel_projection` (line 948) and equation `eq:dense_disk_kernel_generator` (line 858) verbatim; the guard `0 < cR.2` correctly excludes $\Omega = \emptyset$ (`R ≤ 0`) from the disk branch.
2. **Carrier or type:**
   - `Set (ℝ × ℝ) → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)`, a total function on all subsets $\Omega$ and functions $u$, matching the package's stream-function type.
3. **Representative independence and well-definedness:**
   - If $u = \tilde u$ a.e. on $\Omega$, then `kernelProj Ω u p = kernelProj Ω ũ p` for every $p \in \mathbb{R}^2$, because in the disk branch `diskProj` integrates exclusively over `euclDisk c R = Ω` with respect to Lebesgue measure, and in the non-disk branch the value is identically `0`. Values of $u$ outside $\Omega$ have no effect.
4. **Characterization of what the source means (not merely consistency):**
   - Directly defines the exact formula of equation `eq:dense_kernel_projection` on every domain $\Omega$: on any open Euclidean disk $B_R(c)$ ($R > 0$) and any $u \in L^1(\Omega)$ (in particular $W^{1,1}(\Omega)$), it is the $L^2$-orthogonal projection onto $\mathcal{K}_0 = \operatorname{span}\{q_0\}$; on every non-disk domain it is identically $0$.
5. **Independence of arbitrary choices:**
   - Although `Classical.choose h` is used to extract `cR = (c, R)` from `∃ cR : (ℝ × ℝ) × ℝ, 0 < cR.2 ∧ Ω = euclDisk cR.1 cR.2`, an open Euclidean disk of positive radius uniquely determines both its center `c` and its positive radius `R` (via the coordinate infima and suprema $c_i \pm R$). Hence the chosen witness is unique, and the definition is completely independent of `Classical.choose`.
   - Division by zero never occurs in the disk branch because $R > 0 \implies \int_{B_R(c)} q_0^2 = \pi R^6 / 12 > 0$.
   - For $u$ such that $u q_0$ is not integrable on a disk $\Omega$, Lean's Bochner integral defaults to `0`, making `kernelProj Ω u = 0`; this junk-value behavior outside $L^1(\Omega)$ is explicitly noted in the note's Statement (line 18) and never triggers on the paper's domain $W^{1,1}(\Omega)$ (since $q_0$ is bounded on $B_R(c)$).

## Comparison checks

- **Source against note:** Faithful. The note reproduces equation `eq:dense_kernel_projection`, states the uniqueness of $(c, R)$ for $R > 0$, explicitly documents the non-integrable fallback value `0`, and transparently records in Fidelity that Proposition 4.4's continuity/projection statement for $P_0 : W^{1,1}(\Omega) \to \mathcal{K}_0$ is not encoded in this definition note.
- **Note against Lean:** Exact match between prose, `MainTheorems.lean:293-296`, and `Spec/Definitions.lean:315-318`. Docstring matches the body.
- **Vacuity and junk values:** Non-vacuous (on `euclDisk c R` with $R > 0$, `kernelProj (euclDisk c R) (diskGenerator c R) = diskGenerator c R`, while on `unitSquare` it is `0`). No junk values on $L^1(\Omega)$; off-domain fallback is documented.
- **Readability:** Clear, concise, and mathematically standard.
- **Mechanical warnings (`mfg.py coherence`):** `mfg.py coherence` reports `coherence: 1162 notes, 0 problems` with zero mechanical warnings for `AG-Kernel-Projection` (no zero-argument `Prop` definitions in its closure).
