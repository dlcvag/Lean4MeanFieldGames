# Fidelity Audit: `AG-Kernel-Geometry`

Verdict: PASS
Rechecked on 21 December 2026; `CrowdCollision.zeroTraceKernel_geometry` (`MainTheorems.lean:400-406`, `docs/SPEC_CHANGES.md`, 21 Dec 2026) combines the two previously audited targets under the shared hypotheses `hΩ`, `hb`, `hc`, `hext` (all satisfied by every open disk `euclDisk c R`, `R > 0`).
Rechecked on 15 December 2026; the statement is unchanged.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §4.3, Proposition 4.2 (`prop:dense_kernel_geometry`, lines 844–901), with `eq:dense_zero_trace_kernel` (line 837) and `eq:dense_disk_kernel_generator` (line 855).

- **Explicit premises:**
  - $\Omega \subset \mathbb{R}^2$ is a bounded connected Lipschitz domain (in particular open).
  - $\mathcal{K}_0 := \{q \in W^{1,1}_0(\Omega) : TD^2 q = 0\}$.
- **Conclusions:**
  1. If $\Omega$ is not an open disk, then $\mathcal{K}_0 = \{0\}$ (up to a.e. equality on $\Omega$).
  2. If $\Omega = \{(x, y) \in \mathbb{R}^2 : (x - x_0)^2 + (y - y_0)^2 < R^2\}$ with $R > 0$, then $\mathcal{K}_0 = \operatorname{span}\{q_0\}$, where $q_0(x, y) = \frac{(x - x_0)^2 + (y - y_0)^2 - R^2}{2}$.

## 2. Table of binders and hypotheses

The note now names the single headline theorem `CrowdCollision.zeroTraceKernel_geometry` (`MainTheorems.lean:400-406`), combining the former `zeroTraceKernel_ae_eq_zero` and `mem_zeroTraceKernel_euclDisk_iff` under shared `Ω` hypotheses, using `zeroTraceKernel`, `euclDisk`, and `diskGenerator`. Every binder and hypothesis is classified below:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{Ω : Set (ℝ × ℝ)}` | `source` | Planar domain $\Omega \subset \mathbb{R}^2$ (Proposition 4.2, line 846). |
| `(hΩ : IsOpen Ω)` | `source` | Openness of the domain $\Omega$ (Proposition 4.2, line 846; satisfied by every open disk). |
| `(hb : Bornology.IsBounded Ω)` | `source` | Boundedness of $\Omega$ (Proposition 4.2, line 846; satisfied by every open disk). |
| `(hc : IsConnected Ω)` | `source` | Connectedness of $\Omega$ (Proposition 4.2, line 846; satisfied by every open disk). |
| `(hext : frontier Ω ⊆ closure (interior Ωᶜ))` | `source` | Weakening of the Lipschitz boundary hypothesis (Proposition 4.2, line 846): every Lipschitz domain (and every open disk) has an exterior cone at each boundary point and satisfies $\partial\Omega \subseteq \overline{\operatorname{int}(\Omega^c)}$. |
| `(∀ c R, 0 < R → Ω ≠ euclDisk c R)` (part (i)) | `source` | Hypothesis that $\Omega$ is not an open disk (Proposition 4.2, line 847). |
| `q ∈ zeroTraceKernel Ω` (part (i)) | `source` | Element $q \in \mathcal{K}_0(\Omega)$ (Proposition 4.2, line 847). |
| `c : ℝ × ℝ`, `R : ℝ`, `0 < R`, `Ω = euclDisk c R` (part (ii)) | `source` | Center, positive radius, and disk equality $\Omega = B_R(c)$ (Proposition 4.2, lines 851–852). |
| `q : ℝ × ℝ → ℝ` (part (ii)) | `source` | Arbitrary function $q : \mathbb{R}^2 \to \mathbb{R}$ tested for membership in $\mathcal{K}_0(B_R(c))$ (Proposition 4.2, line 856). |

## 3. Constants and witnesses in the conclusion

In `zeroTraceKernel_ae_eq_zero`, the conclusion is $q = 0$ a.e. on $\Omega$ (no witnesses). In `mem_zeroTraceKernel_euclDisk_iff`, membership in $\mathcal{K}_0(B_R(c))$ is equivalent to the existence of a scalar $t \in \mathbb{R}$ (depending on $c, R, q$) with $q = t q_0$ a.e. on $B_R(c)$, matching $\mathcal{K}_0 = \operatorname{span}\{q_0\}$ verbatim.

## 4. Source against note

- Replacing "Lipschitz boundary" by `hext : frontier Ω ⊆ closure (interior Ωᶜ)` makes `zeroTraceKernel_ae_eq_zero` strictly stronger than Proposition 4.2 (since every Lipschitz domain satisfies `hext`) while avoiding the need to formalize Lipschitz boundary charts, and `hext` rules out the punctured-disk counterexample where $\mathcal{K}_0 \ne \{0\}$.
- Representing $\mathcal{K}_0 = \{0\}$ and $\mathcal{K}_0 = \operatorname{span}\{q_0\}$ via a.e. equality on $\Omega$ is exact because elements of $W^{1,1}_0(\Omega)$ are represented as functions rather than equivalence classes.

## 5. Note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Kernel-Geometry.md`, the headline challenge signature `zeroTraceKernel_geometry` in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:400-406`, and its proof in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Headline.lean` (combining the two theorems from `KernelGeometry.lean`) agree completely.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous (e.g., $\Omega = (0, 1)^2$ satisfies all hypotheses of `zeroTraceKernel_ae_eq_zero`, and $c = (0, 0), R = 1$ satisfies `mem_zeroTraceKernel_euclDisk_iff`).
- **Junk values:** None; `zeroTraceKernel`, `euclDisk`, and `diskGenerator` have no junk values.
- **Definitions:** Faithful to the paper (`W^{1,1}_0` as the closure of $C_c^\infty(\Omega)$ in $W^{1,1}(\Omega)$, per the owner's ruling of 29 November 2026).
- **Readability:** Clear and concise.
- **Weak targets / known traps:** None.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1859 notes, 0 problems` and no warnings for `AG-Kernel-Geometry`.
