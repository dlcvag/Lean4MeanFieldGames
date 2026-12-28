# Fidelity Audit: `AG-Zero-Energy-Minimizers`

Verdict: PASS
Rechecked on 21 December 2026; `CrowdCollision.zeroCollision_minimizers` (`MainTheorems.lean:556-580`, `docs/SPEC_CHANGES.md`, 21 Dec 2026) combines the three previously audited targets (`zeroEnergy_minimizers`, `zeroEnergy_unique_of_not_disk`, `zeroEnergy_disk`) under the shared hypotheses `hΩ`, `hb`, `hc`, `hext` (all satisfied by every open disk `euclDisk c R`, `R > 0`).
Rechecked on 15 December 2026; the statement is unchanged.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §6.2, Corollary 6.2 (`cor:zero_collision_minimizers`, lines 2343–2370).

- **Explicit premises:**
  - $\Omega \subset \mathbb{R}^2$ is a bounded simply connected Lipschitz domain.
  - $q(x, y) = \frac{\alpha}{2}(x^2 + y^2) + \beta x + \gamma y + \delta$ ($\alpha, \beta, \gamma, \delta \in \mathbb{R}$) is a kernel polynomial (`eq:dense_distributional_kernel`).
  - Admissible classes $\mathcal{A}$ and $\mathcal{B}$ with lifting $\psi_b = q$.
- **Conclusions (lines 2350–2359):**
  1. $\min_{\psi \in \mathcal{A}} J[\psi] = \min_{\psi \in \mathcal{B}} \mathcal{J}[\psi] = 0$, attained at $q$, and the minimizers in both classes are exactly $q + \mathcal{K}_0$ (all of which lie in $\mathcal{A}$).
  2. When $\Omega$ is not a disk, $q$ is the unique minimizer (up to a.e. equality).
  3. On a disk $B_R(c)$ ($R > 0$), the minimizers are exactly $q + t q_0$, $t \in \mathbb{R}$ (up to a.e. equality).

## 2. Table of binders and hypotheses

The note now names the single headline theorem `CrowdCollision.zeroCollision_minimizers` (`MainTheorems.lean:556-580`), combining the former `zeroEnergy_minimizers`, `zeroEnergy_unique_of_not_disk`, and `zeroEnergy_disk` under shared `Ω` hypotheses, using `kernelPoly`, `classA`, `energyA`, `classB`, `energyB`, `zeroTraceKernel`, `euclDisk`, `diskGenerator`. Every binder and hypothesis is classified below:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{Ω : Set (ℝ × ℝ)}` | `source` | Planar domain $\Omega \subset \mathbb{R}^2$ (Corollary 6.2, line 2345). |
| `(hΩ : IsOpen Ω)` | `source` | Openness of $\Omega$ (Corollary 6.2, line 2345; satisfied by every open disk). |
| `(hb : Bornology.IsBounded Ω)` | `source` | Boundedness of $\Omega$ (Corollary 6.2, line 2345; satisfied by every open disk). |
| `(hc : IsConnected Ω)` | `source` | Connectedness of $\Omega$ (weakening of simply connected domain, line 2345; satisfied by every open disk). |
| `(hext : frontier Ω ⊆ closure (interior Ωᶜ))` | `source` | Weakening of Lipschitz boundary (Corollary 6.2, line 2346; every Lipschitz domain and every open disk satisfies `hext`). |
| `(∀ c R, 0 < R → Ω ≠ euclDisk c R)` (part (ii)) | `source` | Hypothesis that $\Omega$ is not an open disk (Corollary 6.2, line 2356). |
| `c : ℝ × ℝ`, `R : ℝ`, `0 < R`, `Ω = euclDisk c R` (part (iii)) | `source` | Center, positive radius, and disk equality $\Omega = B_R(c)$ (Corollary 6.2, line 2356). |
| `(α β γ δ : ℝ)` | `source` | Coefficients of the kernel polynomial $q = \frac{\alpha}{2}(x^2 + y^2) + \beta x + \gamma y + \delta$ (Corollary 6.2, line 2346). |

## 3. Constants and witnesses in the conclusion

`zeroEnergy_minimizers` and `zeroEnergy_unique_of_not_disk` have exact zero minima and exact set/a.e. characterizations with no unspecified constants. `zeroEnergy_disk` characterizes minimizers by existence of $t \in \mathbb{R}$ with $\psi = q + t q_0$ a.e. on $B_R(c)$, matching Corollary 6.2 verbatim.

## 4. Source against note

- Relaxing "bounded simply connected Lipschitz domain" to "bounded open" in `zeroEnergy_minimizers` and to "bounded open connected with `hext`" in `zeroEnergy_unique_of_not_disk` strictly strengthens Corollary 6.2.
- Expressing the minima as $q \in \mathcal{A} \cap \mathcal{B}$, $J[q] = \mathcal{J}[q] = 0$, $J \ge 0$ on $\mathcal{A}$ (and $\mathcal{J} \ge 0$ automatically in `ENNReal`), and characterizing zero-energy elements in both classes matches Corollary 6.2 completely.

## 5. Note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Zero-Energy-Minimizers.md`, the headline challenge signature `zeroCollision_minimizers` in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:556-580`, and its proof in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Headline.lean` (combining the three theorems from `ZeroEnergy.lean`) agree completely.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous (e.g., $\Omega = (0, 1)^2$ for `zeroEnergy_minimizers` and `zeroEnergy_unique_of_not_disk`; $c = (0, 0), R = 1$ for `zeroEnergy_disk`).
- **Junk values:** Every `ψ ∈ classA` provides a genuine a.e.-unique `HasTD2Density`, so `energyA` never hits its `else 0` branch; `energyB` takes values in `ENNReal` with no junk.
- **Definitions:** `kernelPoly`, `classA`, `energyA`, `classB`, `energyB`, `zeroTraceKernel`, `euclDisk`, `diskGenerator` match the paper verbatim.
- **Readability:** Clear and concise.
- **Weak targets / known traps:** None.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1859 notes, 0 problems` and no warnings for `AG-Zero-Energy-Minimizers`.
