# Delegated Task Report: `P-INFINITY-SWEEP`

## 1. Summary and Counts per Class

We audited all 244 vault-referenced declarations in `lean/` and all challenge files in `Challenges/`
(excluding the four declarations in `Challenges/AnalysisBase/Sobolev/TorusRellich.lean` per
`TASK.md`).

Across the **32 $L^p$ and Sobolev exponent declarations** (Part A of
`docs/proposals/P-INFINITY-SWEEP.md`):

| Class | Count (Part A: $L^p$ / Sobolev) | Count (Part B: Polynomial power-growth exponents) | Total |
|---|---:|---:|---:|
| **(F)** False at $\infty$ (including 4 hybrid **(F)/(V)** items) | 22 | 0 | 22 |
| **(T)** True at $\infty$, same proof works with small changes | 6 (plus 1 endpoint variant of #15) | 0 | 6 |
| **(R)** True at $\infty$, needs a different route | 1 (endpoint variant of #14) | 0 | 1 |
| **(V)** Vacuous / meaningless at $\infty$ as written | 2 pure **(V)** (#14, #15, #31; plus 4 hybrid **(F)/(V)**) | 23 | 25 |
| **Already covers $p = \infty$** (matched `.toReal` search rule) | 1 (`eLpNorm_intervalSlice_le`, #23) | 0 | 1 |
| **(?)** Unsure | 0 | 0 | 0 |

### Breakdown of the **(T)** and **(R)** declarations

- **(T) Drop `hp_top : p ≠ ∞` / `p ≠ ⊤` directly (6 declarations across 3 packets):**
  1. `AnalysisBase.Lp.memLp_and_weakly_tendsto_of_ae_tendsto` (`Weak-Limit-Of-AE-Limit.md`)
  2. `AnalysisBase.Lp.memLp_and_weakly_tendsto_of_tendsto_L1` (`Weak-Limit-Of-L1-Limit.md`)
  3. `AnalysisBase.Sobolev.TorusLattice.hasWeakDeriv_comp_smooth` (`Torus-Smooth-Chain-Rule.md`)
  4. `AnalysisBase.Sobolev.TorusLattice.hasWeakDeriv_posPart` (`Torus-Positive-Part.md`)
  5. `AnalysisBase.Sobolev.TorusLattice.gradient_eq_zero_on_zero` (`Torus-Weak-Gradient-Zero-On-Zero-Set.md`)
  6. `AnalysisBase.Sobolev.TorusPoincare.smooth_poincare` (`Torus-Poincare-Wirtinger.md`)
- **(T) / (R) Separate `_top` / `eLpNorm` companion theorems (Packet 4, low priority):**
  - `AnalysisBase.Lp.eLpNorm_lintegral_le` (companion to `lintegral_Lp_lintegral_le`, **(R)** via Fubini/Tonelli essential-bound argument on $\sigma$-finite spaces).
  - `AnalysisBase.Lp.memLp_top_nemytskii` (companion to `memLp_nemytskii` at $r = s = \infty$, **(T)** via the existing `aestronglyMeasurable_nemytskii`).

### Disclosure Check on **(F)** Vault Notes

Out of the 22 notes for declarations where the $p = \infty$ endpoint is false, only **1**
(`vault/AnalysisBase/Lp/Clarkson-Second-Inequality.md`) explains why the upper exponent range is
excluded; **21** state the finite-exponent range without explaining why the theorem fails at
$p = \infty$ (listed in Section 4 of `docs/proposals/P-INFINITY-SWEEP.md`).

---

## 2. Uncertainties

None (**0** declarations classified as **(?)**). Every declaration in Part A either has an explicit
counterexample/citation at $p = \infty$ or a concrete proof route verified against the existing Lean
files.

---

## 3. Surprises

1. **`memLp_and_weakly_tendsto_of_tendsto_L1` already has an unused `_hp_top : p ≠ ∞` hypothesis, and `memLp_and_weakly_tendsto_of_ae_tendsto` only uses `hp_top` in a 3-line real inequality that is also true at $p = \infty$.**
   Because weak convergence in both theorems is stated via `[p.HolderConjugate q]` as testing against
   $g \in L^q(\mu)$, at $p = \infty$ it automatically specializes to $q = 1$ (weak-* convergence in
   $L^\infty(\mu)$), where the theorem is true! Moreover, the only place `hp_top : p ≠ ∞` is used in
   `lean/AnalysisBase/Lp/AeLimits.lean` is to show `0 < 1 - 1 / p.toReal` (lines 74–76), which holds
   at $p = \infty$ (`1 - 1 / 0 = 1 > 0`), and Mathlib's `eLpNorm_le_eLpNorm_mul_rpow_measure_univ`
   already supports $p = \infty$.
2. **All three torus Sobolev lattice theorems (`hasWeakDeriv_comp_smooth`, `hasWeakDeriv_posPart`, `gradient_eq_zero_on_zero`) hold for $p = \infty$ by a trivial reduction to $p = 1$.**
   Their proofs currently assume `hp : p ≠ ⊤` only because they approximate $u \in W^{1,p}(\mathbb{T}^d)$
   by smooth functions in the $W^{1,p}$ norm (`TorusDensity.smoothApproximation_tendsto`), which fails at
   $p = \infty$. However, `HasWeakDeriv` is an $L^1$ integral identity independent of $p$, and on the
   finite-measure torus $W^{1,p}(\mathbb{T}^d) \hookrightarrow W^{1,1}(\mathbb{T}^d)$ for all
   $1 \le p \le \infty$. Applying the $p = 1$ theorem (`1 ≠ ⊤`) to the $W^{1,1}$ cast of $u$ gives the
   result for all $1 \le p \le \infty$ (including $p = \infty$) without any new analytical machinery.
3. **`eLpNorm_intervalSlice_le` in `CylinderRepresentative.lean` uses `p.toReal⁻¹` intentionally to include $p = \infty$.**
   Rather than causing a `toReal` bug at `⊤`, the exponent `1 - p.toReal⁻¹` evaluates via
   `⊤.toReal = 0` and `0⁻¹ = 0` to `1`, which is the exact $L^\infty$ Hölder exponent and is proved
   in its own `p = ⊤` branch.
