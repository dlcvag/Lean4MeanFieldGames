# Fidelity Comparison: `FGU-Strong-HJB-Condition`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@ferreiraSolvingMeanFieldGames2025` (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Definition 1.2 (`def:strong`), item 1, equation `def:hjb-strong`, lines 263–269 and 276):

- **Parameters:**
  - Spatial dimension $d \in \mathbb{N}$ and torus $\mathbb{T}^d$.
  - Potential $V : \mathbb{T}^d \to \mathbb{R}$, Hamiltonian $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ with zero-mass extension $\widetilde{H} : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+_0 \to \mathbb{R} \cup \{\infty\}$ (`a:Hat0`), density $m : \mathbb{T}^d \to \mathbb{R}^+_0$, value function $u : \mathbb{T}^d \to \mathbb{R}$, and spatial weak gradient $Du : \mathbb{T}^d \to \mathbb{R}^d$.
- **Definition:**
  The Hamilton–Jacobi equation of a strong solution holds in the sense that:
  1. $u(x) + \widetilde{H}(x, Du(x), m(x)) - V(x) \le 0$ for a.e. $x \in \mathbb{T}^d$ (equivalently $\widetilde{H}(x, Du(x), m(x)) \le V(x) - u(x)$ in $\mathbb{R} \cup \{\infty\}$), and
  2. $u(x) + \widetilde{H}(x, Du(x), m(x)) - V(x) = 0$ for a.e. $x \in \{m > 0\}$ (equivalently $m(x) > 0 \implies \widetilde{H}(x, Du(x), m(x)) = V(x) - u(x)$ for a.e. $x \in \mathbb{T}^d$).

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ (line 244). |
| `(V : (Fin d → ℝ) → ℝ)` | `source` | Potential $V(x)$ on the coordinate model. |
| `(H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ)` | `source` | Hamiltonian $H(x, p, m)$. |
| `(Du : Fin d → (Fin d → ℝ) → ℝ)` | `source` | Coordinate weak partial derivatives $Du = (\partial_1 u, \dots, \partial_d u)$. |
| `(m : (Fin d → ℝ) → ℝ)` | `source` | Density function $m(x)$. |
| `(u : (Fin d → ℝ) → ℝ)` | `source` | Value function $u(x)$. |

## 3. Five Separate Verdicts for the Definition

1. **Verdict on Body (`PASS`):** `IsStrongSolutionHJB V H Du m u` conjoins the two almost-everywhere conditions on `UnitCube d`: `Hext H x (fun i => Du i x) (m x) ≤ ((V x - u x : ℝ) : WithTop ℝ)` and `0 < m x → Hext H x (fun i => Du i x) (m x) = ((V x - u x : ℝ) : WithTop ℝ)`, matching `def:hjb-strong` (lines 266–267) and line 276. Writing `Hext ... ≤ V x - u x` in `WithTop ℝ` avoids addition/subtraction in `WithTop ℝ` and automatically forces `Hext` to be finite almost everywhere.
2. **Verdict on Carrier/Type (`PASS`):** `IsStrongSolutionHJB` is a `Prop`-valued predicate on `V, H, Du, m, u` factored out of `IsStrongSolution` (where `MemLp m 1`, `MemLp u 1`, `0 ≤ m` a.e., and `∀ i, HasWeakDerivPer i u (Du i)` are conjoined alongside `IsStrongSolutionHJB`).
3. **Verdict on Representative Independence (`PASS`):** Both conjuncts are quantified with `∀ᵐ x ∂(volume.restrict (UnitCube d))`, so `IsStrongSolutionHJB V H Du m u` is invariant under modifying `V`, `Du`, `m`, or `u` on any Lebesgue-null subset of `UnitCube d`.
4. **Verdict on Characterizing the Source Concept (`PASS`):** Together with the ambient requirements of `IsStrongSolution` (`0 ≤ m x` a.e. and `HasWeakDerivPer i u (Du i)`) and `HypothesisMonotone H DpH` (which guarantees that the right limit in `Hext` exists for a.e. $x$ by Remark 2.2, `rmk:cxty`), `IsStrongSolutionHJB` characterizes item 1 of Definition 1.2 (`def:strong`).
5. **Verdict on Arbitrary Choice / Junk Values (`PASS`):** Comparing `Hext ... ≤ ((V x - u x : ℝ) : WithTop ℝ)` directly in `WithTop ℝ` avoids any arithmetic on `⊤`, and as noted under `FGU-Extended-Hamiltonian`, `Hext` evaluates a genuine monotone right limit under `HypothesisMonotone`.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure.
