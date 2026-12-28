# Fidelity Comparison: `FGU-Strong-Solution`

Verdict: PASS

## 1. Source Premises and Quantifiers (Reconstructed Before Reading Note/Lean)

From `@ferreiraSolvingMeanFieldGames2025` (`literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`, Definition 1.2 (`def:strong`), lines 261–277):

- **Parameters:**
  - Spatial dimension $d \in \mathbb{N}$ and torus $\mathbb{T}^d$.
  - Potential $V : \mathbb{T}^d \to \mathbb{R}$, Hamiltonian $H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+ \to \mathbb{R}$ with zero-mass extension $\widetilde{H}$ (`a:Hat0`), extended flux $J = m D_p H : \mathbb{T}^d \times \mathbb{R}^d \times \mathbb{R}^+_0 \to \mathbb{R}^d$ (`a:mDpHat0`), and candidate pair $(m, u) \in L^1(\mathbb{T}^d) \times W^{1,1}(\mathbb{T}^d)$ with weak gradient $Du \in L^1(\mathbb{T}^d; \mathbb{R}^d)$.
- **Definition:**
  $(m, u) \in L^1(\mathbb{T}^d) \times W^{1,1}(\mathbb{T}^d)$ is a strong solution to Problem 1.1 (`prob.smfg`) if:
  1. $m \ge 0$ a.e. in $\mathbb{T}^d$ and $J(\cdot, Du, m) \in L^1(\mathbb{T}^d; \mathbb{R}^d)$,
  2. The Hamilton–Jacobi condition (`def:hjb-strong`, lines 264–269) holds: $u + \widetilde{H}(x, Du, m) - V(x) \le 0$ a.e. in $\mathbb{T}^d$, with equality a.e. on $\{m > 0\}$,
  3. The transport equation (`def:transport-strong`, lines 271–274) holds:
     $$\int_{\mathbb{T}^d} \bigl[(m - 1)\varphi + J(x, Du, m) \cdot D\varphi\bigr] \, dx = 0 \quad \forall \varphi \in C^\infty(\mathbb{T}^d).$$

## 2. Binder and Hypothesis Table

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{d : ℕ}` | `source` | Spatial dimension $d \in \mathbb{N}$ (line 244). |
| `(V : (Fin d → ℝ) → ℝ)` | `source` | Potential $V(x)$ on the coordinate model. |
| `(H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ)` | `source` | Hamiltonian $H(x, p, m)$. |
| `(J : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))` | `source` | Extended flux $J(x, p, m)$ from (H3) (`a:mDpHat0`) or Remark 2.6 (`rmk:implied-a`). |
| `(Du : Fin d → (Fin d → ℝ) → ℝ)` | `source` | Coordinate weak partial derivatives $Du = (\partial_1 u, \dots, \partial_d u)$. |
| `(m : (Fin d → ℝ) → ℝ)` | `source` | Density function $m(x)$. |
| `(u : (Fin d → ℝ) → ℝ)` | `source` | Value function $u(x)$. |

## 3. Five Separate Verdicts for the Definition

1. **Verdict on Body (`PASS`):** `IsStrongSolution V H J Du m u` conjoins `MemLp m 1 (volume.restrict (UnitCube d))`, `MemLp u 1 (volume.restrict (UnitCube d))`, `∀ᵐ x ∂(volume.restrict (UnitCube d)), 0 ≤ m x`, `∀ i, HasWeakDerivPer i u (Du i)` (which includes `MemLp (Du i) 1`), `IsStrongSolutionHJB V H Du m u`, and `IsStrongSolutionTransport J Du m` (which includes `Integrable m`, `Integrable (fun x => J x (fun i => Du i x) (m x))`, and the weak transport identity against all `SmoothPeriodic φ`). As recorded in `docs/SPEC_CHANGES.md` ("4 November 2026: FGU periodic weak derivative and solution definitions"), this packages all candidate conditions of Definition 1.2 (`def:strong`).
2. **Verdict on Carrier/Type (`PASS`):** `IsStrongSolution` is a `Prop`-valued predicate on `(V : (Fin d → ℝ) → ℝ)`, `(H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → ℝ)`, `(J : (Fin d → ℝ) → (Fin d → ℝ) → ℝ → (Fin d → ℝ))`, `(Du : Fin d → (Fin d → ℝ) → ℝ)`, and `(m u : (Fin d → ℝ) → ℝ)`.
3. **Verdict on Representative Independence (`PASS`):** Every conjunct (`MemLp`, `∀ᵐ`, `HasWeakDerivPer`, `IsStrongSolutionHJB`, `IsStrongSolutionTransport`) depends only on the Lebesgue a.e. equivalence classes of `V`, `Du`, `m`, and `u` on `UnitCube d`.
4. **Verdict on Characterizing the Source Concept (`PASS`):** Under the data assumptions (H1)–(H3) supplied by the hypotheses of the surrounding main theorems (`exists_strongSolution_simplePowerGrowth` and `exists_strongSolution_congestionGrowth`), `IsStrongSolution V H J Du m u` characterizes Definition 1.2 (`def:strong`) of `@ferreiraSolvingMeanFieldGames2025`.
5. **Verdict on Arbitrary Choice / Junk Values (`PASS`):** Requiring `MemLp u 1`, `MemLp (Du i) 1` (via `HasWeakDerivPer`), `Integrable m`, and `Integrable (fun x => J x (fun i => Du i x) (m x))` (via `IsStrongSolutionTransport`), together with boundedness of `φ` and `partialDeriv i φ` on `UnitCube d` for `SmoothPeriodic φ`, guarantees that every integral in `HasWeakDerivPer` and `IsStrongSolutionTransport` is Bochner integrable and never hits the `0` junk value.

## 4. Mechanical Coherence Warnings

- `mfg.py coherence` reports 0 problems across 244 notes (`note: 186 upstream declarations in our statements have no note yet`). No zero-argument `Prop` declarations or hidden hypotheses exist in the closure.
