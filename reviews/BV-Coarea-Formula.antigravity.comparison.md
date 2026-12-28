# Fidelity Audit: `BV-Coarea-Formula`

Verdict: PASS

Rechecked on 9 December 2026; the statement is unchanged.

## 1. Premises from the source (reconstructed before reading Lean)

**Source:** Evans & Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (2015), Chapter 5, §5.5, Theorem 5.9(i) (Coarea formula for BV functions, printed p. 212, PDF p. 228), with standing conventions from §5.1 (printed pp. 193–197).

- **Standing assumptions and conventions (§5.1, §5.5):**
  - Dimension $n \ge 1$, ambient space $\mathbb{R}^n$ with Euclidean norm and Lebesgue measure $\mathcal{L}^n$.
  - $U \subset \mathbb{R}^n$ is an open set (standing convention for Chapter 5, p. 193).
  - For $f : U \to \mathbb{R}$ and $t \in \mathbb{R}$, $E_t := \{x \in U \mid f(x) > t\}$, and $\|\partial E_t\|(U)$ is the perimeter of $E_t$ in $U$ (the variation of $\chi_{E_t}$ in $U$).
- **Explicit premises of Theorem 5.9(i):**
  - $f \in BV(U)$.
- **Conclusion of Theorem 5.9(i):**
  - $E_t$ has finite perimeter in $U$ (specifically $\|\partial E_t\|(U) < \infty$) for $\mathcal{L}^1$-a.e. $t \in \mathbb{R}$, and
    $$\|Df\|(U) = \int_{-\infty}^\infty \|\partial E_t\|(U)\,dt.$$

## 2. Table of binders and hypotheses

The statement `AnalysisBase.BoundedVariation.bv_coarea_formula` takes no project-defined structure binders; its binders and hypotheses are:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `ruled` | Source assumes $n \ge 1$; including $d = 0$ is a dimension generalization allowed by `plan.md` section 14 (see proof sketch below). |
| `{Ω : Set (AnalysisBase.BoundedVariation.E d)}` | `source` | Domain $U \subset \mathbb{R}^d$. |
| `(hΩ : IsOpen Ω)` | `standing` | Standing assumption of Chapter 5 (§5.1, p. 193). |
| `{u : AnalysisBase.BoundedVariation.E d → ℝ}` | `source` | Ambient real-valued representative of $f$. |
| `(hu : AnalysisBase.BoundedVariation.MemBV Ω u)` | `source` | Explicit hypothesis $f \in BV(U)$. |

### Proof sketch for `d = 0`

When $d = 0$, `E 0 = EuclideanSpace ℝ (Fin 0)` is a singleton and `div φ.val` is the empty sum $0$, so `variation Ω u = 0` and `variation Ω ({x | t < u x}.indicator 1) = 0 < ⊤` for every $t \in \mathbb{R}$. Hence the a.e. finiteness holds everywhere and both sides of the identity equal $0$.

## 3. Constants and witnesses in the conclusion

There are no existential witnesses or quantitative constants in the conclusion; it states an a.e. finiteness assertion and an exact identity in $[0, \infty]$, matching Theorem 5.9(i) of Evans–Gariepy.

## 4. Source against note

- The note matches Theorem 5.9(i) on all premises and conclusions, using the divergence-test supremum $V_\Omega$ from `[[Bounded-Variation]]` in place of the measure masses $\|Df\|(\Omega)$ and $\|\partial E_t\|(\Omega)$, which is documented in the Fidelity section.
- The note accurately documents the distinction from Evans–Gariepy's literal Definition 5.1(ii) wording ("finite perimeter in $U$" as $\chi_E \in BV(U)$, which includes $L^1(U)$ integrability): on an infinite-measure open set such as $\Omega = \mathbb{R}$ with $u = 0$, for every $t < 0$ we have $E_t = \mathbb{R}$, so $\mathbf{1}_{E_t} \notin L^1(\mathbb{R})$ even though $V_{\mathbb{R}}(\mathbf{1}_{E_t}) = 0 < \infty$. The Statement therefore gives the true finite-variation conclusion $V_\Omega(\mathbf{1}_{E_t}) < \infty$ a.e.
- The dimension generalization to $d = 0$ and the ambient-representative convention are documented in the Fidelity section.

## 5. Note against Lean

- Every binder, hypothesis, and conclusion matches term-for-term:
  - $d \in \mathbb{N}$ ↔ `{d : ℕ}`
  - $\Omega \subseteq \mathbb{R}^d$ open ↔ `{Ω : Set (E d)} (hΩ : IsOpen Ω)`
  - $u \in BV(\Omega)$ ↔ `{u : E d → ℝ} (hu : MemBV Ω u)`
  - $V_\Omega(\mathbf{1}_{E_t}) < \infty$ for Lebesgue-a.e. $t \in \mathbb{R}$ ↔ `∀ᵐ (t : ℝ), variation Ω ({x | t < u x}.indicator 1) < ⊤` (using default Lebesgue measure `volume` on `ℝ`)
  - $V_\Omega(u) = \int_{\mathbb{R}} V_\Omega(\mathbf{1}_{E_t})\,dt$ (extended nonnegative Lebesgue integral) ↔ `variation Ω u = ∫⁻ (t : ℝ), variation Ω ({x | t < u x}.indicator 1)`.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous. Take $d = 1$, $\Omega = (0, 1)$, and $u \equiv 1$: `MemBV Ω 1` holds (`memBV_const`), and both sides equal $0$.
- **Junk values:**
  - `hu` implies `Integrable u (volume.restrict Ω)`, so $u$ is a.e.-measurable on $\Omega$. Hence $t \mapsto V_\Omega(\mathbf{1}_{E_t})$ is Borel measurable (`bv_levelSet_perimeter_measurable`), and `∫⁻` is the genuine Lebesgue integral.
  - Inside `variation`, `UnitField` requires `ContDiff ℝ 1` and `tsupport val ⊆ Ω`, so `div φ.val` is continuous with compact support in $\Omega$. Thus $\mathbf{1}_{E_t} \operatorname{div}\varphi$ is genuinely integrable on $\Omega$ for every $t \in \mathbb{R}$ even when $\mathbf{1}_{E_t} \notin L^1(\Omega)$, and there is no `fderiv` or integral junk value.
- **Definitions:** `MemBV`, `variation`, `E` are from the already-approved `[[Bounded-Variation]]`.
- **Readability:** Standard mathematical language, clear and accurate.
- **Weak targets:** Exact formalization of Theorem 5.9(i).
- **Known traps:** Ambient representatives, restricted Lebesgue measure, and `tsupport val ⊆ Ω` are all handled properly.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` produced no warnings for `BV-Coarea-Formula` / `bv_coarea_formula`.
