# Fidelity Audit: `BV-Level-Set-Perimeter-Measurable`

Verdict: PASS

Rechecked on 9 December 2026; the statement is unchanged.

## 1. Premises from the source (reconstructed before reading Lean)

**Source:** Evans & Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (2015), Chapter 5, §5.5, Lemma 5.1 (printed p. 212, PDF p. 228), with standing conventions from §5.1 (printed pp. 193–197).

- **Standing assumptions and conventions (§5.1, §5.5):**
  - Dimension $n \ge 1$, ambient space $\mathbb{R}^n$ with Euclidean norm and Lebesgue measure $\mathcal{L}^n$.
  - $U \subset \mathbb{R}^n$ is an open set (standing convention for Chapter 5, p. 193).
  - For $f : U \to \mathbb{R}$ and $t \in \mathbb{R}$, $E_t := \{x \in U \mid f(x) > t\}$, and $\|\partial E_t\|(U)$ is the perimeter of $E_t$ in $U$ (variation of $\chi_{E_t}$ in $U$).
- **Explicit premises of Lemma 5.1:**
  - $f \in BV(U)$.
- **Conclusion of Lemma 5.1:**
  - The mapping $t \mapsto \|\partial E_t\|(U)$ ($t \in \mathbb{R}$) is $\mathcal{L}^1$-measurable.

## 2. Table of binders and hypotheses

The statement `AnalysisBase.BoundedVariation.bv_levelSet_perimeter_measurable` takes no project-defined structure binders; its binders and hypotheses are:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `ruled` | Source assumes $n \ge 1$; including $d = 0$ is a dimension generalization allowed by `plan.md` section 14 (see proof sketch below). |
| `{Ω : Set (AnalysisBase.BoundedVariation.E d)}` | `source` | Domain $U \subset \mathbb{R}^d$. |
| `(hΩ : IsOpen Ω)` | `standing` | Standing assumption of Chapter 5 (§5.1, p. 193). |
| `{u : AnalysisBase.BoundedVariation.E d → ℝ}` | `source` | Ambient real-valued representative of $f$. |
| `(hu : AnalysisBase.BoundedVariation.MemBV Ω u)` | `source` | Explicit hypothesis $f \in BV(U)$. |

### Proof sketch for `d = 0`

When $d = 0$, `E 0 = EuclideanSpace ℝ (Fin 0)` is a singleton and `div φ.val` is the empty sum $0$, so `variation Ω ({x | t < u x}.indicator 1) = 0` for all $t \in \mathbb{R}$. A constant function $\mathbb{R} \to [0, \infty]$ is Borel measurable.

## 3. Constants and witnesses in the conclusion

There are no existential witnesses or quantitative constants in the conclusion; it asserts `Measurable` for the function $t \mapsto V_\Omega(\mathbf{1}_{E_t})$, matching Lemma 5.1 (and strengthening $\mathcal{L}^1$-measurability to Borel measurability).

## 4. Source against note

- All premises ($U$ open, $u \in BV(\Omega)$) match Lemma 5.1.
- The conclusion is Borel measurability, which is strictly stronger than Evans–Gariepy's $\mathcal{L}^1$-measurability; this is accurately noted in the Fidelity section.
- The use of the divergence-test supremum $V_\Omega(\mathbf{1}_{E_t})$ from `[[Bounded-Variation]]`, ambient superlevel sets, and inclusion of $d = 0$ are all documented in the Fidelity section.

## 5. Note against Lean

- Every binder, hypothesis, and conclusion matches term-for-term:
  - $d \in \mathbb{N}$ ↔ `{d : ℕ}`
  - $\Omega \subseteq \mathbb{R}^d$ open ↔ `{Ω : Set (E d)} (hΩ : IsOpen Ω)`
  - $u \in BV(\Omega)$ ↔ `{u : E d → ℝ} (hu : MemBV Ω u)`
  - $t \mapsto V_\Omega(\mathbf{1}_{E_t})$ is Borel measurable as a map $\mathbb{R} \to [0, \infty]$ ↔ `Measurable fun t => variation Ω ({x | t < u x}.indicator 1)` (where Mathlib equips both `ℝ` and `ℝ≥0∞` with their Borel $\sigma$-algebras).

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous. For $d = 1$, $\Omega = (0, 1)$, and $u \equiv 1$, `MemBV Ω 1` holds (`memBV_const`), and $t \mapsto V_\Omega(\mathbf{1}_{E_t})$ is identically $0$.
- **Junk values:** `hu` supplies `Integrable u (volume.restrict Ω)`, so $u$ is a.e.-measurable on $\Omega$. Inside `variation`, `UnitField` requires `ContDiff ℝ 1` and `tsupport val ⊆ Ω`, so `div φ.val` is continuous and compactly supported in $\Omega$, making $\mathbf{1}_{E_t} \operatorname{div}\varphi$ genuinely integrable on $\Omega$ for every $t \in \mathbb{R}$. No `fderiv` or integral junk values arise.
- **Definitions:** `MemBV`, `variation`, `E` are from the already-approved `[[Bounded-Variation]]`.
- **Readability:** Clear, standard mathematical language.
- **Weak targets:** Strengthens Lemma 5.1 (Borel measurability implies $\mathcal{L}^1$-measurability).
- **Known traps:** Ambient representatives, restricted Lebesgue measure, and `tsupport val ⊆ Ω` are all handled correctly.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` produced no warnings for `BV-Level-Set-Perimeter-Measurable` / `bv_levelSet_perimeter_measurable`.
