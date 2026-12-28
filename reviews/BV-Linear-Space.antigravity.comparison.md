# Fidelity Audit: `BV-Linear-Space`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source:** Elementary consequence (`project-lemma`) of Evans & Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (2015), Chapter 5, §5.1, Definition 5.1(i) (printed p. 194, PDF p. 210) and standing open-set convention (printed p. 193, PDF p. 209). Evans–Gariepy does not print a separately numbered theorem for closure under addition and scalar multiplication, though it refers to $BV(U)$ as "the space of functions of bounded variation in $U$" and defines the norm $\|f\|_{BV(U)} = \|f\|_{L^1(U)} + \|Df\|(U)$ (p. 197).

- **Standing assumptions and conventions (§5.1):**
  - Dimension $n \ge 1$, ambient space $\mathbb{R}^n$ with Euclidean norm and Lebesgue measure $\mathcal{L}^n$.
  - $U \subset \mathbb{R}^n$ is an open set (p. 193).
  - $BV(U)$ consists of functions $f \in L^1(U)$ with finite variational supremum $\|Df\|(U) < \infty$ (p. 194).
- **Project-lemma premises and conclusion (per `plan.md` section 7, 22 November 2026 ruling on project lemmas):**
  - Given $u, v \in BV(U)$ and $c \in \mathbb{R}$, both $u + v \in BV(U)$ and $cu \in BV(U)$.

## 2. Table of binders and hypotheses

The statement `AnalysisBase.BoundedVariation.bv_linear_space` takes no project-defined structure binders; its binders and hypotheses are:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `ruled` | Source assumes $n \ge 1$; including $d = 0$ is a dimension generalization allowed by `plan.md` section 14 (see proof sketch below). |
| `{Ω : Set (AnalysisBase.BoundedVariation.E d)}` | `source` | Domain $U \subset \mathbb{R}^d$ from Definition 5.1(i). |
| `(hΩ : IsOpen Ω)` | `standing` | Standing open-set convention of Chapter 5 (§5.1, p. 193). |
| `{u v : AnalysisBase.BoundedVariation.E d → ℝ}` | `ruled` | Ambient real-valued functions in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas; see proof sketch below). |
| `(hu : AnalysisBase.BoundedVariation.MemBV Ω u)` | `ruled` | Hypothesis $u \in BV(\Omega)$ of the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `(hv : AnalysisBase.BoundedVariation.MemBV Ω v)` | `ruled` | Hypothesis $v \in BV(\Omega)$ of the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |
| `(c : ℝ)` | `ruled` | Real scalar multiplier in the project lemma (`plan.md` section 7, decided 22 November 2026 on project lemmas). |

### Proof sketch (for the project lemma and `d = 0`)

Assume $u, v \in BV(\Omega)$ and $c \in \mathbb{R}$. Then $u$ and $v$ are integrable on `volume.restrict Ω` with `variation Ω u < ⊤` and `variation Ω v < ⊤`.
- **Addition:** `Integrable (u + v) (volume.restrict Ω)` holds by linearity of `Integrable`. For any `φ : UnitField d Ω`, `div φ.val` is continuous and compactly supported, hence bounded, so `u * div φ.val` and `v * div φ.val` are integrable on $\Omega$, giving $\int_\Omega (u + v)\operatorname{div}\varphi = \int_\Omega u\operatorname{div}\varphi + \int_\Omega v\operatorname{div}\varphi$. Applying `ENNReal.ofReal` (which is subadditive) and taking the supremum over `φ` yields `variation Ω (u + v) ≤ variation Ω u + variation Ω v < ⊤`. Thus `MemBV Ω (u + v)`.
- **Scalar multiplication:** `Integrable (c • u) (volume.restrict Ω)` holds by scalar closure of `Integrable`. If $c = 0$, `0 • u = 0` has variation $0 < \top$. If $c \ne 0$, negation preserves `UnitField d Ω` (so $\psi = \operatorname{sign}(c)\varphi \in \mathrm{UnitField}\ d\ \Omega$), giving $\int_\Omega (cu)\operatorname{div}\varphi = |c|\int_\Omega u\operatorname{div}\psi$. Taking `ENNReal.ofReal` and the supremum over `φ` gives `variation Ω (c • u) = ENNReal.ofReal |c| * variation Ω u < ⊤`. Thus `MemBV Ω (c • u)`.
- **Edge cases (`d = 0`, `Ω = ∅`):** For $d = 0$, `div φ.val = 0` so all variations are $0 < \top$, and integrability is still closed under addition and scalar multiplication. For $\Omega = \varnothing$, `volume.restrict ∅ = 0`, so every function is integrable with variation $0 < \top$.

## 3. Constants and witnesses in the conclusion

There are no existential witnesses or quantitative constants; the conclusion is the conjunction `MemBV Ω (u + v) ∧ MemBV Ω (c • u)`.

## 4. Source against note

- The note carries the `project-lemma` tag in its front matter and states plainly in its Fidelity section that this is an elementary consequence of Evans–Gariepy Definition 5.1(i) and is not a separately numbered theorem there, complying with the 22 November 2026 ruling in `plan.md` section 7.
- The Fidelity section accurately clarifies that only closure under addition and scalar multiplication is proved (not a vector-space instance, quotient, norm, or completeness), and notes $d = 0$ and empty $\Omega$.

## 5. Note against Lean

- Every binder, hypothesis, and conclusion matches term-for-term:
  - $d \in \mathbb{N}$ ↔ `{d : ℕ}`
  - $\Omega \subseteq \mathbb{R}^d$ open ↔ `{Ω : Set (E d)} (hΩ : IsOpen Ω)`
  - $u, v \in BV(\Omega)$ ↔ `{u v : E d → ℝ} (hu : MemBV Ω u) (hv : MemBV Ω v)`
  - $c \in \mathbb{R}$ ↔ `(c : ℝ)`
  - $u + v \in BV(\Omega)$ and $cu \in BV(\Omega)$ ↔ `MemBV Ω (u + v) ∧ MemBV Ω (c • u)`.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous. Take $d = 1$, $\Omega = (0, 1)$, $u = v \equiv 1$, and $c = 2$: `MemBV Ω 1` holds (`memBV_const`), and $u + v \equiv 2$, $2u \equiv 2$ are BV on $(0, 1)$.
- **Junk values:** `hu` and `hv` supply integrability on `volume.restrict Ω`, and `UnitField` supplies `ContDiff ℝ 1` with `tsupport val ⊆ Ω`, so all divergence pairings are genuine integrals with no `fderiv` or integral junk values.
- **Definitions:** `MemBV`, `variation`, `E` are from the already-approved `[[Bounded-Variation]]`.
- **Readability:** Standard, concise mathematical statement.
- **Weak targets:** Appropriate project lemma for algebraic closure of the BV class.
- **Known traps:** Ambient representatives with restricted measure and `tsupport val ⊆ Ω` are handled properly.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` produced no warnings for `BV-Linear-Space` / `bv_linear_space`.
