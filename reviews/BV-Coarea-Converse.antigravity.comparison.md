# Fidelity Audit: `BV-Coarea-Converse`

Verdict: PASS

Rechecked on 9 December 2026; the statement is unchanged.

## 1. Premises from the source (reconstructed before reading Lean)

**Source:** Evans & Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (2015), Chapter 5, §5.5, Theorem 5.9(ii) (Coarea formula for BV functions, converse, printed p. 212, PDF p. 228), with standing conventions from §5.1 (printed pp. 193–197).

- **Standing assumptions and conventions (§5.1, §5.5):**
  - Dimension $n \ge 1$, ambient space $\mathbb{R}^n$ with Euclidean norm and Lebesgue measure $\mathcal{L}^n$.
  - $U \subset \mathbb{R}^n$ is an open set (standing convention for Chapter 5, p. 193).
  - For $f : U \to \mathbb{R}$ and $t \in \mathbb{R}$, $E_t := \{x \in U \mid f(x) > t\}$, and $\|\partial E_t\|(U)$ is the perimeter of $E_t$ in $U$ (the variation of $\chi_{E_t}$ in $U$).
- **Explicit premises of Theorem 5.9(ii):**
  - $f \in L^1(U)$.
  - $\int_{-\infty}^\infty \|\partial E_t\|(U)\,dt < \infty$.
- **Conclusion of Theorem 5.9(ii):**
  - $f \in BV(U)$.

## 2. Table of binders and hypotheses

The statement `AnalysisBase.BoundedVariation.bv_coarea_converse` has no project-defined structure binders; its binders and hypotheses are:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `ruled` | Source assumes $n \ge 1$; including $d = 0$ is a dimension generalization allowed by `plan.md` section 14 (see proof sketch below). |
| `{Ω : Set (AnalysisBase.BoundedVariation.E d)}` | `source` | Domain $U \subset \mathbb{R}^d$. |
| `(hΩ : IsOpen Ω)` | `standing` | Standing assumption of Chapter 5 (§5.1, p. 193: "Throughout this chapter, $U$ denotes an open subset of $\mathbb{R}^n$"). |
| `{u : AnalysisBase.BoundedVariation.E d → ℝ}` | `source` | Ambient real-valued representative of $f$. |
| `(hu : MeasureTheory.Integrable u (MeasureTheory.volume.restrict Ω))` | `source` | Explicit hypothesis $f \in L^1(U)$. |
| `(hper : ∫⁻ (t : ℝ), variation Ω (E_t.indicator 1) < ⊤)` | `source` | Explicit hypothesis $\int_{-\infty}^\infty \|\partial E_t\|(U)\,dt < \infty$, where $E_t = \{x \mid t < u(x)\}$, using the divergence-test supremum $V_\Omega(\mathbf{1}_{E_t})$. |

### Proof sketch for `d = 0`

When $d = 0$, `E 0 = EuclideanSpace ℝ (Fin 0)` is a singleton and `div φ.val` is the empty sum $0$, so `variation Ω u = 0 < ⊤` for every $u$. Combined with `hu : Integrable u (volume.restrict Ω)`, `MemBV Ω u` holds immediately.

## 3. Constants and witnesses in the conclusion

The conclusion `MemBV Ω u` is a proposition with no existential witnesses or quantitative constants, matching Theorem 5.9(ii) in Evans–Gariepy.

## 4. Source against note

- All premises ($U$ open, $u \in L^1(\Omega)$, $\int_{\mathbb{R}} V_\Omega(\mathbf{1}_{E_t})\,dt < \infty$) and the conclusion ($u \in BV(\Omega)$) match Evans–Gariepy Theorem 5.9(ii).
- The note uses the ambient superlevel set $E_t = \{x \in \mathbb{R}^d : u(x) > t\}$ and the divergence-test supremum $V_\Omega(\mathbf{1}_{E_t})$ from `[[Bounded-Variation]]` rather than the perimeter measure mass $\|\partial E_t\|(\Omega)$, and documents both choices accurately in its Fidelity section. Because all integrals in $V_\Omega$ are over `volume.restrict Ω`, values outside $\Omega$ do not affect $V_\Omega(\mathbf{1}_{E_t})$.
- The dimension generalization to $d = 0$ is noted in the Fidelity section.

## 5. Note against Lean

- Every binder, hypothesis, and conclusion matches term-for-term:
  - $d \in \mathbb{N}$ ↔ `{d : ℕ}`
  - $\Omega \subseteq \mathbb{R}^d$ open ↔ `{Ω : Set (E d)} (hΩ : IsOpen Ω)`
  - $u : \mathbb{R}^d \to \mathbb{R}$ Lebesgue integrable on $\Omega$ ↔ `{u : E d → ℝ} (hu : Integrable u (volume.restrict Ω))`
  - $\int_{\mathbb{R}} V_\Omega(\mathbf{1}_{E_t})\,dt < \infty$ (extended nonnegative Lebesgue integral) ↔ `(hper : ∫⁻ t : ℝ, variation Ω ({x | t < u x}.indicator 1) < ⊤)`
  - $u \in BV(\Omega)$ ↔ `MemBV Ω u`.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous. Take $d = 1$, $\Omega = (0, 1)$, and $u \equiv 1$. Then $u \in L^1((0,1))$, and for every $t \in \mathbb{R}$ the superlevel set $\{x : t < 1\}$ is either $\mathbb{R}$ or $\varnothing$, so its indicator is constant on $\Omega$, giving `variation Ω = 0` for every $t$ and integral $0 < \top$.
- **Junk values:**
  - `Integrable u (volume.restrict Ω)` guarantees $u$ is a.e.-measurable on $\Omega$. For every `φ : UnitField d Ω`, `div φ.val` is continuous with compact support in $\Omega$, so $\mathbf{1}_{E_t} \operatorname{div}\varphi$ is genuinely integrable on $\Omega$, and $t \mapsto \int_\Omega \mathbf{1}_{E_t} \operatorname{div}\varphi\,dx$ is right-continuous (by dominated convergence on $\operatorname{supp}\varphi$), hence Borel measurable. Taking the supremum over a countable dense subset of $C_c^1(\Omega; \mathbb{R}^d)$ with $|\varphi| \le 1$ shows $t \mapsto V_\Omega(\mathbf{1}_{E_t})$ is Borel measurable, so the `lintegral` in `hper` is a genuine Lebesgue integral with no measurability junk-value issue.
  - Inside `variation`, `UnitField` requires `ContDiff ℝ 1` and `tsupport val ⊆ Ω`, avoiding `fderiv` junk values.
- **Definitions:** `MemBV`, `variation`, `E` are from the already-approved `[[Bounded-Variation]]`.
- **Readability:** Clear, standard mathematical statement.
- **Weak targets:** Exact formalization of Theorem 5.9(ii).
- **Known traps:** Ambient representatives with restricted measure and `tsupport val ⊆ Ω` are handled correctly.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` produced no warnings for `BV-Coarea-Converse` / `bv_coarea_converse`.
