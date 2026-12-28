# Fidelity Audit: `BV-Box-Compactness`

Verdict: PASS

Rechecked on 9 December 2026; the statement is unchanged.

## 1. Premises from the source (reconstructed before reading Lean)

**Source:** Evans & Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition (2015), Chapter 5, §5.2.3, Theorem 5.5 (Compactness for BV functions, printed p. 203, PDF p. 219), combined with §5.2.1, Theorem 5.2 (Lower semicontinuity of variation measure, printed p. 199, PDF p. 215), and standing conventions in §5.1 (printed pp. 193–197).

- **Standing assumptions and conventions (§5.1):**
  - Dimension $n \ge 1$, ambient space $\mathbb{R}^n$ with Euclidean norm and Lebesgue measure $\mathcal{L}^n$.
  - $U \subset \mathbb{R}^n$ is an open set.
  - $BV(U)$ consists of functions $f \in L^1(U)$ (not identified modulo $\mathcal{L}^n$-a.e. equality, p. 194) whose variation $\|Df\|(U) = \sup\{\int_U f \operatorname{div}\varphi \, dx : \varphi \in C_c^1(U; \mathbb{R}^n), |\varphi| \le 1\} < \infty$, with norm $\|f\|_{BV(U)} = \|f\|_{L^1(U)} + \|Df\|(U)$ (p. 197).
- **Explicit premises of Theorem 5.5:**
  - $U \subset \mathbb{R}^n$ is open and bounded, with Lipschitz boundary $\partial U$.
  - $\{f_k\}_{k=1}^\infty$ is a sequence in $BV(U)$.
  - $\sup_k \|f_k\|_{BV(U)} < \infty$.
- **Conclusion of Theorem 5.5 + Theorem 5.2:**
  - There exist a strictly increasing subsequence $\{f_{k_j}\}_{j=1}^\infty$ and a function $f \in BV(U)$ such that $f_{k_j} \to f$ in $L^1(U)$ as $j \to \infty$.
  - By Theorem 5.2 applied to $\{f_{k_j}\}$ (since $L^1(U)$ convergence implies $L^1_{\mathrm{loc}}(U)$ convergence), $\|Df\|(U) \le \liminf_{j\to\infty} \|Df_{k_j}\|(U)$.

## 2. Table of binders and hypotheses

The statement `AnalysisBase.BoundedVariation.bv_box_compactness` defines the open box
$Q = \{x : E\ d \mid \forall i : \operatorname{Fin} d,\; x_i \in (a_i, b_i)\}$ and takes the following binders and hypotheses (no project-defined structure is taken as a binder; `MemBV` expands to `Integrable (u k) (volume.restrict Q) ∧ variation Q (u k) < ⊤`):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{d : ℕ}` | `ruled` | Source assumes $n \ge 1$; including $d = 0$ is a dimension generalization allowed by `plan.md` section 14 (see proof sketch below). |
| `{a b : AnalysisBase.BoundedVariation.E d}` | `ruled` | Restricts the source's bounded open set with Lipschitz boundary to an open coordinate box $Q = \prod_i (a_i, b_i)$, allowed as a stepping stone by `plan.md` section 7 (22 November 2026 ruling on restricted statements); also generalizes to empty boxes ($a_i \ge b_i$ for some $i$), allowed by `plan.md` section 14 (see proof sketch below). |
| `{u : ℕ → AnalysisBase.BoundedVariation.E d → ℝ}` | `source` | Sequence $\{f_k\}$ of real-valued ambient representatives (indexed by $\mathbb{N}$ starting at $0$ rather than $1$). |
| `(hu : ∀ k, MemBV Q (u k))` | `source` | Each $u_k \in BV(Q)$, i.e., $u_k \in L^1(Q)$ and $V_Q(u_k) < \infty$. |
| `(hbound : (⨆ k, eLpNorm (u k) 1 (volume.restrict Q) + variation Q (u k)) < ⊤)` | `source` | Uniform BV bound $\sup_k (\|u_k\|_{L^1(Q)} + V_Q(u_k)) < \infty$. |

### Proof sketch for generalized edge cases (`d = 0` and empty boxes)

- **Empty box ($a_i \ge b_i$ for some $i \in \operatorname{Fin} d$):** Then $Q = \varnothing$, so `volume.restrict Q = 0`. Every function is integrable with `eLpNorm = 0`, and every `UnitField d ∅` has `tsupport φ.val ⊆ ∅`, hence `φ.val = 0`, `div φ.val = 0`, and `variation ∅ f = 0`. Taking $v = 0$ and $\varphi = \mathrm{id}$ satisfies `StrictMono φ`, `MemBV ∅ 0`, `eLpNorm (u k - 0) 1 0 = 0 → 0`, and `0 ≤ liminf 0`.
- **Dimension zero ($d = 0$):** `E 0 = EuclideanSpace ℝ (Fin 0)` is a singleton $\{0\}$ with Lebesgue measure equal to the counting measure (mass $1$ at $0$), and $Q = \mathrm{univ}$. The divergence is an empty sum, so `variation Q f = 0` for every $f$. The bound `hbound < ⊤` gives $\sup_k |u_k(0)| < \infty$. By Bolzano–Weierstrass in $\mathbb{R}$, there is a strictly increasing $\varphi : \mathbb{N} \to \mathbb{N}$ and $c \in \mathbb{R}$ with $u_{\varphi(k)}(0) \to c$. Setting $v \equiv c$, $v$ is integrable on the finite-measure singleton, `variation Q v = 0`, `eLpNorm (u (φ k) - v) 1 (volume.restrict univ) = ENNReal.ofReal |u (φ k) 0 - c| → 0`, and `0 ≤ liminf 0`.

## 3. Constants and witnesses in the conclusion

The conclusion produces existential witnesses `v : E d → ℝ` and `φ : ℕ → ℕ` (a limit function and a strictly increasing subsequence index map), which may depend on `d`, `a`, `b`, and `u`. There are no quantitative constants in the conclusion. This matches Evans–Gariepy Theorem 5.5 exactly.

## 4. Source against note

- **Restriction (stepping stone):** Evans–Gariepy Theorem 5.5 applies to any bounded open set $U \subset \mathbb{R}^n$ with Lipschitz boundary. This note restricts to open coordinate boxes $Q$. Under the 22 November 2026 ruling in `plan.md` section 7, all three required conditions are met:
  1. Both the title ("Compactness of BV functions on an open box") and Statement explicitly name the coordinate box $Q$.
  2. The Statement is true as written (including $d = 0$ and empty boxes).
  3. The Fidelity section explicitly states that Evans–Gariepy Theorem 5.5 proves compactness on bounded open sets with Lipschitz boundary and that the formal result restricts that geometry to open coordinate boxes.
- **Lower semicontinuity:** The note combines Theorem 5.5 with Theorem 5.2 (p. 199) along the extracted subsequence, and explains this in the Fidelity section.
- **Variation definition:** The note uses the divergence-test supremum $V_Q$ from `[[Bounded-Variation]]` rather than the derivative measure mass $\|Df\|(U)$, which is documented in the Fidelity section.

## 5. Note against Lean

- Every quantifier, binder, and predicate in the note's Statement matches `AnalysisBase.BoundedVariation.bv_box_compactness` in `Challenges.AnalysisBase.BoundedVariation.BoxCompactness`:
  - $d \in \mathbb{N}$ (including $d = 0$) and $a, b \in \mathbb{R}^d$ with arbitrary endpoints match `{d : ℕ} {a b : E d}`.
  - $Q = \{x \in \mathbb{R}^d : a_i < x_i < b_i \text{ for every } i\}$ matches `{x | ∀ (i : Fin d), x.ofLp i ∈ Set.Ioo (a.ofLp i) (b.ofLp i)}`.
  - $u_k \in BV(Q)$ matches `hu : ∀ k, MemBV Q (u k)`.
  - $\sup_k (\|u_k\|_{L^1(Q)} + V_Q(u_k)) < \infty$ matches `hbound : (⨆ k, eLpNorm (u k) 1 (volume.restrict Q) + variation Q (u k)) < ⊤`.
  - The conclusion $\exists v, \varphi$ strictly increasing with $v \in BV(Q)$, $\|u_{\varphi(k)} - v\|_{L^1(Q)} \to 0$, and $V_Q(v) \le \liminf_{k\to\infty} V_Q(u_{\varphi(k)})$ matches the Lean conclusion term-for-term.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous. For $d = 1$, $a = 0$, $b = 1$, $Q = (0, 1)$, and $u_k \equiv 1$, `MemBV Q 1` holds (`memBV_const`), `eLpNorm 1 1 (volume.restrict Q) = 1`, and `variation Q 1 = 0`, so the supremum is $1 < \top$.
- **Junk values:**
  - `eLpNorm (u k) 1 (volume.restrict Q)` and `eLpNorm (u (φ k) - v) 1 (volume.restrict Q)` are genuine $L^1$ norms because `hu` and `MemBV Q v` supply `Integrable` on `volume.restrict Q` for every $u_k$ and for $v$ (hence also for $u_{\varphi(k)} - v$).
  - `Filter.liminf` is taken in `ℝ≥0∞`, which is a `CompleteLinearOrder` / `CompleteLattice`, so there is no real-valued `liminf` default-zero junk value.
  - `variation` uses `UnitField` with `ContDiff ℝ 1` and `tsupport val ⊆ Q`, avoiding `fderiv` junk values.
- **Definitions:** `MemBV`, `variation`, `E` come from the already-approved definition note `[[Bounded-Variation]]`.
- **Readability:** Standard mathematical language; the coordinate-box restriction and edge cases are stated clearly.
- **Weak targets:** This is a genuine $L^1$ compactness theorem on open boxes (not a disguised lemma), properly framed as a stepping stone to the general Lipschitz-domain theorem.
- **Known traps:** Ambient representatives with restricted Lebesgue measure are handled properly; `tsupport val ⊆ Q` is used in `UnitField`; no weak-$L^1$ compactness confusion (this is strong $L^1$ compactness from a BV bound).

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` produced no warnings for `BV-Box-Compactness` / `bv_box_compactness`.
