# Fidelity audit: `Legendre-Transform-Characterization`

- **Note:** `vault/AnalysisBase/Convex/Legendre-Transform-Characterization.md`
- **Lean declaration:** `AnalysisBase.Convex.orderReversingInvolution_eq_legendre_transform`
- **Challenge:** `Challenges/AnalysisBase/Convex/LegendreCharacterization.lean` (lines 172–186) and `Challenges/AnalysisBase/Convex/LegendreCharacterization.json`
- **Implementation:** `lean/AnalysisBase/Convex/LegendreCharacterization.lean` (lines 34–47)
- **Fingerprint:** `cb4d8b13abed78fb7d3d811688633ba6a48b8b14b5d64bb5139862d066b07df9`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix C, Theorem C.1 (`thm: char of Legendre transform`, `appendix-L-characterization.tex`, lines 37–47; class setup lines 20–34).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `appendix-L-characterization.tex` (lines 20–47):
- Class $\mathrm{Cvx}(\mathbb{R}^n)$: lower semicontinuous convex functions $\phi : \mathbb{R}^n \to \mathbb{R} \cup \{\pm \infty\}$ that either never take $-\infty$ or are identically $-\infty$ (corrected Artstein-Avidan–Milman class, recorded as misprint 34 in `paper_registry/misprints/Tran2021.md`, finding `TRAN-APP-C-CVX-CLASS`), with standing $n \ge 1$.
- **Theorem C.1 (`thm: char of Legendre transform`, lines 37–47):** Assume $T : \mathrm{Cvx}(\mathbb{R}^n) \to \mathrm{Cvx}(\mathbb{R}^n)$ satisfies:
  1. $T(T\phi) = \phi$ for all $\phi \in \mathrm{Cvx}(\mathbb{R}^n)$,
  2. $\phi \ge \psi \implies T\phi \le T\psi$ for all $\phi, \psi \in \mathrm{Cvx}(\mathbb{R}^n)$.
- **Conclusion:** There exist $c_0 \in \mathbb{R}$, $v_0 \in \mathbb{R}^n$, and an invertible symmetric $n \times n$ matrix $B$ such that for all $\phi \in \mathrm{Cvx}(\mathbb{R}^n)$ and $x \in \mathbb{R}^n$,
  $$(T\phi)(x) = \phi^*(B x + v_0) + v_0 \cdot x + c_0.$$

## Binder and hypothesis audit

Every binder of `orderReversingInvolution_eq_legendre_transform` and every conjunct of `IsOrderReversingInvolution` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:45–49`) is listed below:

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Dimension $n$ of $\mathbb{R}^n$ (explicit Euclidean setting per section 14). |
| `hn` | `(hn : 1 ≤ n)` | standing | Tran's standing convention $n \ge 1$ for $\mathbb{R}^n$. Strictly necessary: for $n = 0$, $\mathrm{Cvx}(\mathbb{R}^0) \cong \mathrm{EReal}$ and the nonlinear involution $T(r) = -r/2$ ($r \ge 0$), $T(r) = -2r$ ($r < 0$), $T(\pm\infty) = \mp\infty$ satisfies `IsOrderReversingInvolution` without being of the form $c_0 - r$. |
| `T` | `{T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}` | source | Map on extended-real functions on $\mathbb{R}^n$; only values on `CvxClass n` enter. |
| `hT.1` | `∀ {φ}, φ ∈ CvxClass n → T φ ∈ CvxClass n` | source | $T$ maps $\mathrm{Cvx}(\mathbb{R}^n)$ into $\mathrm{Cvx}(\mathbb{R}^n)$ (corrected class of misprint 34). |
| `hT.2.1` | `∀ {φ}, φ ∈ CvxClass n → T (T φ) = φ` | source | Involution $T(T\phi) = \phi$ on $\mathrm{Cvx}(\mathbb{R}^n)$. |
| `hT.2.2` | `∀ {φ ψ}, φ ∈ CvxClass n → ψ ∈ CvxClass n → φ ≤ ψ → T ψ ≤ T φ` | source | Order-reversing property $\phi \ge \psi \implies T\phi \le T\psi$ on $\mathrm{Cvx}(\mathbb{R}^n)$. |

No `excess` hypotheses appear.

## Constants, witnesses, and definitions in the statement

- **Constants and witnesses:** `c₀ : ℝ`, `v₀ : EuclideanSpace ℝ (Fin n)`, and `B : Matrix (Fin n) (Fin n) ℝ` (with `IsUnit B.det` and `Bᵀ = B`) are quantified before `φ` and `x`, so they depend only on `T` (and `n`), matching Theorem C.1 verbatim.
- **Definitions checked (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean`):**
  - `CvxClass n` (lines 40–41): `{φ | ERealConvex φ ∧ LowerSemicontinuous φ ∧ ((∀ x, φ x ≠ ⊥) ∨ φ = fun _ => ⊥)}`, matching Artstein-Avidan–Milman and misprint 34.
  - `euclideanLegendre`, `matMulVec`: exact matches to $\phi^*$ and $B x$.
  - `IsUnit B.det` on `ℝ` is $\det B \ne 0$ (invertibility of $B$); `Bᵀ = B` is symmetry of $B$.

## Vacuity, prose, and coherence checks

- **Non-vacuity and junk values:** Satisfied by `T = euclideanLegendre` ($B = I_n$, $v_0 = 0$, $c_0 = 0$). `euclideanLegendre` is an `EReal` `iSup` (always defined, no junk value); no derivative, integral, or division appears.
- **Challenge/implementation match:** `Challenges/AnalysisBase/Convex/LegendreCharacterization.lean:177–186` matches `lean/AnalysisBase/Convex/LegendreCharacterization.lean:34–42` and `Challenges/AnalysisBase/Convex/LegendreCharacterization.json`.
- **Vault note accuracy:** The note's statement, why-it-matters, proof idea, fidelity section (`appendix-L-characterization.tex`, lines 37–47, label `thm: char of Legendre transform`; misprint 34 / `TRAN-APP-C-CVX-CLASS`; explicit $n = 0$ counterexample), and vacuity check accurately match the Lean theorem and Tran (2021).
- **Coherence:** `mfg.py coherence` on `docs/tran-ch7-notes` reports `1245 notes, 9 problems`, none involving `Legendre-Transform-Characterization`.
