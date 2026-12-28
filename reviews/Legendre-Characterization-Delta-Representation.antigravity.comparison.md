# Fidelity audit: `Legendre-Characterization-Delta-Representation`

- **Note:** `vault/AnalysisBase/Convex/Legendre-Characterization-Delta-Representation.md`
- **Lean declaration:** `AnalysisBase.Convex.orderReversingInvolution_deltaFn_affine_rep`
- **Challenge:** `Challenges/AnalysisBase/Convex/LegendreCharacterization.lean` (lines 117–130) and `Challenges/AnalysisBase/Convex/LegendreCharacterization.json`
- **Implementation:** `lean/AnalysisBase/Convex/LegendreCharacterizationLemmas/AffineRepresentation.lean` (lines 140–180), re-exported by `AnalysisBase.Convex.LegendreCharacterization`
- **Fingerprint:** `3aefd8b3dd116b3e64b7ad77109e91ff2af0a295e9c3e0f090e77bf820c49ec3`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix C, Proposition C.5 (`prop: simplification Legendre transform`, `appendix-L-characterization.tex`, lines 179–182, equation `\eqref{eq: veri Legendre transform}` at lines 174–177, proof lines 314–340; standing setting lines 20–50).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `appendix-L-characterization.tex` (lines 20–50, 90–98, 173–182, 314–340):
- Standing class $\mathrm{Cvx}(\mathbb{R}^n)$: lower semicontinuous convex functions $\phi : \mathbb{R}^n \to \mathbb{R} \cup \{\pm \infty\}$ that either never take $-\infty$ or are identically $-\infty$ (see misprint 34 in `paper_registry/misprints/Tran2021.md`, `TRAN-APP-C-CVX-CLASS`), with standing $n \ge 1$.
- Standing setting of Theorem C.1 (lines 38–42, 50): $T : \mathrm{Cvx}(\mathbb{R}^n) \to \mathrm{Cvx}(\mathbb{R}^n)$ satisfies $T(T\phi) = \phi$ and $\phi \ge \psi \implies T\phi \le T\psi$.
- Delta-type function $D_z + c$ (lines 90–98): equals $c$ at $z$ and $+\infty$ elsewhere.
- **Proposition C.5 (`prop: simplification Legendre transform`, lines 179–182):** Under the settings of Theorem C.1, there exist $c_0 \in \mathbb{R}$, $c_1 > 0$, an invertible $n \times n$ matrix $B$, and $v_0, v_1 \in \mathbb{R}^n$ such that
  $$T(D_z + c)(x) = (B z + v_1) \cdot x + v_0 \cdot z - c_1 c + c_0 \qquad \text{for all } z, x \in \mathbb{R}^n,\ c \in \mathbb{R}.$$

## Binder and hypothesis audit

Every binder of `orderReversingInvolution_deltaFn_affine_rep` and every conjunct of `AnalysisBase.Convex.IsOrderReversingInvolution` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:45–49`) is listed below:

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Dimension $n$ of $\mathbb{R}^n$ (explicit Euclidean setting per section 14). |
| `hn` | `(hn : 1 ≤ n)` | standing | Tran's standing convention $n \ge 1$ for $\mathbb{R}^n$. Strictly necessary: for $n = 0$, $\mathrm{Cvx}(\mathbb{R}^0) \cong \mathrm{EReal}$, and the nonlinear involution $T(c) = -c/2$ ($c \ge 0$), $T(c) = -2c$ ($c < 0$), $T(\top) = \bot$, $T(\bot) = \top$ satisfies `IsOrderReversingInvolution` while failing affinity in $c$. |
| `T` | `{T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}` | source | Map on extended-real functions on $\mathbb{R}^n$, constrained on `CvxClass n` by `hT`. |
| `hT.1` | `∀ {φ}, φ ∈ CvxClass n → T φ ∈ CvxClass n` | source | $T$ maps $\mathrm{Cvx}(\mathbb{R}^n)$ into $\mathrm{Cvx}(\mathbb{R}^n)$ (using the corrected `CvxClass` of misprint 34). |
| `hT.2.1` | `∀ {φ}, φ ∈ CvxClass n → T (T φ) = φ` | source | Involution property $T(T\phi) = \phi$ on $\mathrm{Cvx}(\mathbb{R}^n)$. |
| `hT.2.2` | `∀ {φ ψ}, φ ∈ CvxClass n → ψ ∈ CvxClass n → φ ≤ ψ → T ψ ≤ T φ` | source | Order-reversing property $\phi \ge \psi \implies T\phi \le T\psi$ on $\mathrm{Cvx}(\mathbb{R}^n)$. |

No `excess` hypotheses appear.

## Constants, witnesses, and definitions in the statement

- **Constants and witnesses:** `c₀, c₁ : ℝ`, `B : Matrix (Fin n) (Fin n) ℝ`, and `v₀, v₁ : EuclideanSpace ℝ (Fin n)` depend only on `T` (and `n`), matching Proposition C.5 verbatim.
- **Definitions checked (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean`):**
  - `CvxClass n` (lines 40–41): `{φ | ERealConvex φ ∧ LowerSemicontinuous φ ∧ ((∀ x, φ x ≠ ⊥) ∨ φ = fun _ => ⊥)}`, matching the Artstein-Avidan–Milman class and recorded misprint 34 (`paper_registry/misprints/Tran2021.md`).
  - `deltaFn z c` (lines 59–61): `if x = z then (c : EReal) else ⊤`, matching $D_z + c$.
  - `matMulVec B z` (lines 76–78): `(EuclideanSpace.equiv (Fin n) ℝ).symm (B.mulVec (EuclideanSpace.equiv (Fin n) ℝ z))`, matching $B z$.
  - `IsUnit B.det` on `ℝ`: equivalent to $\det B \ne 0$, i.e., $B$ invertible.
  - Formula `((inner ℝ (matMulVec B z + v₁) x + inner ℝ v₀ z - c₁ * c + c₀ : ℝ) : EReal)` matches $(B z + v_1) \cdot x + v_0 \cdot z - c_1 c + c_0$ in signs, pairing, and order of terms.

## Vacuity, prose, and coherence checks

- **Non-vacuity and junk values:** Satisfied by the Legendre transform `euclideanLegendre` (with $B = I_n$, $c_1 = 1$, $v_0 = v_1 = 0$, $c_0 = 0$). No derivatives, integrals, divisions, or junk suprema appear in the statement.
- **Challenge/implementation match:** `Challenges/AnalysisBase/Convex/LegendreCharacterization.lean:122–130` matches `lean/AnalysisBase/Convex/LegendreCharacterizationLemmas/AffineRepresentation.lean:140–147` and `Challenges/AnalysisBase/Convex/LegendreCharacterization.json`.
- **Vault note accuracy:** The note's statement, why-it-matters, proof idea, fidelity section (`appendix-L-characterization.tex`, lines 179–182, 174–177, 314–340; explicit $n \ge 1$ explanation; misprint 34; explanation for Lemma C.8), and vacuity check accurately match the Lean theorem and Tran (2021).
- **Coherence:** `mfg.py coherence` on `docs/tran-ch7-notes` reports `1245 notes, 9 problems`, none involving `Legendre-Characterization-Delta-Representation`.
