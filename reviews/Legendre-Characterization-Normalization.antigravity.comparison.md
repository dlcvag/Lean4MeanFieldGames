# Fidelity audit: `Legendre-Characterization-Normalization`

- **Note:** `vault/AnalysisBase/Convex/Legendre-Characterization-Normalization.md`
- **Lean declaration:** `AnalysisBase.Convex.orderReversingInvolution_symm_of_deltaFn_rep`
- **Challenge:** `Challenges/AnalysisBase/Convex/LegendreCharacterization.lean` (lines 152–170) and `Challenges/AnalysisBase/Convex/LegendreCharacterization.json`
- **Implementation:** `lean/AnalysisBase/Convex/LegendreCharacterizationLemmas/AffineRepresentation.lean` (lines 545–620), re-exported by `AnalysisBase.Convex.LegendreCharacterization`
- **Fingerprint:** `9aff20873215272c69aa586d2b9777ce5275ebbbd39c295b20a78789654c10ad`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix C, Lemma C.4 (`appendix-L-characterization.tex`, lines 133–143, proof lines 145–170; standing setting lines 20–50).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `appendix-L-characterization.tex` (lines 20–50, 133–143):
- Standing setting of Theorem C.1 (line 50): $T : \mathrm{Cvx}(\mathbb{R}^n) \to \mathrm{Cvx}(\mathbb{R}^n)$ satisfies $T(T\phi) = \phi$ and $\phi \ge \psi \implies T\phi \le T\psi$, on the corrected Artstein-Avidan–Milman class $\mathrm{Cvx}(\mathbb{R}^n)$ (misprint 34, `paper_registry/misprints/Tran2021.md`, `TRAN-APP-C-CVX-CLASS`).
- **Lemma C.4 (lines 133–143):** Assume there exist $c_0 \in \mathbb{R}$, $c_1 > 0$, an invertible $n \times n$ matrix $B$, and $v_0, v_1 \in \mathbb{R}^n$ such that
  $$T(D_z + c)(x) = (B z + v_1) \cdot x + v_0 \cdot z - c_1 c + c_0 \qquad \text{for all } z, x \in \mathbb{R}^n,\ c \in \mathbb{R}.$$
- **Conclusion:** $B$ is symmetric ($B^T = B$), $c_1 = 1$, $v_0 = v_1$, and for all $\phi \in \mathrm{Cvx}(\mathbb{R}^n)$ and $x \in \mathbb{R}^n$,
  $$(T\phi)(x) = \phi^*(B x + v_0) + v_0 \cdot x + c_0.$$

## Binder and hypothesis audit

Every binder of `orderReversingInvolution_symm_of_deltaFn_rep` and every conjunct of `IsOrderReversingInvolution` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:45–49`) is listed below:

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Dimension $n$ of $\mathbb{R}^n$ (explicit Euclidean setting per section 14; includes $n = 0$, where $B^T = B$ and $v_0 = v_1$ are trivial, $T(T(c)) = c$ forces $c_1 = 1$, and the formula holds for all $\phi \in \mathrm{Cvx}(\mathbb{R}^0)$). |
| `T` | `{T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}` | source | Map $T$ on extended-real functions on $\mathbb{R}^n$. |
| `hT.1` | `∀ {φ}, φ ∈ CvxClass n → T φ ∈ CvxClass n` | source | $T$ maps $\mathrm{Cvx}(\mathbb{R}^n)$ into $\mathrm{Cvx}(\mathbb{R}^n)$ (corrected class of misprint 34). |
| `hT.2.1` | `∀ {φ}, φ ∈ CvxClass n → T (T φ) = φ` | source | Involution $T(T\phi) = \phi$ on $\mathrm{Cvx}(\mathbb{R}^n)$. |
| `hT.2.2` | `∀ {φ ψ}, φ ∈ CvxClass n → ψ ∈ CvxClass n → φ ≤ ψ → T ψ ≤ T φ` | source | Order-reversing property $\phi \ge \psi \implies T\phi \le T\psi$ on $\mathrm{Cvx}(\mathbb{R}^n)$. |
| `c₀`, `c₁` | `{c₀ c₁ : ℝ}` | source | Real constants $c_0, c_1$ in Lemma C.4. |
| `B` | `{B : Matrix (Fin n) (Fin n) ℝ}` | source | $n \times n$ real matrix $B$ in Lemma C.4. |
| `v₀`, `v₁` | `{v₀ v₁ : EuclideanSpace ℝ (Fin n)}` | source | Vectors $v_0, v_1 \in \mathbb{R}^n$ in Lemma C.4. |
| `hc₁` | `(hc₁ : 0 < c₁)` | source | Positivity $c_1 > 0$ in Lemma C.4 (needed to rule out $c_1 = -1$ from $c_1^2 = 1$). |
| `hB` | `(hB : IsUnit B.det)` | source | Invertibility of $B$ in Lemma C.4 (used in the proof via $(B^T)^{-1}$). |
| `hrep` | `∀ z c x, T (deltaFn z c) x = ↑(inner ℝ (matMulVec B z + v₁) x + inner ℝ v₀ z - c₁ * c + c₀)` | source | Exact delta-type representation from Lemma C.4 (line 136). |

No `excess` hypotheses appear.

## Constants, witnesses, and definitions in the statement

- **Constants and witnesses:** None; the conclusion constrains the given parameters (`Bᵀ = B`, `c₁ = 1`, `v₀ = v₁`) and gives the normalized identity for all `φ ∈ CvxClass n` and `x : EuclideanSpace ℝ (Fin n)`.
- **Definitions checked (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean`):**
  - `CvxClass n` (lines 40–41): corrected Artstein-Avidan–Milman class of misprint 34.
  - `euclideanLegendre`, `matMulVec`, `deltaFn`: exact matches to $\phi^*$, $B x$, and $D_z + c$.
  - No derivatives, integrals, divisions, or junk suprema appear (`euclideanLegendre` is an `EReal` `iSup`, always defined).

## Vacuity, prose, and coherence checks

- **Non-vacuity:** Satisfied by `T = euclideanLegendre` with $B = I_n$, $c_1 = 1$, $v_0 = v_1 = 0$, $c_0 = 0$.
- **Challenge/implementation match:** `Challenges/AnalysisBase/Convex/LegendreCharacterization.lean:157–170` matches `lean/AnalysisBase/Convex/LegendreCharacterizationLemmas/AffineRepresentation.lean:545–557` and `Challenges/AnalysisBase/Convex/LegendreCharacterization.json`.
- **Vault note accuracy:** The note's statement, why-it-matters, proof idea, fidelity section (`appendix-L-characterization.tex`, lines 133–143, proof lines 145–170; misprint 34, finding `TRAN-APP-C-CVX-CLASS`), and vacuity check accurately match the Lean theorem and Tran (2021).
- **Coherence:** `mfg.py coherence` on `docs/tran-ch7-notes` reports `1245 notes, 9 problems`, none involving `Legendre-Characterization-Normalization`.
