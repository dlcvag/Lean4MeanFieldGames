# Fidelity audit: `Legendre-Characterization-From-Delta-Representation`

- **Note:** `vault/AnalysisBase/Convex/Legendre-Characterization-From-Delta-Representation.md`
- **Lean declaration:** `AnalysisBase.Convex.orderReversingInvolution_of_deltaFn_rep`
- **Challenge:** `Challenges/AnalysisBase/Convex/LegendreCharacterization.lean` (lines 132–150) and `Challenges/AnalysisBase/Convex/LegendreCharacterization.json`
- **Implementation:** `lean/AnalysisBase/Convex/LegendreCharacterizationLemmas/AffineRepresentation.lean` (lines 305–360), re-exported by `AnalysisBase.Convex.LegendreCharacterization`
- **Fingerprint:** `999f8f655e8a1892c60c7cbfd0d944e67e526ab2e3095b9ebf539c9ae65c5ee6`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix C, Lemma C.3 (`appendix-L-characterization.tex`, lines 104–114, proof lines 116–129; standing setting lines 20–50).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `appendix-L-characterization.tex` (lines 20–50, 104–114):
- Standing setting of Theorem C.1 (line 50): $T : \mathrm{Cvx}(\mathbb{R}^n) \to \mathrm{Cvx}(\mathbb{R}^n)$ satisfies $T(T\phi) = \phi$ and $\phi \ge \psi \implies T\phi \le T\psi$, where $\mathrm{Cvx}(\mathbb{R}^n)$ is the corrected Artstein-Avidan–Milman class of misprint 34 (`paper_registry/misprints/Tran2021.md`, `TRAN-APP-C-CVX-CLASS`).
- **Lemma C.3 (lines 104–114):** Assume there exist $c_0 \in \mathbb{R}$, $c_1 > 0$, an invertible $n \times n$ matrix $B$, and $v_0, v_1 \in \mathbb{R}^n$ such that
  $$T(D_z + c)(x) = (B z + v_1) \cdot x + v_0 \cdot z - c_1 c + c_0 \qquad \text{for all } z, x \in \mathbb{R}^n,\ c \in \mathbb{R}.$$
- **Conclusion:** For all $\phi \in \mathrm{Cvx}(\mathbb{R}^n)$ and $x \in \mathbb{R}^n$,
  $$(T\phi)(x) = c_1 \phi^*(\overline{B} x + \overline{v}_0) + v_1 \cdot x + c_0, \qquad \overline{B} = B^T / c_1,\ \overline{v}_0 = v_0 / c_1.$$

## Binder and hypothesis audit

Every binder of `orderReversingInvolution_of_deltaFn_rep` and every conjunct of `IsOrderReversingInvolution` and `CvxClass` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:40–49`) is listed below:

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Dimension $n$ of $\mathbb{R}^n$ (explicit Euclidean setting per section 14; includes $n = 0$, where the identity still holds for every constant extended-real function including $\top, \bot$). |
| `T` | `{T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}` | source | Map $T$ on extended-real functions on $\mathbb{R}^n$. |
| `hT.1` | `∀ {φ}, φ ∈ CvxClass n → T φ ∈ CvxClass n` | source | $T$ preserves $\mathrm{Cvx}(\mathbb{R}^n)$ (corrected class of misprint 34). |
| `hT.2.1` | `∀ {φ}, φ ∈ CvxClass n → T (T φ) = φ` | source | Involution $T(T\phi) = \phi$ on $\mathrm{Cvx}(\mathbb{R}^n)$. |
| `hT.2.2` | `∀ {φ ψ}, φ ∈ CvxClass n → ψ ∈ CvxClass n → φ ≤ ψ → T ψ ≤ T φ` | source | Order-reversing property $\phi \ge \psi \implies T\phi \le T\psi$. |
| `c₀`, `c₁` | `{c₀ c₁ : ℝ}` | source | Real constants $c_0, c_1$ in Lemma C.3. |
| `B` | `{B : Matrix (Fin n) (Fin n) ℝ}` | source | $n \times n$ real matrix $B$ in Lemma C.3. |
| `v₀`, `v₁` | `{v₀ v₁ : EuclideanSpace ℝ (Fin n)}` | source | Vectors $v_0, v_1 \in \mathbb{R}^n$ in Lemma C.3. |
| `hc₁` | `(hc₁ : 0 < c₁)` | source | Positivity $c_1 > 0$ in Lemma C.3 (ensures `c₁⁻¹` is non-degenerate and `EReal` scaling preserves $\top, \bot$). |
| `_hB` | `(_hB : IsUnit B.det)` | source | Invertibility of $B$ explicitly stated in Lemma C.3 (line 105), even though the proof does not require it. |
| `hrep` | `∀ z c x, T (deltaFn z c) x = ↑(inner ℝ (matMulVec B z + v₁) x + inner ℝ v₀ z - c₁ * c + c₀)` | source | Exact formula on delta-type functions from Lemma C.3 (line 107). |
| `φ` | `{φ : EuclideanSpace ℝ (Fin n) → EReal}` | source | Function $\phi \in \mathrm{Cvx}(\mathbb{R}^n)$. |
| `hφ` (`ERealConvex φ`, `LowerSemicontinuous φ`, `(∀ x, φ x ≠ ⊥) ∨ φ = fun _ => ⊥`) | `(hφ : φ ∈ CvxClass n)` | source | Membership in the corrected class $\mathrm{Cvx}(\mathbb{R}^n)$ (misprint 34, `TRAN-APP-C-CVX-CLASS`). |
| `x` | `(x : EuclideanSpace ℝ (Fin n))` | source | Evaluation point $x \in \mathbb{R}^n$. |

No `excess` hypotheses appear.

## Constants, witnesses, and definitions in the statement

- **Constants and witnesses:** None (pure identity in terms of the given parameters `c₀, c₁, B, v₀, v₁`).
- **Definitions and `EReal` / junk-value check:**
  - `euclideanLegendre φ y` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:71–73`) is `conjugate φ (InnerProductSpace.toDual ℝ _ y) = ⨆ z, ((inner ℝ y z : ℝ) : EReal) - φ z`.
  - Since `hc₁ : 0 < c₁`, `c₁⁻¹` is never Lean's junk `0⁻¹ = 0`.
  - At $\phi \equiv \top$, `euclideanLegendre φ _ = ⊥` and `(c₁ : EReal) * ⊥ + ↑r = ⊥ = T(⊤) x`; at $\phi \equiv \bot$, `euclideanLegendre φ _ = ⊤` (since `EuclideanSpace ℝ (Fin n)` is nonempty for all $n \in \mathbb{N}$) and `(c₁ : EReal) * ⊤ + ↑r = ⊤ = T(⊥) x`; for proper $\phi$, the scaling and supremum agree cleanly without any `0 * ∞` or `∞ - ∞` indeterminacy.
  - `matMulVec (c₁⁻¹ • Bᵀ) x + c₁⁻¹ • v₀` equals $\overline{B} x + \overline{v}_0$ with $\overline{B} = B^T / c_1$ and $\overline{v}_0 = v_0 / c_1$.

## Vacuity, prose, and coherence checks

- **Non-vacuity:** Satisfied by `T = euclideanLegendre` with $B = I_n$, $c_1 = 1$, $v_0 = v_1 = 0$, $c_0 = 0$.
- **Challenge/implementation match:** `Challenges/AnalysisBase/Convex/LegendreCharacterization.lean:137–150` matches `lean/AnalysisBase/Convex/LegendreCharacterizationLemmas/AffineRepresentation.lean:305–317` and `Challenges/AnalysisBase/Convex/LegendreCharacterization.json`.
- **Vault note accuracy:** The statement, why-it-matters, proof idea, fidelity section (`appendix-L-characterization.tex`, lines 104–114, proof lines 116–129; misprint 34; EReal multiplication; unused `_hB`), and vacuity check accurately match the Lean theorem and Tran (2021) (with the minor observation that `c₁⁻¹` appears in the conclusion, rendered non-degenerate by `hc₁ : 0 < c₁`).
- **Coherence:** `mfg.py coherence` on `docs/tran-ch7-notes` reports `1245 notes, 9 problems`, none involving `Legendre-Characterization-From-Delta-Representation`.
