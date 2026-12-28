# Fidelity audit: `Order-Reversing-Involution`

- **Note:** `vault/AnalysisBase/Convex/Order-Reversing-Involution.md`
- **Lean declaration:** `AnalysisBase.Convex.IsOrderReversingInvolution` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:45–49`)
- **Challenge:** none (definition note in `Spec/`)
- **Fingerprint:** `676071db21599040e04dc3a572c7f354fcd4cc9135c790c800dfdae6549403ac`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix C (`literature/books/Tran2021/appendix-L-characterization.tex`), Theorem C.1 (`thm: char of Legendre transform`, lines 37–47).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `literature/books/Tran2021/appendix-L-characterization.tex` (lines 37–47):
- Theorem C.1 assumes $T : \operatorname{Cvx}(\mathbb{R}^n) \to \operatorname{Cvx}(\mathbb{R}^n)$ is a transformation satisfying:
  1. $T(T\phi) = \phi$ for all $\phi \in \operatorname{Cvx}(\mathbb{R}^n)$ (involution), and
  2. $\phi \ge \psi$ implies $T\phi \le T\psi$ for all $\phi, \psi \in \operatorname{Cvx}(\mathbb{R}^n)$ (order reversal).

## Binder and hypothesis audit

Every binder of `AnalysisBase.Convex.IsOrderReversingInvolution` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:45–49`) is listed below (the definition uses no bundled structure):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (`appendix-L-characterization.tex:38`; includes $n = 0$). |
| `T` | `(T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal))` | source | Transformation $T$ of Theorem C.1, represented as a total map on functions $\mathbb{R}^n \to [-\infty, +\infty]$ with invariance `∀ φ ∈ CvxClass n, T φ ∈ CvxClass n` encoded as the first conjunct. |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `(∀ {φ}, φ ∈ CvxClass n → T φ ∈ CvxClass n) ∧ (∀ {φ}, φ ∈ CvxClass n → T (T φ) = φ) ∧ (∀ {φ ψ}, φ ∈ CvxClass n → ψ ∈ CvxClass n → φ ≤ ψ → T ψ ≤ T φ)`.
   - Encodes exactly invariance of `CvxClass n`, involution on `CvxClass n`, and pointwise order reversal on `CvxClass n`.
2. **Carrier / type — PASS:**
   - Total map `(EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)` with explicit Euclidean space (`plan.md` section 14) and `EReal`, avoiding subtype coercions while matching `## Statement` and `## Fidelity` line 31.
3. **Well-defined independently of representatives — PASS:**
   - All three conjuncts quantify strictly over `φ, ψ ∈ CvxClass n`, and the first conjunct ensures `T φ ∈ CvxClass n` so `T (T φ)` only evaluates `T` on `CvxClass n`. Thus the predicate depends solely on the restriction of `T` to `CvxClass n`.
4. **Characterizes what the source means — PASS:**
   - Exact characterization of the hypothesis of Tran Theorem C.1 (`appendix-L-characterization.tex:38–42`) on the Artstein-Avidan–Milman class `CvxClass n` (`Legendre-Characterization-Class`). All behaviour remarks in `## Behaviour` (line 25) hold for every $n \in \mathbb{N}$: the Legendre transform and its affine conjugations $\phi \mapsto \phi^*(Bx + v_0) + v_0 \cdot x + c_0$ (for invertible symmetric $B$) satisfy the predicate, and `CvxClass n` always contains distinct comparable elements ($\bot < 0 < \top$) so the identity map never satisfies it.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - Pure predicate using set membership, equality, and pointwise `≤` on `EReal`; no `Classical.choose`, derivatives, integrals, division, or junk values arise.

## Vacuity, prose, and coherence checks

- **Vacuity / non-triviality:** Satisfiable (`euclideanLegendre`) and falsifiable (`id`, since `⊥ < ⊤` are both in `CvxClass n` for all $n \in \mathbb{N}$).
- **Docstring and note prose:** The docstring (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:43–44`) and `vault/AnalysisBase/Convex/Order-Reversing-Involution.md` accurately describe `IsOrderReversingInvolution` and its relation to Tran Theorem C.1.
- **Mechanical `mfg.py coherence` check:** No problems and no `Prop`-without-arguments warnings for `Order-Reversing-Involution`.
