# Fidelity audit: `Order-Reversing-Involution-Lattice-Identities`

- **Note:** `vault/AnalysisBase/Convex/Order-Reversing-Involution-Lattice-Identities.md`
- **Lean declarations:**
  - `AnalysisBase.Convex.orderReversingInvolution_convexEnvelopeInf`
  - `AnalysisBase.Convex.orderReversingInvolution_iSup`
- **Challenge:** `Challenges/AnalysisBase/Convex/LegendreCharacterization.lean` (lines 27–45) and `Challenges/AnalysisBase/Convex/LegendreCharacterization.json`
- **Implementation:** `lean/AnalysisBase/Convex/LegendreCharacterizationLemmas/Basic.lean` (lines 313–354), re-exported via `lean/AnalysisBase/Convex/LegendreCharacterization.lean`
- **Fingerprint:** `e9cccd90fe011d811be725cedc30080e790a941cac50d459cf55452fe49d6f21`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix C, Lemma C.2 (`appendix-L-characterization.tex`, lines 61–68; proof lines 71–86), under the standing setup of lines 20–55.

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `appendix-L-characterization.tex` (lines 20–86):
- **Standing setting:** $\mathrm{Cvx}(\mathbb{R}^n)$ is the Artstein-Avidan–Milman class of lower semicontinuous convex functions $\phi : \mathbb{R}^n \to \mathbb{R} \cup \{\pm\infty\}$ that either never take $-\infty$ or are identically $-\infty$ (`paper_registry/misprints/Tran2021.md`, no. 34, `TRAN-APP-C-CVX-CLASS`). $T : \mathrm{Cvx}(\mathbb{R}^n) \to \mathrm{Cvx}(\mathbb{R}^n)$ satisfies $T(T\phi) = \phi$ and $\phi \ge \psi \implies T\phi \le T\psi$. For any family $\{f_\alpha\}_{\alpha \in \mathcal{A}} \subset \mathrm{Cvx}(\mathbb{R}^n)$, $\sup_\alpha f_\alpha \in \mathrm{Cvx}(\mathbb{R}^n)$, and $\check{\inf}_\alpha f_\alpha$ denotes the greatest element of $\mathrm{Cvx}(\mathbb{R}^n)$ lying pointwise below every $f_\alpha$ (the lower semicontinuous convex envelope of $\inf_\alpha f_\alpha$, as required by lines 73 and 80 of the proof).
- **Lemma C.2 (lines 61–68):** Fix a family $\{f_\alpha\}_{\alpha \in \mathcal{A}} \subset \mathrm{Cvx}(\mathbb{R}^n)$. Then:
  1. $T(\check{\inf}_\alpha f_\alpha) = \sup_\alpha T(f_\alpha)$,
  2. $\check{\inf}_\alpha T(f_\alpha) = T(\sup_\alpha f_\alpha)$.

## Binder and hypothesis audit

Both theorems have the same binders and hypotheses:

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` (both theorems) | `{n : ℕ}` | source | Ambient dimension of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), including $n = 0$. |
| `ι` (both theorems) | `{ι : Type*}` | source | Index type $\mathcal{A}$ of the family $\{f_\alpha\}_{\alpha \in \mathcal{A}}$, universe-polymorphic and allowing empty $\mathcal{A}$ (where both identities reduce to $T(\top) = \bot$ and $\top = T(\bot)$, which hold). |
| `T` (both theorems) | `{T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}` | source | Transformation acting on extended-real functions on $\mathbb{R}^n$, restricted to `CvxClass n` by `hT`. |
| `hT` (both theorems) | `(hT : IsOrderReversingInvolution T)` | source | Unfolds (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:45–49`) to the three source hypotheses below. |
| `hT.1` (conjunct 1 of `IsOrderReversingInvolution`) | `∀ {φ}, φ ∈ CvxClass n → T φ ∈ CvxClass n` | source | $T$ maps $\mathrm{Cvx}(\mathbb{R}^n)$ into $\mathrm{Cvx}(\mathbb{R}^n)$. |
| `hT.2.1` (conjunct 2 of `IsOrderReversingInvolution`) | `∀ {φ}, φ ∈ CvxClass n → T (T φ) = φ` | source | $T$ is an involution on $\mathrm{Cvx}(\mathbb{R}^n)$. |
| `hT.2.2` (conjunct 3 of `IsOrderReversingInvolution`) | `∀ {φ ψ}, φ ∈ CvxClass n → ψ ∈ CvxClass n → φ ≤ ψ → T ψ ≤ T φ` | source | $T$ is order-reversing on $\mathrm{Cvx}(\mathbb{R}^n)$. |
| `f` (both theorems) | `{f : ι → EuclideanSpace ℝ (Fin n) → EReal}` | source | Family $\{f_\alpha\}_{\alpha \in \mathcal{A}}$ of extended-real functions on $\mathbb{R}^n$. |
| `hf` (both theorems) | `(hf : ∀ α, f α ∈ CvxClass n)` | source | Each member $f_\alpha$ belongs to $\mathrm{Cvx}(\mathbb{R}^n)$. |

No `excess` hypotheses appear.

## Constants, witnesses, and definitions in the statements

- Neither conclusion introduces existential constants or witnesses; both are exact function equalities in `EuclideanSpace ℝ (Fin n) → EReal`.
- `CvxClass n` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:40–41`) with `ERealConvex` (`lean/AnalysisBase/Spec/Convex/Basic.lean:52–55`): matches the corrected Artstein-Avidan–Milman class of misprint 34 (`TRAN-APP-C-CVX-CLASS`).
- `convexEnvelopeInf f` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:53–55`): defined pointwise as `⨆ (g : {g // g ∈ CvxClass n ∧ ∀ α, g ≤ f α}), g.1 x`. Since `fun _ => ⊥` always lies in the index set and `CvxClass n` is closed under arbitrary pointwise suprema, `convexEnvelopeInf f` belongs to `CvxClass n` and is the greatest element of `CvxClass n` below every `f α`. Taking the lower semicontinuous convex envelope within `CvxClass n` (rather than the unclosed algebraic convex hull, which need not remain lower semicontinuous) is required for $T(\check{\inf}_\alpha f_\alpha)$ to be defined and matches Tran's proof (lines 73, 80).
- `⨆` on `EReal`: `EReal` is a complete linear order, so pointwise `⨆` is the exact supremum in $[-\infty, +\infty]$ with no boundedness junk value, including for empty `ι` (where `⨆` is `⊥` and `convexEnvelopeInf` is `⊤`).

## Vacuity, prose, and coherence checks

- **Non-vacuity and non-triviality:** Both theorems are satisfiable by `T = euclideanLegendre` and any family in `CvxClass n` (e.g., affine or delta-type functions). Neither identity holds for arbitrary maps on `CvxClass n` (e.g., `T = id` fails order-reversal and does not interchange `convexEnvelopeInf` and `⨆` for two distinct affine functions when `n ≥ 1`). No derivatives, integrals, or divisions appear in the statements.
- **Challenge/implementation match:** `Challenges/AnalysisBase/Convex/LegendreCharacterization.lean:30–45` matches `lean/AnalysisBase/Convex/LegendreCharacterizationLemmas/Basic.lean:318–354` and `Challenges/AnalysisBase/Convex/LegendreCharacterization.json:5–6`, and `AnalysisBase.Convex.LegendreCharacterization` imports `AnalysisBase.Convex.LegendreCharacterizationLemmas`.
- **Vault note accuracy:** The note's statement, why-it-matters, proof idea, fidelity section (`appendix-L-characterization.tex`, lines 61–68 and 71–86, misprint 34, lsc convex envelope, and empty index type behavior), and vacuity check accurately match the Lean declarations and Tran (2021).
- **Coherence:** `mfg.py coherence` on `docs/tran-ch7-notes` reports `1245 notes, 9 problems`, none involving `Order-Reversing-Involution-Lattice-Identities`.
