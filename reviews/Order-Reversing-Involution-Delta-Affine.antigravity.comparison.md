# Fidelity audit: `Order-Reversing-Involution-Delta-Affine`

- **Note:** `vault/AnalysisBase/Convex/Order-Reversing-Involution-Delta-Affine.md`
- **Lean declarations:**
  - `AnalysisBase.Convex.orderReversingInvolution_deltaFn_exists_affineFn`
  - `AnalysisBase.Convex.orderReversingInvolution_affineFn_exists_deltaFn`
- **Challenge:** `Challenges/AnalysisBase/Convex/LegendreCharacterization.lean` (lines 47–63) and `Challenges/AnalysisBase/Convex/LegendreCharacterization.json`
- **Implementation:** `lean/AnalysisBase/Convex/LegendreCharacterizationLemmas/Basic.lean` (lines 535–615), re-exported via `lean/AnalysisBase/Convex/LegendreCharacterization.lean`
- **Fingerprint:** `5909dc78895e75c427787406e91eb07e699c4cd877489356ff2c4c6a13b5f682`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix C, Lemma C.6 (`appendix-L-characterization.tex`, lines 186–188; proof lines 191–230), under the standing setup of lines 20–50 and delta-type/affine notation of lines 90–98 and 196, 238.

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `appendix-L-characterization.tex` (lines 20–50, 90–98, 186–230):
- **Standing setting:** $\mathrm{Cvx}(\mathbb{R}^n)$ denotes the Artstein-Avidan–Milman class of lower semicontinuous convex functions $\phi : \mathbb{R}^n \to \mathbb{R} \cup \{\pm\infty\}$ that either never take $-\infty$ or are identically $-\infty$ (see `paper_registry/misprints/Tran2021.md`, no. 34, `TRAN-APP-C-CVX-CLASS`). $T : \mathrm{Cvx}(\mathbb{R}^n) \to \mathrm{Cvx}(\mathbb{R}^n)$ satisfies $T(T\phi) = \phi$ and $\phi \ge \psi \implies T\phi \le T\psi$.
- **Delta-type and affine functions:** For $z \in \mathbb{R}^n$ and $c \in \mathbb{R}$, $D_z + c$ equals $c$ at $z$ and $+\infty$ elsewhere. For $a \in \mathbb{R}^n$ and $s \in \mathbb{R}$, $l_a + s$ is $x \mapsto a \cdot x + s$.
- **Lemma C.6 (lines 186–188):** $T$ maps delta-type functions to affine functions, and affine functions to delta-type functions:
  1. For all $z \in \mathbb{R}^n$ and $c \in \mathbb{R}$, there exist $a \in \mathbb{R}^n$ and $s \in \mathbb{R}$ such that $T(D_z + c) = l_a + s$.
  2. For all $a \in \mathbb{R}^n$ and $s \in \mathbb{R}$, there exist $z \in \mathbb{R}^n$ and $c \in \mathbb{R}$ such that $T(l_a + s) = D_z + c$.

## Binder and hypothesis audit

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` (both theorems) | `{n : ℕ}` | source | Ambient dimension of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). Also holds at $n = 0$ without needing `1 ≤ n`. |
| `T` (both theorems) | `{T : (EuclideanSpace ℝ (Fin n) → EReal) → (EuclideanSpace ℝ (Fin n) → EReal)}` | source | Transformation acting on extended-real functions on $\mathbb{R}^n$, restricted to `CvxClass n` by `hT`. |
| `hT` (both theorems) | `(hT : IsOrderReversingInvolution T)` | source | Unfolds (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:45–49`) to the three source hypotheses below. |
| `hT.1` (conjunct 1 of `IsOrderReversingInvolution`) | `∀ {φ}, φ ∈ CvxClass n → T φ ∈ CvxClass n` | source | $T$ maps $\mathrm{Cvx}(\mathbb{R}^n)$ into $\mathrm{Cvx}(\mathbb{R}^n)$. |
| `hT.2.1` (conjunct 2 of `IsOrderReversingInvolution`) | `∀ {φ}, φ ∈ CvxClass n → T (T φ) = φ` | source | $T$ is an involution on $\mathrm{Cvx}(\mathbb{R}^n)$. |
| `hT.2.2` (conjunct 3 of `IsOrderReversingInvolution`) | `∀ {φ ψ}, φ ∈ CvxClass n → ψ ∈ CvxClass n → φ ≤ ψ → T ψ ≤ T φ` | source | $T$ is order-reversing on $\mathrm{Cvx}(\mathbb{R}^n)$. |
| `z` (in `orderReversingInvolution_deltaFn_exists_affineFn`) | `(z : EuclideanSpace ℝ (Fin n))` | source | Base point $z \in \mathbb{R}^n$ of $D_z + c$. |
| `c` (in `orderReversingInvolution_deltaFn_exists_affineFn`) | `(c : ℝ)` | source | Real shift $c \in \mathbb{R}$ of $D_z + c$. |
| `a` (in `orderReversingInvolution_affineFn_exists_deltaFn`) | `(a : EuclideanSpace ℝ (Fin n))` | source | Slope $a \in \mathbb{R}^n$ of $l_a + s$. |
| `s` (in `orderReversingInvolution_affineFn_exists_deltaFn`) | `(s : ℝ)` | source | Real intercept $s \in \mathbb{R}$ of $l_a + s$. |

No `excess` hypotheses appear.

## Constants, witnesses, and definitions in the statements

- **Witnesses and dependencies:**
  - `orderReversingInvolution_deltaFn_exists_affineFn` produces `a : EuclideanSpace ℝ (Fin n)` and `s : ℝ` depending on `T`, `z`, `c` with `T (deltaFn z c) = affineFn a s`. Uniqueness of `(a, s)` is automatic from `affineFn` (evaluating at $0$ and basis vectors), matching the source's parameter map $G_1(z, c) = (a, s)$.
  - `orderReversingInvolution_affineFn_exists_deltaFn` produces `z : EuclideanSpace ℝ (Fin n)` and `c : ℝ` depending on `T`, `a`, `s` with `T (affineFn a s) = deltaFn z c`. Uniqueness of `(z, c)` is automatic from `deltaFn`, matching $G_2(a, s) = (z, c)$.
  - The closing sentence inside Tran's proof (line 229) noting that the correspondence is one-to-one and onto is an immediate corollary of the two statements and involution, and is proved separately for the parameter maps (`deltaToAffineMap_injective`, `deltaToAffineMap_surjective` in `lean/AnalysisBase/Convex/LegendreCharacterizationLemmas/ParameterMaps.lean:83–92`), as recorded in the note.
- **Definitions in closure:**
  - `CvxClass n` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:40–41`): `{φ | ERealConvex φ ∧ LowerSemicontinuous φ ∧ ((∀ x, φ x ≠ ⊥) ∨ φ = fun _ => ⊥)}`, with `ERealConvex` (`lean/AnalysisBase/Spec/Convex/Basic.lean:52–55`). Matches the corrected Artstein-Avidan–Milman class of misprint 34 (`TRAN-APP-C-CVX-CLASS`).
  - `deltaFn z c` (`Spec/Convex/LegendreCharacterization.lean:59–61`): equals `(c : EReal)` at `z` and `⊤` elsewhere, matching $D_z + c$.
  - `affineFn a s` (`Spec/Convex/LegendreCharacterization.lean:65–67`): `fun x => ((inner ℝ a x + s : ℝ) : EReal)`, matching $l_a + s$.

## Vacuity, prose, and coherence checks

- **Non-vacuity and non-triviality:** Both theorems are satisfiable by the Legendre transform `euclideanLegendre`, for which `(deltaFn z c)* = affineFn z (-c)` and `(affineFn a s)* = deltaFn a (-s)`. Neither conclusion holds for arbitrary maps on `CvxClass n` (e.g., `T = id` fails order-reversal and does not send delta-type functions to affine functions for `n ≥ 1`). No derivatives, integrals, or divisions appear in the statements.
- **Challenge/implementation match:** `Challenges/AnalysisBase/Convex/LegendreCharacterization.lean:50–63` matches `lean/AnalysisBase/Convex/LegendreCharacterizationLemmas/Basic.lean:538–550` and `Challenges/AnalysisBase/Convex/LegendreCharacterization.json:7–8`, and `AnalysisBase.Convex.LegendreCharacterization` imports `AnalysisBase.Convex.LegendreCharacterizationLemmas`.
- **Vault note accuracy:** The note's statement, why-it-matters, proof idea, fidelity section (`appendix-L-characterization.tex`, lines 186–188 and 191–230, misprint 34, and references to `deltaToAffineMap_injective`/`deltaToAffineMap_surjective`), and vacuity check accurately reflect the Lean declarations and Tran (2021).
- **Coherence:** `mfg.py coherence` on `docs/tran-ch7-notes` reports `1245 notes, 9 problems`, none involving `Order-Reversing-Involution-Delta-Affine`.
