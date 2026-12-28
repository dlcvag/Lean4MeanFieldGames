# Fidelity audit: `Fundamental-Theorem-Affine-Geometry`

- **Note:** `vault/AnalysisBase/Convex/Fundamental-Theorem-Affine-Geometry.md`
- **Lean declarations:**
  - `AnalysisBase.Convex.exists_isUnit_matrix_of_injective_image_line`
  - `AnalysisBase.Convex.exists_affineEquiv_euclidean_of_injective_image_line`
  - `AnalysisBase.Convex.exists_affineEquiv_of_injective_image_line`
- **Challenge:** `Challenges/AnalysisBase/Convex/LegendreCharacterization.lean` (lines 65–115) and `Challenges/AnalysisBase/Convex/LegendreCharacterization.json`
- **Implementation:** `lean/AnalysisBase/Convex/AffineCollineation.lean` (lines 509–629), re-exported by `AnalysisBase.Convex.LegendreCharacterization`
- **Fingerprint:** `c4640cac38c0ff1e480be0b84dc414f5322fcca29cb8b7fd6d1846102eabc15c`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix C, Lemma C.9 (`appendix-L-characterization.tex`, lines 301–308).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `appendix-L-characterization.tex` (lines 298–308):
- **Lemma C.9:** Let $m \ge 2$, and let $G : \mathbb{R}^m \to \mathbb{R}^m$ be an injective map which maps all straight lines to straight lines (meaning the image of every straight line is a straight line, as produced by Lemma C.8 for $G_1, G_2$ in line 298).
- **Conclusion:** $G$ is affine, i.e., there exists an invertible $m \times m$ real matrix $B$ such that $G(x) = G(0) + B x$ for all $x \in \mathbb{R}^m$.

## Binder and hypothesis audit

### 1. `exists_isUnit_matrix_of_injective_image_line` and `exists_affineEquiv_euclidean_of_injective_image_line`

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `m` | `{m : ℕ}` | source | Dimension $m$ of $\mathbb{R}^m$. |
| `hm` | `(hm : 2 ≤ m)` | source | Dimension condition $m \ge 2$ in Lemma C.9 (necessary: $x \mapsto x^3$ is a counterexample for $m = 1$). |
| `G` | `{G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}` | source | Map $G : \mathbb{R}^m \to \mathbb{R}^m$ (explicit Euclidean setting per section 14). |
| `hG_inj` | `(hG_inj : Function.Injective G)` | source | Injectivity of $G$. |
| `hG_line` | `∀ x y, x ≠ y → ∃ a b, a ≠ b ∧ G '' ↑line[ℝ, x, y] = ↑line[ℝ, a, b]` | source | Image of every straight line `line[ℝ, x, y]` ($x \ne y$) is a straight line `line[ℝ, a, b]` ($a \ne b$), matching Lemma C.9's hypothesis (and stronger than mere collinearity, which would fail via a set bijection $\mathbb{R}^2 \to \mathbb{R}$). |

### 2. `exists_affineEquiv_of_injective_image_line`

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `V` | `{V : Type*}` | ruled (plan.md section 14, real vector space generalization) | Generalizes $\mathbb{R}^m$ to an arbitrary finite-dimensional real vector space. |
| `[AddCommGroup V]`, `[Module ℝ V]` | typeclass instances | typing | Real vector space structure on `V`. |
| `[FiniteDimensional ℝ V]` | typeclass instance | ruled (plan.md section 14, finite-dimensional generalization of $\mathbb{R}^m$) | Ensures `Module.finrank ℝ V` is the genuine dimension (never junk `0`) and ensures an injective linear endomorphism is surjective (false in infinite dimensions, e.g., right shift on $\ell^2$). |
| `hdim` | `(hdim : 2 ≤ Module.finrank ℝ V)` | ruled (plan.md section 14, generalization of $m \ge 2$) | Dimension condition $\dim_{\mathbb{R}} V \ge 2$. |
| `G` | `{G : V → V}` | source | Map $G : V \to V$. |
| `hG_inj` | `(hG_inj : Function.Injective G)` | source | Injectivity of $G$. |
| `hG_line` | `∀ x y : V, x ≠ y → ∃ a b : V, a ≠ b ∧ G '' ↑line[ℝ, x, y] = ↑line[ℝ, a, b]` | source | Image of every straight line is a straight line. |

No `excess` hypotheses appear in any of the three declarations.

## Independent proof sketch for the section 14 generalization

Let $V$ be a finite-dimensional real vector space with $\dim_{\mathbb{R}} V \ge 2$, and let $G : V \to V$ be injective and map every straight line onto a straight line.
1. Replace $G$ by $F(x) = G(x) - G(0)$, so $F(0) = 0$ with the same hypotheses. Because $F$ maps lines onto lines and is injective, for any $x \ne y$ the image $F(\text{line}[x, y])$ is a line containing the distinct points $F(x), F(y)$, hence equals $\text{line}[F(x), F(y)]$.
2. For any 2-plane $P$ through $0$ spanned by linearly independent $u, v$, $F(P)$ is contained in the 2-plane spanned by $F(u), F(v)$ (which are linearly independent because $F$ is injective and $F(\text{line}[0, u]) = \text{line}[0, F(u)]$, so $F(v) \notin \text{line}[0, F(u)]$). Two parallel distinct lines $\ell_1, \ell_2$ in a plane are disjoint, so their images $F(\ell_1), F(\ell_2)$ are disjoint lines inside the same 2-plane, hence parallel.
3. Since $F$ preserves parallel lines, for linearly independent $x, y$ the parallelogram $(0, x, y, x + y)$ maps to a parallelogram $(0, F(x), F(y), F(x + y))$, giving $F(x + y) = F(x) + F(y)$; additivity for collinear $x, y$ follows by introducing an auxiliary vector $z$ outside $\text{span}\{x\}$ (using $\dim V \ge 2$) and writing $x + y = (x + z) + (y - z)$.
4. Because $F(\mathbb{R} x) = \mathbb{R} F(x)$ for $x \ne 0$, there is a function $\sigma_x : \mathbb{R} \to \mathbb{R}$ with $F(t x) = \sigma_x(t) F(x)$. For linearly independent $x, y$, additivity applied to $F(t(x + y)) = F(tx) + F(ty)$ shows $\sigma_x = \sigma_y = \sigma$ is independent of $x \ne 0$. Then $\sigma(s + t) = \sigma(s) + \sigma(t)$ (from additivity of $F$), $\sigma(s t) = \sigma(s) \sigma(t)$ (from $F(s(t x))$), and $\sigma(1) = 1$, so $\sigma$ is a ring endomorphism of $\mathbb{R}$. Since every ring endomorphism of $\mathbb{R}$ fixes $\mathbb{Q}$ and preserves $\ge 0$ (squares map to squares), $\sigma = \mathrm{id}_{\mathbb{R}}$.
5. Thus $F : V \to V$ is an injective $\mathbb{R}$-linear map. Since $V$ is finite-dimensional, $F$ is a linear equivalence (`LinearEquiv`), so $G(x) = G(0) + F(x)$ agrees with an affine equivalence `A : V ≃ᵃ[ℝ] V`.
6. Specializing to `V = EuclideanSpace ℝ (Fin m)` yields `exists_affineEquiv_euclidean_of_injective_image_line`, and expressing the linear part `A.linear` in the standard basis via `EuclideanSpace.equiv (Fin m) ℝ` yields an invertible matrix `B` (`IsUnit B.det`, i.e., $\det B \ne 0$) with $G(x) = G(0) + B x$, recovering Tran's Lemma C.9 verbatim.

## Constants, witnesses, vacuity, and coherence checks

- **Constants and witnesses:** `B` (or `A`) depends only on $G$ (and $m$ / $V$), matching Tran's Lemma C.9.
- **Definitions and junk values:** `line[ℝ, x, y]` is Mathlib's `affineSpan ℝ {x, y}`, which for $x \ne y$ is $\{x + t(y - x) : t \in \mathbb{R}\}$; `IsUnit B.det` on $\mathbb{R}$ is $\det B \ne 0$; `FiniteDimensional ℝ V` prevents `Module.finrank ℝ V` from taking its junk value `0`. No derivatives, integrals, or divisions occur.
- **Non-vacuity:** Satisfied by `G = id`; necessity of $m \ge 2$ shown by $x \mapsto x^3$ on $\mathbb{R}$.
- **Challenge/implementation match:** `Challenges/AnalysisBase/Convex/LegendreCharacterization.lean:72–115` matches `lean/AnalysisBase/Convex/AffineCollineation.lean:509–600` and `Challenges/AnalysisBase/Convex/LegendreCharacterization.json`.
- **Vault note accuracy:** The note's statement, why-it-matters, proof idea, fidelity section (`appendix-L-characterization.tex`, lines 301–308), and vacuity check accurately match all three Lean theorems and Tran (2021).
- **Coherence:** `mfg.py coherence` on `docs/tran-ch7-notes` reports `1245 notes, 9 problems`, none involving `Fundamental-Theorem-Affine-Geometry`.
