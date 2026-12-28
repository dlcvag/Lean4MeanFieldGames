# Fidelity Audit: `Distance-Duality`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), `literature/books/foundations/Brezis2011.pdf`, Section 1.4, Example 3, equation (19), printed p. 16 (PDF p. 31). (Ekeland and Témam, *Convex Analysis and Variational Problems*, 1999, does not state this distance formula explicitly.)

- Standing setting of Brezis Chapter 1: $E$ is a real normed vector space (not assumed complete), with continuous dual $E^*$.
- Hypotheses of Example 3:
  - $K \subseteq E$ is a **nonempty** **convex** subset of $E$ (not assumed closed).
  - $x_0 \in E$.
- Conclusion of Example 3:
  $$\operatorname{dist}(x_0, K) = \inf_{x \in K} \|x - x_0\| = \max_{\substack{f \in E^* \\ \|f\| \le 1}} \{\langle f, x_0 \rangle - I_K^*(f)\},$$
  where $I_K^*(f) = \sup_{x \in K} \langle f, x \rangle$ is the support function of $K$. In particular, the supremum over the closed dual unit ball is attained by some $f \in E^*$ with $\|f\| \le 1$, which may depend on $E, K, x_0$.

## Binder and hypothesis table

Declaration audited: `AnalysisBase.Convex.distance_dual_max` (challenge `Challenges.AnalysisBase.Convex.Calculus`, lines 35–42).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type*}` | typing | Underlying carrier type of the normed space. |
| `[NormedAddCommGroup E]` | standing | Real normed vector space setting of Brezis Chapter 1. |
| `[NormedSpace ℝ E]` | standing | Real normed vector space setting of Brezis Chapter 1. |
| `[CompleteSpace E]` | ruled | Restricted stepping stone (decided 22 November 2026 in `plan.md` section 7, "Restricted statements and project lemmas"): Brezis Example 3 requires only a normed space; the Statement names completeness of $E$, the Statement is true as written, and the Fidelity section states what the source proves and that this note proves less. |
| `(C : Set E)` | source | Subset $K \subseteq E$ in Brezis Example 3. |
| `(hC : C.Nonempty)` | source | Nonemptiness of $K$ in Brezis Example 3. |
| `(hcl : IsClosed C)` | ruled | Restricted stepping stone (decided 22 November 2026 in `plan.md` section 7, "Restricted statements and project lemmas"): Brezis Example 3 does not require closedness of $K$; the Statement names closedness of $C$, the Statement is true as written, and the Fidelity section states what the source proves and that this note proves less. |
| `(hcv : Convex ℝ C)` | source | Convexity of $K$ in Brezis Example 3. |
| `(x : E)` | source | Point $x_0 \in E$ in Brezis Example 3. |

## Theorem audit: constants, witnesses, vacuity, and junk values

- **Witness dependence:** The existential witness `p : StrongDual ℝ E` with `‖p‖ ≤ 1` is quantified inside `x : E` (and `E, C`), so it may depend on `E, C, x`. This matches Brezis Example 3 ("for every $x_0 \in E$, $\operatorname{dist}(x_0, K) = \max_{f \in E^*, \|f\| \le 1} \dots$").
- **EReal arithmetic and junk values:** Because `hC : C.Nonempty`, `⨆ z ∈ C, (q z : EReal)` is never `⊥` (it lies in `(-∞, +∞]`). When `⨆ z ∈ C, (q z : EReal) = ⊤`, `(q x : EReal) - ⊤ = ⊥ ≤ (Metric.infDist x C : EReal)`, which matches the mathematical convention `⟨q, x⟩ - (+∞) = -∞ ≤ dist(x, C)`. For the attaining functional `p`, equality with the finite nonnegative real `(Metric.infDist x C : EReal)` guarantees `⨆ z ∈ C, (p z : EReal)` is finite. `Metric.infDist x C` is non-vacuous when `C.Nonempty`.
- **Vacuity:** Trivially satisfiable, e.g. `E = ℝ`, `C = {0}`, `x = 1`, where `Metric.infDist 1 {0} = 1` and `p = id` attains `1 - 0 = 1`.
- **Restricted-statement ruling check (`plan.md` section 7, 22 November 2026):** All three conditions are met: (1) the Statement explicitly states "Let $E$ be a real Banach space, $C \subseteq E$ nonempty, closed and convex ... Closedness of $C$ and completeness of $E$ are hypotheses of this note"; (2) the Statement is true as written; (3) the Fidelity section states that the source's formula needs neither closedness of $C$ nor completeness of $E$ and that this note proves less.

## Note vs. Lean comparison

The vault note `vault/AnalysisBase/Convex/Distance-Duality.md` matches the Lean signature in `Challenges/AnalysisBase/Convex/Calculus.lean` exactly, including the universal bound over `q` with `‖q‖ ≤ 1` and attainment by `p` with `‖p‖ ≤ 1`. (Minor bibliographic note: the exact source is Brezis 2011, Section 1.4, Example 3, p. 16; Ekeland and Témam 1999 does not state this formula explicitly.)

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `Distance-Duality`.
