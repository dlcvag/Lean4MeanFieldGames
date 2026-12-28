# Fidelity Audit: `Sum-Rule`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (1999), Chapter I, Section 5, Propositions I.5.6 and I.5.7 (sum rule and composition with a continuous linear operator, pp. 26–27). (Brezis 2011 treats Fenchel–Rockafellar duality in Section 1.4 without stating the subdifferential sum-and-composition rule explicitly.)

- Setting: real topological (in particular normed) vector spaces $E, F$ (not assumed complete), continuous linear operator $A : E \to F$ with adjoint $A^* : F^* \to E^*$.
- Functions: $f : E \to (-\infty, +\infty]$, $g : F \to (-\infty, +\infty]$ proper convex functions (not assumed lower semicontinuous).
- Qualification condition: there exists $x_0 \in \operatorname{dom} f$ with $Ax_0 \in \operatorname{dom} g$ such that $g$ is continuous at $Ax_0$.
- Point: $x \in E$ with $f(x) < +\infty$ and $g(Ax) < +\infty$.
- Conclusion: $\partial (f + g \circ A)(x) = \partial f(x) + A^*(\partial g(Ax))$.

## Binder and hypothesis table

Declaration audited: `AnalysisBase.Convex.sum_comp_subdifferential` (challenge `Challenges.AnalysisBase.Convex.Optimality`, lines 66–78).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E F : Type*}` | typing | Underlying carrier types of the two spaces. |
| `[NormedAddCommGroup E]`, `[NormedSpace ℝ E]` | standing | Real normed vector space $E$ (standing setting of the Convex chapter). |
| `[CompleteSpace E]` | ruled | Restricted stepping stone (decided 22 November 2026 in `plan.md` section 7, "Restricted statements and project lemmas"): Ekeland–Témam Propositions I.5.6–I.5.7 do not require completeness; the Statement names real Banach spaces, is true as written, and the Fidelity section states that this note proves less. |
| `[NormedAddCommGroup F]`, `[NormedSpace ℝ F]` | standing | Real normed vector space $F$. |
| `[CompleteSpace F]` | ruled | Restricted stepping stone (decided 22 November 2026 in `plan.md` section 7, "Restricted statements and project lemmas"): same as `[CompleteSpace E]`, explicitly named in Statement and disclosed in Fidelity. |
| `(f : E → EReal)` | source | Extended-real function $f : E \to [-\infty, +\infty]$. |
| `(g : F → EReal)` | source | Extended-real function $g : F \to [-\infty, +\infty]$. |
| `(hf : IsProper f)` | source | Properness of $f$: `∀ x, f x ≠ ⊥` and `∃ x, f x ≠ ⊤`. |
| `(hg : IsProper g)` | source | Properness of $g$: `∀ y, g y ≠ ⊥` and `∃ y, g y ≠ ⊤`. |
| `(hfc : ConvexOn ℝ {x with f x < ⊤} (fun x => (f x).toReal))` | source | Convexity of $f$ on its effective domain. |
| `(hgc : ConvexOn ℝ {y with g y < ⊤} (fun y => (g y).toReal))` | source | Convexity of $g$ on its effective domain. |
| `(hfl : LowerSemicontinuous f)` | ruled | Restricted stepping stone (decided 22 November 2026 in `plan.md` section 7, "Restricted statements and project lemmas"): Ekeland–Témam Propositions I.5.6–I.5.7 do not require lower semicontinuity; the Statement names lower semicontinuity of $f$ and $g$, is true as written, and the Fidelity section states that this note proves less. |
| `(hgl : LowerSemicontinuous g)` | ruled | Restricted stepping stone (decided 22 November 2026 in `plan.md` section 7, "Restricted statements and project lemmas"): same as `hfl`, explicitly named in Statement and disclosed in Fidelity. |
| `(A : E →L[ℝ] F)` | source | Continuous linear operator $A : E \to F$. |
| `(hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))` | source | Continuity qualification condition of Ekeland–Témam Propositions I.5.6–I.5.7. |
| `(x : E)` | source | Base point $x \in E$ where subdifferentials are evaluated. |
| `(hfx : f x < ⊤)` | source | Point $x$ lies in $\operatorname{dom} f$. |
| `(hgx : g (A x) < ⊤)` | source | Image $Ax$ lies in $\operatorname{dom} g$. |

## Theorem audit: constants, witnesses, vacuity, and junk values

- **Constants and witnesses:** Set equality of two subsets of `StrongDual ℝ E`; for each `p ∈ ∂(f + g ∘ A)(x)`, the decomposition `u ∈ ∂f(x)` and `q ∈ ∂g(Ax)` with `p = u + q.comp A` may depend on `E, F, f, g, A, x, p`, matching Ekeland–Témam Propositions I.5.6–I.5.7.
- **EReal arithmetic and junk values:** Because `hf : IsProper f` and `hg : IsProper g`, `f z ≠ ⊥` and `g (A z) ≠ ⊥` everywhere, so `f z + g (A z)` never forms `⊤ + ⊥`. At `x`, `hfx` and `hgx` ensure `f x`, `g (A x)`, and `f x + g (A x)` are all finite reals. `q.comp A` is $A^* q$.
- **Vacuity:** Trivially satisfiable, e.g. `E = F = ℝ`, `A = id`, `f x = (x^2 : EReal)`, `g y = (y^2 : EReal)`, `x = 0`, where both sides equal `{0}`.
- **Restricted-statement ruling check (`plan.md` section 7, 22 November 2026):** All three conditions are satisfied for `[CompleteSpace E]`, `[CompleteSpace F]`, `hfl`, and `hgl`.

## Note vs. Lean comparison

The vault note `vault/AnalysisBase/Convex/Sum-Rule.md` matches the Lean signature in `Challenges/AnalysisBase/Convex/Optimality.lean` exactly, including the Banach-space and lower-semicontinuity restrictions and their disclosure in the Fidelity section.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `Sum-Rule`.
