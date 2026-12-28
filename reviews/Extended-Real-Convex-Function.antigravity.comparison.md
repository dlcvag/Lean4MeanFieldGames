# Fidelity audit: `Extended-Real-Convex-Function`

- **Note:** `vault/AnalysisBase/Convex/Extended-Real-Convex-Function.md`
- **Lean declaration:** `AnalysisBase.Convex.ERealConvex` (`lean/AnalysisBase/Spec/Convex/Basic.lean:52–55`)
- **Challenge:** none (definition note in `Spec/`)
- **Fingerprint:** `09d540fc959240647a1f4f3e8bb5d76c8ac8c555dfe474cb39dcb9285979803e`
- **Source:** Ivar Ekeland and Roger Témam, *Convex Analysis and Variational Problems* (SIAM, 1999; `literature/books/foundations/EkelandTemam1999.pdf`), Chapter I, Section 2.1, Definition 2.1, eq. (2.1) (printed p. 7, PDF p. 22), extension to all of $V$ by $+\infty$ in eq. (2.5) (printed p. 8, PDF p. 23), and Proposition 2.1 (printed p. 9, PDF p. 24).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `literature/books/foundations/EkelandTemam1999.pdf` (Chapter I, Section 2.1, printed pp. 7–9, PDF pp. 22–24):
- Setting: $V$ is a real vector space, and mappings take values in $\overline{\mathbb{R}} = \mathbb{R} \cup \{-\infty, +\infty\}$.
- **Definition 2.1** (printed p. 7, eq. (2.1)): let $\mathscr{A}$ be a convex subset of $V$ and $F : \mathscr{A} \to \overline{\mathbb{R}}$. $F$ is *convex* if for every $u, v \in \mathscr{A}$ and every $\lambda \in [0, 1]$,
  $$F(\lambda u + (1 - \lambda) v) \le \lambda F(u) + (1 - \lambda) F(v)$$
  whenever the right-hand side is defined — explicitly glossed on p. 7 as: "The inequality (2.1) must therefore be valid unless $F(u) = -F(v) = \pm\infty$."
- Extension to $V$ (printed p. 8, eq. (2.5)): extending $F$ by $+\infty$ outside $\mathscr{A}$ reduces to everywhere-defined functions $F : V \to \overline{\mathbb{R}}$, and Proposition 2.1 (printed p. 9) shows $F : V \to \overline{\mathbb{R}}$ is convex if and only if its epigraph $\{(u, a) \in V \times \mathbb{R} : F(u) \le a\}$ is convex.

## Binder and hypothesis audit

Every binder of `AnalysisBase.Convex.ERealConvex` (`lean/AnalysisBase/Spec/Convex/Basic.lean:52–55`) is listed below (the definition uses no project-defined structure):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `E` | `{E : Type*}` | source | Carrier type of the real vector space $V$ (Ch. I, §2.1, p. 7). |
| `[AddCommGroup E]` | `[AddCommGroup E]` | source | Additive commutative group structure of the real vector space $V$. |
| `[Module ℝ E]` | `[Module ℝ E]` | source | Real scalar multiplication structure of the real vector space $V$. |
| `F` | `(F : E → EReal)` | source | Everywhere-defined extended-real function $F : V \to \overline{\mathbb{R}}$ (Ch. I, §2.1, pp. 7–8, eq. (2.5)). |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `∀ u v : E, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ¬(F u = ⊤ ∧ F v = ⊥) → ¬(F u = ⊥ ∧ F v = ⊤) → F (t • u + (1 - t) • v) ≤ (t : EReal) * F u + ((1 - t : ℝ) : EReal) * F v`.
   - Case analysis in Mathlib's `EReal`:
     - At $t = 0$ and $t = 1$: `EReal.zero_mul` (`0 * x = 0` for all `x : EReal`) reduces the right-hand side to `F v` or `F u`, so the inequality holds identically (`F v ≤ F v` or `F u ≤ F u`), even when one value is `⊤` or `⊥`.
     - For $0 < t < 1$: both `(t : EReal)` and `((1 - t : ℝ) : EReal)` are strictly positive. By the two opposite-infinities guards, whenever `F u = ⊤` (resp. `F v = ⊤`) the other value is not `⊥`, so the right-hand side is `⊤` and the inequality holds; whenever `F u = ⊥` (resp. `F v = ⊥`) the other value is not `⊤`, so the right-hand side is `⊥` and `F (t • u + (1 - t) • v) = ⊥` is forced; when both are finite reals, it is the ordinary real convexity inequality.
   - Hence `ERealConvex F` is strictly equivalent to convexity of the epigraph $\{(u, a) \in E \times \mathbb{R} : F(u) \le a\}$ (Ekeland–Témam Proposition 2.1, p. 9).
2. **Carrier / type — PASS:**
   - Universe-polymorphic real vector space `E` and Mathlib's `EReal` (`[-∞, +∞]`), matching Ekeland & Témam's general real vector space $V$ and everywhere-defined functions $V \to \overline{\mathbb{R}}$.
3. **Well-defined independently of representatives — PASS:**
   - Direct predicate on `F : E → EReal`; no quotient or representative choice is involved.
4. **Characterizes what the source means — PASS:**
   - Exact characterization of Ekeland & Témam Ch. I, §2.1, Definition 2.1 (eq. (2.1), printed p. 7) for everywhere-defined functions on $V$ (eq. (2.5), p. 8), including improper functions taking $-\infty$ (such as $F(x) = -\infty$ on $(-\infty, 0)$, $0$ at $0$, $+\infty$ on $(0, \infty)$).
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose`, derivatives, integrals, or divisions appear. The only potentially junk extended-real operation (`⊤ + ⊥` in `EReal`) is prevented by the two explicit guards `¬(F u = ⊤ ∧ F v = ⊥)` and `¬(F u = ⊥ ∧ F v = ⊤)`, and at the endpoints `t = 0, 1`, `EReal.zero_mul` produces the exact identity `F v ≤ F v` or `F u ≤ F u`.

## Vacuity, prose, and coherence checks

- **Vacuity / non-triviality:** Satisfiable (constants `⊥`, `⊤`, finite affine/convex functions, indicators of convex sets) and falsifiable ($F(x) = -x^2$ on $\mathbb{R}$ fails at $u = -1, v = 1, t = 1/2$).
- **Docstring and note prose:** The Lean docstring (`lean/AnalysisBase/Spec/Convex/Basic.lean:47–51`) and `vault/AnalysisBase/Convex/Extended-Real-Convex-Function.md` (`## Statement`, `## Behaviour`) are accurate. (Minor bibliographic observation in `## Fidelity` line 31: Ekeland & Témam printed p. 7, eq. (2.1) actually writes `∀ λ ∈ [0, 1]` rather than `(0, 1)` — it is Definition 2.3 on p. 9 for strict convexity that uses `]0, 1[` — and first states Definition 2.1 on a convex subset $\mathscr{A} \subset V$ before extending by $+\infty$ to all of $V$ in eq. (2.5) on p. 8. Thus Lean matches eq. (2.1) verbatim on `[0, 1]`.)
- **Mechanical `mfg.py coherence` check:** No problems and no `Prop`-without-arguments warnings for `Extended-Real-Convex-Function`.
