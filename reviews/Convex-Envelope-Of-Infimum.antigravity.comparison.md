# Fidelity audit: `Convex-Envelope-Of-Infimum`

- **Note:** `vault/AnalysisBase/Convex/Convex-Envelope-Of-Infimum.md`
- **Lean declaration:** `AnalysisBase.Convex.convexEnvelopeInf` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:53–55`)
- **Challenge:** none (definition note in `Spec/`)
- **Fingerprint:** `f187e2c263367f06b9746ab64f2461a69913d982468db82f934a2461b556d4c4`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix C (`literature/books/Tran2021/appendix-L-characterization.tex`), lines 20–21, 51–53, and 78–80 (following Artstein-Avidan and Milman).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `literature/books/Tran2021/appendix-L-characterization.tex` (lines 20–21, 51–53, 61–86):
- $\operatorname{Cvx}(\mathbb{R}^n)$ is the class of lower semicontinuous convex functions $\phi : \mathbb{R}^n \to \mathbb{R} \cup \{\pm\infty\}$ (the only element taking $-\infty$ being the constant $-\infty$ function).
- For an indexed family $\{f_\alpha\}_{\alpha \in \mathcal{A}} \subset \operatorname{Cvx}(\mathbb{R}^n)$, $\sup_\alpha f_\alpha \in \operatorname{Cvx}(\mathbb{R}^n)$, whereas $\inf_\alpha f_\alpha$ need not be convex (or lower semicontinuous).
- Line 53 introduces $\check\inf_\alpha f_\alpha$ ("the convex envelope of $\inf_\alpha f_\alpha$"), and lines 65 and 78–80 use it as an element of $\operatorname{Cvx}(\mathbb{R}^n)$ satisfying $\check\inf_\alpha f_\alpha \le f_\alpha$ for all $\alpha$ and $g \le \check\inf_\alpha f_\alpha$ for every $g \in \operatorname{Cvx}(\mathbb{R}^n)$ with $g \le \inf_\alpha f_\alpha$ — i.e., the greatest element of $\operatorname{Cvx}(\mathbb{R}^n)$ below $\inf_\alpha f_\alpha$ (the lower semicontinuous convex envelope).

## Binder and hypothesis audit

Every binder of `AnalysisBase.Convex.convexEnvelopeInf` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:53–55`) is listed below (the definition uses no bundled structure in its parameters):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (explicit Euclidean setting; includes $n = 0$). |
| `ι` | `{ι : Type*}` | source | Arbitrary index type representing the index set $\mathcal{A}$ of $\{f_\alpha\}_{\alpha \in \mathcal{A}}$ (`appendix-L-characterization.tex:51`). |
| `f` | `(f : ι → EuclideanSpace ℝ (Fin n) → EReal)` | source | Family $\{f_\alpha\}_{\alpha \in \mathcal{A}}$ of extended-real functions $\mathbb{R}^n \to [-\infty, +\infty]$; keeping membership $f_\alpha \in \operatorname{Cvx}(\mathbb{R}^n)$ outside the definition itself is harmless and matches `## Statement`. |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `fun x => ⨆ (g : {g : EuclideanSpace ℝ (Fin n) → EReal // g ∈ CvxClass n ∧ ∀ α, g ≤ f α}), g.1 x` computes the pointwise supremum over all $g \in \operatorname{CvxClass}(n)$ lying below every $f_\alpha$.
   - The subtype is always nonempty (witnessed by `fun _ => ⊥ ∈ CvxClass n`), the pointwise supremum of any nonempty subset of `CvxClass n` lies in `CvxClass n` (being either `fun _ => ⊥` or never taking `⊥`, lower semicontinuous by `lowerSemicontinuous_iSup`, and `ERealConvex`), and it is the greatest member of `CvxClass n` lying below every $f_\alpha$. For an empty family it returns `fun _ => ⊤` (since `fun _ => ⊤ ∈ CvxClass n`), and for a single $f \in \operatorname{CvxClass}(n)$ it returns $f$.
2. **Carrier / type — PASS:**
   - Uses `EuclideanSpace ℝ (Fin n)` (`plan.md` section 14), universe-polymorphic `ι : Type*`, and Mathlib's `EReal` (complete lattice $[-\infty, +\infty]$), matching Tran's $\mathbb{R}^n \to \mathbb{R} \cup \{\pm\infty\}$.
3. **Well-defined independently of representatives — PASS:**
   - No quotient representatives enter. Moreover, `∀ α, g ≤ f α` is equivalent to `g ≤ fun x => ⨅ α, f α x`, so `convexEnvelopeInf f` depends only on the pointwise infimum of the family (and is invariant under re-indexing `ι`).
4. **Characterizes what the source means — PASS:**
   - The definition uniquely characterizes the lattice meet $\bigwedge_\alpha f_\alpha$ in $\operatorname{Cvx}(\mathbb{R}^n)$ — the greatest lower semicontinuous convex function below $\inf_\alpha f_\alpha$ — which is precisely what Tran's Appendix C uses in Lemma C.2 (applying $T : \operatorname{Cvx}(\mathbb{R}^n) \to \operatorname{Cvx}(\mathbb{R}^n)$ to $\check\inf_\alpha f_\alpha$ and using $g \in \operatorname{Cvx}(\mathbb{R}^n), g \le \inf_\alpha f_\alpha \implies g \le \check\inf_\alpha f_\alpha$). The distinction between the plain convex envelope and the lower semicontinuous convex envelope is explicitly disclosed in `## Fidelity` line 31 and in the Lean docstring (`LegendreCharacterization.lean:51–52`).
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose` is used. `⨆` is taken in the complete lattice `EReal`, where arbitrary suprema are exact with no junk value (and the index subtype is always nonempty via `fun _ => ⊥`). No derivatives, integrals, or divisions occur.

## Vacuity, prose, and coherence checks

- **Vacuity / non-triviality:** Well-behaved on all edge cases: constant `⊤` for an empty family, `f` itself for a singleton `f ∈ CvxClass n`, and non-trivial convexification on multi-element families (e.g., two delta functions `deltaFn z₁ c₁`, `deltaFn z₂ c₂` give the linear segment between `(z₁, c₁)` and `(z₂, c₂)` with `⊤` outside).
- **Docstring and note prose:** The docstring (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:51–52`) and `vault/AnalysisBase/Convex/Convex-Envelope-Of-Infimum.md` match Lean accurately and disclose the lower semicontinuous convex envelope reading clearly.
- **Mechanical `mfg.py coherence` check:** No problems and no `Prop`-without-arguments warnings for `Convex-Envelope-Of-Infimum`.
