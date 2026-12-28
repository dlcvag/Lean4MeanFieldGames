# Fidelity audit: `Legendre-Characterization-Class`

- **Note:** `vault/AnalysisBase/Convex/Legendre-Characterization-Class.md`
- **Lean declaration:** `AnalysisBase.Convex.CvxClass` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:40–41`)
- **Challenge:** none (definition note in `Spec/`)
- **Fingerprint:** `07b3b20aae5671ae2c58669e47ae5742f9d131e9e861fd90d2a69b23af5e3de7`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix C (`literature/books/Tran2021/appendix-L-characterization.tex`), lines 16–31 (following Artstein-Avidan and Milman), with recorded misprint 34 (`paper_registry/misprints/Tran2021.md:46`, finding `TRAN-APP-C-CVX-CLASS`).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `literature/books/Tran2021/appendix-L-characterization.tex` (lines 16–31):
- Line 20: $\operatorname{Cvx}(\mathbb{R}^n)$ is introduced as the class of lower semicontinuous convex functions $\phi : \mathbb{R}^n \to \mathbb{R} \cup \{\pm\infty\}$.
- Line 21: Tran immediately asserts "Clearly, the only function in $\operatorname{Cvx}(\mathbb{R}^n)$ that attains the value $-\infty$ is the constant $-\infty$ function", and line 26 asserts "$(\phi^*)^* = \phi$" for all $\phi \in \operatorname{Cvx}(\mathbb{R}^n)$.
- As recorded in misprint 34 (`paper_registry/misprints/Tran2021.md:46`, `TRAN-APP-C-CVX-CLASS`), the printed claim at line 21 is false without explicitly excluding functions that take $-\infty$ at some points and $+\infty$ elsewhere (e.g., $\phi(0) = -\infty$ and $\phi(x) = +\infty$ for $x \neq 0$, which is lower semicontinuous and convex yet has $(\phi^*)^* \equiv -\infty \neq \phi$). The intended class (from Artstein-Avidan and Milman, cited at line 16) is lower semicontinuous convex functions $\mathbb{R}^n \to [-\infty, +\infty]$ that either never take $-\infty$ or are identically $-\infty$.

## Binder and hypothesis audit

Every binder of `AnalysisBase.Convex.CvxClass` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:40–41`) is listed below (the definition uses no bundled structure in its parameters):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `(n : ℕ)` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (`appendix-L-characterization.tex:20`; explicit Euclidean setting per `plan.md` section 14; includes $n = 0$). |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `{φ | ERealConvex φ ∧ LowerSemicontinuous φ ∧ ((∀ x, φ x ≠ ⊥) ∨ φ = fun _ => ⊥)}`.
   - Captures exactly the proper lower semicontinuous convex functions on $\mathbb{R}^n$ together with the two constants `fun _ => ⊤` and `fun _ => ⊥`. Closed under arbitrary pointwise suprema (including the empty supremum `fun _ => ⊥`), contains `deltaFn` and `affineFn`, and satisfies Fenchel–Moreau biconjugation $(\phi^*)^* = \phi$.
2. **Carrier / type — PASS:**
   - `Set (EuclideanSpace ℝ (Fin n) → EReal)`, matching the explicit Euclidean setting (`plan.md` section 14) and extended real values $[-\infty, +\infty]$.
3. **Well-defined independently of representatives — PASS:**
   - Direct set-comprehension predicate on functions `EuclideanSpace ℝ (Fin n) → EReal`; no quotient or choice of representatives enters.
4. **Characterizes what the source means — PASS:**
   - Characterizes the intended Artstein-Avidan–Milman class $\operatorname{Cvx}(\mathbb{R}^n)$ used throughout Tran Appendix C (lines 20–47 and Lemmas C.2–C.6), explicitly fixing misprint 34 (`TRAN-APP-C-CVX-CLASS`) and disclosing both the printed text and the recorded misprint in `## Fidelity` (line 27) and the Lean docstring (`LegendreCharacterization.lean:37–39`).
5. **Dependence on arbitrary choice / junk values — PASS:**
   - Pure predicate built from `ERealConvex`, `LowerSemicontinuous`, and equality/inequality with `⊥`. No `Classical.choose`, derivatives, integrals, division, or junk values arise.

## Vacuity, prose, and coherence checks

- **Vacuity / non-triviality:** Nonempty (constants `⊤`, `⊥`, affine functions, delta functions) and proper subset (for $n \ge 1$, both $x \mapsto -\lVert x \rVert^2$ and $\phi(0) = \bot, \phi|_{x \neq 0} = \top$ are excluded).
- **Docstring and note prose:** The docstring (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:37–39`) and `vault/AnalysisBase/Convex/Legendre-Characterization-Class.md` match Lean accurately and properly cross-reference misprint 34 and finding `TRAN-APP-C-CVX-CLASS`.
- **Mechanical `mfg.py coherence` check:** No problems and no `Prop`-without-arguments warnings for `Legendre-Characterization-Class`.
