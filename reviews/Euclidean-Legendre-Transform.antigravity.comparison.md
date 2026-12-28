# Fidelity audit: `Euclidean-Legendre-Transform`

- **Note:** `vault/AnalysisBase/Convex/Euclidean-Legendre-Transform.md`
- **Lean declarations (2):**
  - `AnalysisBase.Convex.euclideanLegendre` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:71–73`)
  - `AnalysisBase.Convex.matMulVec` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:76–78`)
- **Challenge:** none (definition note in `Spec/`)
- **Fingerprint:** `6876103033679e87786c60a6ffb34dafa8ff7dddac5e8d38921d8f05d4c3abf2`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix C (`literature/books/Tran2021/appendix-L-characterization.tex`), lines 20–26 (Legendre transform $\phi^*$) and lines 43–46 (action of an $n \times n$ real matrix $B$ on $\mathbb{R}^n$).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `literature/books/Tran2021/appendix-L-characterization.tex` (lines 20–26, 43–46):
- For $\phi \in \operatorname{Cvx}(\mathbb{R}^n)$ (an extended-real function $\phi : \mathbb{R}^n \to \mathbb{R} \cup \{\pm\infty\}$), its Legendre transform $\phi^*$ is defined by
  $$\phi^*(x) = \sup_{y \in \mathbb{R}^n} \left( y \cdot x - \phi(y) \right),$$
  with standard extended-real conventions $r - (+\infty) = -\infty$ and $r - (-\infty) = +\infty$ for $r \in \mathbb{R}$.
- In Theorem C.1 (`(Tφ)(x) = φ^*(B x + v₀) + v₀ · x + c₀`), a real $n \times n$ matrix $B$ acts on $x \in \mathbb{R}^n$ by standard matrix–vector multiplication $Bx$.

## Binder and hypothesis audit

Every binder of `AnalysisBase.Convex.euclideanLegendre` and `AnalysisBase.Convex.matMulVec` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:71–78`) is listed below (neither uses a bundled structure):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (explicit Euclidean setting; includes $n = 0$). |
| `φ` | `(φ : EuclideanSpace ℝ (Fin n) → EReal)` | source | Extended-real function $\phi : \mathbb{R}^n \to [-\infty, +\infty]$ in `euclideanLegendre` (keeping membership $\phi \in \operatorname{Cvx}(\mathbb{R}^n)$ outside the definition itself is standard and matches `## Statement`). |
| `B` | `(B : Matrix (Fin n) (Fin n) ℝ)` | source | Real $n \times n$ matrix $B$ in `matMulVec`. |
| `x` | `(x : EuclideanSpace ℝ (Fin n))` | source | Input vector $x \in \mathbb{R}^n$ in both `euclideanLegendre` and `matMulVec`. |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `euclideanLegendre φ x` is `conjugate φ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) x)`, which unfolds via `lean/AnalysisBase/Spec/Convex/Basic.lean:37–39` to `⨆ y, ((inner ℝ x y : ℝ) : EReal) - φ y`. Because `inner ℝ x y = inner ℝ y x` is the real Euclidean dot product and Mathlib's `EReal` satisfies `(r : EReal) - ⊤ = ⊥` (`EReal.sub_top`) and `(r : EReal) - ⊥ = ⊤` (`EReal.coe_sub_bot`), this matches $\sup_{y \in \mathbb{R}^n}(y \cdot x - \phi(y))$ at every value (including $\phi \equiv +\infty \mapsto -\infty$ and $\phi \equiv -\infty \mapsto +\infty$, for all $n \in \mathbb{N}$).
   - `matMulVec B x` is `(EuclideanSpace.equiv (Fin n) ℝ).symm (B.mulVec (EuclideanSpace.equiv (Fin n) ℝ x))`, which computes $(Bx)_i = \sum_j B_{ij} x_j$ on `EuclideanSpace ℝ (Fin n)`.
2. **Carrier / type — PASS:**
   - Uses `EuclideanSpace ℝ (Fin n)` (`plan.md` section 14), `Matrix (Fin n) (Fin n) ℝ`, and `EReal`, matching Tran's $\mathbb{R}^n \to \mathbb{R} \cup \{\pm\infty\}$ and real $n \times n$ matrices.
3. **Well-defined independently of representatives — PASS:**
   - Both definitions are canonical total functions with no quotient or choice of representatives (`InnerProductSpace.toDual` and `EuclideanSpace.equiv` are canonical equivalences).
4. **Characterizes what the source means — PASS:**
   - Exact characterization of Tran's Euclidean Legendre transform $\phi^*$ (`appendix-L-characterization.tex:22–26`) and matrix–vector action $Bx$ (`appendix-L-characterization.tex:43–46`). Every behaviour statement in `## Behaviour` (lines 25: $\top \mapsto \bot$, $\bot \mapsto \top$, order-reversing involution on `CvxClass n`) holds for all $n \in \mathbb{N}$.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose` is used. `⨆` is taken in the complete lattice `EReal` over the nonempty type `EuclideanSpace ℝ (Fin n)`, with exact extended-real subtraction `(r : EReal) - φ y` for finite real `r`. No derivatives, integrals, division, or junk values occur.

## Vacuity, prose, and coherence checks

- **Vacuity / non-triviality:** Both are total, well-behaved for all $n \in \mathbb{N}$ (including $n = 0$), and match the identities tested on `deltaFn`, `affineFn`, and `CvxClass n`.
- **Docstrings and note prose:** Both docstrings (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:69–75`) and `vault/AnalysisBase/Convex/Euclidean-Legendre-Transform.md` match the Lean definitions accurately.
- **Mechanical `mfg.py coherence` check:** No problems and no `Prop`-without-arguments warnings for `Euclidean-Legendre-Transform`.
