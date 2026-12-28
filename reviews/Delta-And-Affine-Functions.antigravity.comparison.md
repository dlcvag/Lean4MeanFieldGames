# Fidelity audit: `Delta-And-Affine-Functions`

- **Note:** `vault/AnalysisBase/Convex/Delta-And-Affine-Functions.md`
- **Lean declarations (2):**
  - `AnalysisBase.Convex.deltaFn` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:59–61`)
  - `AnalysisBase.Convex.affineFn` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:65–67`)
- **Challenge:** none (definition note in `Spec/`)
- **Fingerprint:** `83222e2bfe01cdee55e43a7c14a8e37de28e1b83dd59eb335a9e1e6c7f14a347`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (2021), Appendix C (`literature/books/Tran2021/appendix-L-characterization.tex`), lines 90–98 ($D_z + c$) and lines 194–198, 238–252 ($l_a + s$).

Verdict: PASS

## Source premises (reconstructed before reading Lean/note)

In `literature/books/Tran2021/appendix-L-characterization.tex` (lines 90–98, 194–198, 238–252):
- For $z \in \mathbb{R}^n$, the indicator/delta-type function $D_z : \mathbb{R}^n \to \mathbb{R} \cup \{\pm\infty\}$ is defined by $D_z(x) = 0$ if $x = z$ and $+\infty$ if $x \neq z$; for $c \in \mathbb{R}$, $D_z + c \in \operatorname{Cvx}(\mathbb{R}^n)$ equals $c$ at $x = z$ and $+\infty$ for $x \neq z$.
- For $a \in \mathbb{R}^n$ and $s \in \mathbb{R}$, the linear function $l_a(x) = a \cdot x$ and the affine function $(l_a + s)(x) = a \cdot x + s$ lie in $\operatorname{Cvx}(\mathbb{R}^n)$ (viewed as functions $\mathbb{R}^n \to \mathbb{R} \cup \{\pm\infty\}$).

## Binder and hypothesis audit

Every binder of `AnalysisBase.Convex.deltaFn` and `AnalysisBase.Convex.affineFn` (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:59–67`) is listed below (neither uses a bundled structure):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (explicit Euclidean setting; includes $n = 0$). |
| `z` | `(z : EuclideanSpace ℝ (Fin n))` | source | Base point $z \in \mathbb{R}^n$ of $D_z + c$ (`deltaFn`). |
| `c` | `(c : ℝ)` | source | Finite value $c \in \mathbb{R}$ of $D_z + c$ at $z$ (`deltaFn`). |
| `a` | `(a : EuclideanSpace ℝ (Fin n))` | source | Slope vector $a \in \mathbb{R}^n$ of $l_a + s$ (`affineFn`). |
| `s` | `(s : ℝ)` | source | Constant offset $s \in \mathbb{R}$ of $l_a + s$ (`affineFn`). |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `deltaFn z c` is `fun x => by classical exact if x = z then (c : EReal) else ⊤`, returning `(c : EReal)` at `z` and `⊤` elsewhere.
   - `affineFn a s` is `fun x => ((inner ℝ a x + s : ℝ) : EReal)`, computing the Euclidean inner product $\langle a, x \rangle + s$ and coercing to `EReal`.
2. **Carrier / type — PASS:**
   - Uses `EuclideanSpace ℝ (Fin n)` (`plan.md` section 14) and `EReal`, matching Tran's functions $\mathbb{R}^n \to \mathbb{R} \cup \{\pm\infty\}$ in $\operatorname{Cvx}(\mathbb{R}^n)$.
3. **Well-defined independently of representatives — PASS:**
   - Direct total functions on `EuclideanSpace ℝ (Fin n)`; no quotient or choice of representatives is involved.
4. **Characterizes what the source means — PASS:**
   - Exact characterization of Tran's $D_z + c$ (lines 90–98) and $l_a + s$ (lines 194–198, 238–252). Every claim in `## Behaviour` holds for all $n \in \mathbb{N}$ (including $n = 0$): both lie in `CvxClass n`, their Legendre transforms are $l_z - c$ and $D_a - s$, and distinct parameters yield distinct functions.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - `by classical` is used only for classical equality decidability `x = z` in `if x = z then ... else ...`, which is canonical and independent of choice. No `Classical.choose`, derivatives, integrals, or divisions occur, and no junk values arise.

## Vacuity, prose, and coherence checks

- **Vacuity / non-triviality:** Both are total, injective in their parameters for every $n \in \mathbb{N}$, and populate the basic families of `CvxClass n`.
- **Docstrings and note prose:** Both docstrings (`lean/AnalysisBase/Spec/Convex/LegendreCharacterization.lean:57–64`) and `vault/AnalysisBase/Convex/Delta-And-Affine-Functions.md` match the Lean definitions cleanly (including noting misprint 19 in Remark C.7 at line 28).
- **Mechanical `mfg.py coherence` check:** No problems and no `Prop`-without-arguments warnings for `Delta-And-Affine-Functions`.
