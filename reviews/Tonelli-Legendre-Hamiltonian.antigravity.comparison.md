# Fidelity Audit: `Tonelli-Legendre-Hamiltonian`

- **Note:** `vault/PDEBase/Control/Tonelli-Legendre-Hamiltonian.md`
- **Declarations:** `PDEBase.Control.velOfMom`, `PDEBase.Control.hamOfTonelli` (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean`, lines 80–92)
- **Challenge:** none (`type: "definition"`)
- **Fingerprint:** `96bda1562606d2a2cec47a2b42f3089ebf5b9099ac662b4392acfdd6609f776d`
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/appendix-minimizers.tex` (lines 19–35, 217–241), `literature/books/Tran2021/chapter-weakkam.tex` (lines 17–38, 121–145), and `literature/books/Tran2021/chapter2-HJ.tex` (lines 488–527)
- **System / Worker:** `antigravity` / `antigravity-audit-1`

## Premises from source (before reading Lean)

In Tran (2021):

- **Standing setting of Appendix D (`appendix-minimizers.tex`, lines 17–25, display `eq: L Tonelli`) and Chapter 7 (`chapter-weakkam.tex`, lines 17–30, displays `eq: H weak KAM` and `eq: L weak KAM`):**
  - Spatial dimension $n \ge 1$ (implicit in $\mathbb{T}^n \times \mathbb{R}^n$).
  - Lagrangian $L = L(y, v) : \mathbb{T}^n \times \mathbb{R}^n \to \mathbb{R}$ satisfying $L \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ and $\theta I_n \le D^2_{vv} L(y, v) \le \theta^{-1} I_n$ for all $(y, v) \in \mathbb{T}^n \times \mathbb{R}^n$, for some $\theta > 0$.
- **Legendre transform (`chapter2-HJ.tex`, lines 488–493 and Theorem at lines 520–527):** For convex superlinear $H$ and $L$, convex duality gives $L(x, v) = \sup_{p \in \mathbb{R}^n} (p \cdot v - H(x, p))$ and $H(y, p) = L^*(y, p) = \sup_{v \in \mathbb{R}^n} (p \cdot v - L(y, v))$.
- **Hamiltonian system and Legendre inversion (`appendix-minimizers.tex`, lines 217–240; `chapter-weakkam.tex`, lines 121–145):** For a periodic Tonelli Lagrangian $L$, momentum is $p = D_v L(y, v)$. Because $D^2_{vv} L(y, v) \ge \theta I_n$ everywhere, $v \mapsto D_v L(y, v)$ is a global $C^1$ diffeomorphism of $\mathbb{R}^n$ for each $y \in \mathbb{T}^n$, with unique inverse $v = v(y, p) = D_p H(y, p)$, and the associated Hamiltonian is
  $$H(y, p) = \sup_{v \in \mathbb{R}^n} (p \cdot v - L(y, v)) = p \cdot v(y, p) - L(y, v(y, p)),$$
  which lies in $C^2(\mathbb{T}^n \times \mathbb{R}^n)$ and satisfies $D_p H(y, p) = v(y, p)$ and $D_x H(y, p) = -D_x L(y, v(y, p))$.

## Table of binders

Both `PDEBase.Control.velOfMom` and `PDEBase.Control.hamOfTonelli` share the same four binders (neither takes any hypothesis or structure binder):

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `velOfMom`: `{n : ℕ}` | `source` | Spatial and velocity dimension $n$ of $\mathbb{T}^n \times \mathbb{R}^n$ in Tran, Appendix D (`appendix-minimizers.tex`, line 17). Degenerate $n = 0$ is permitted by `ℕ` and behaves consistently (`v = 0` is the unique velocity). |
| `velOfMom`: `(L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Lagrangian $L(y, v)$ from Tran, Appendix D (`appendix-minimizers.tex`, line 17), represented unbundled on $\mathbb{R}^n \times \mathbb{R}^n$ as a $\mathbb{Z}^n$-periodic lift (`plan.md` section 14); regularity and Tonelli bounds live in `IsPeriodicTonelli`. |
| `velOfMom`: `(y : EuclideanSpace ℝ (Fin n))` | `source` | Position variable $y$ (lifted from $\mathbb{T}^n$ to $\mathbb{R}^n$). |
| `velOfMom`: `(p : EuclideanSpace ℝ (Fin n))` | `source` | Momentum variable $p \in \mathbb{R}^n$. |
| `hamOfTonelli`: `{n : ℕ}` | `source` | Spatial and momentum dimension $n$ of $\mathbb{T}^n \times \mathbb{R}^n$. |
| `hamOfTonelli`: `(L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | `source` | Lagrangian $L(y, v)$ from Tran, Appendix D, unbundled on $\mathbb{R}^n \times \mathbb{R}^n$. |
| `hamOfTonelli`: `(y : EuclideanSpace ℝ (Fin n))` | `source` | Position variable $y$ (lifted from $\mathbb{T}^n$ to $\mathbb{R}^n$). |
| `hamOfTonelli`: `(p : EuclideanSpace ℝ (Fin n))` | `source` | Momentum variable $p \in \mathbb{R}^n$. |

No `excess` binders or hypotheses.

## Definition checks

1. **Body:**
   - `velOfMom L y p` is `open Classical in if h : ∃ v, DvL L y v = p then Classical.choose h else 0`. Here `DvL L y v = gradient (L y) v` (`lean/PDEBase/Spec/Control/Action.lean`, line 41), which equals the Euclidean gradient $D_v L(y, v)$ whenever $v \mapsto L(y, v)$ is differentiable. Under `IsPeriodicTonelli L θ`, $L \in C^2$, $v \mapsto D_v L(y, v)$ is strongly monotone and surjective (`existsUnique_DvL_eq` in `lean/PDEBase/Control/MinimizerRegularity.lean`), so the `if` branch is always taken and returns the unique velocity solving $D_v L(y, v) = p$.
   - `hamOfTonelli L y p` is `inner ℝ p (velOfMom L y p) - L y (velOfMom L y p)`, which matches $H(y, p) = p \cdot v(y, p) - L(y, v(y, p))$ verbatim.
   - Both bodies match the note's `## Statement` and their Lean docstrings (`lean/PDEBase/Spec/Control/PeriodicTonelli.lean`, lines 80–92).

2. **Carrier or type:**
   - `velOfMom` has type `EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ` in `L` and maps `(y, p) : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` to `EuclideanSpace ℝ (Fin n)`.
   - `hamOfTonelli` takes the same arguments and returns `ℝ`.
   - This matches the project's explicit Euclidean representation of $\mathbb{T}^n \times \mathbb{R}^n$ via $\mathbb{Z}^n$-periodic lifts (`plan.md` section 14). Using `EuclideanSpace ℝ (Fin n)` directly rather than the `abbrev Euc n` is definitionally identical.

3. **Representative independence:**
   - **Torus lift representative $y$:** Under `IsPeriodicTonelli L θ`, `L (y + k) v = L y v` for every integer shift $k \in \mathbb{Z}^n$ and every $v \in \mathbb{R}^n$. Hence `L (y + k) = L y`, so `DvL L (y + k) v = DvL L y v` for all $v$, which implies `velOfMom L (y + k) p = velOfMom L y p` and `hamOfTonelli L (y + k) p = hamOfTonelli L y p`. Both descend well-definedly to $\mathbb{T}^n \times \mathbb{R}^n$, independently of the $\mathbb{R}^n$-representative of $y$.
   - **Solution representative $v$:** Under `IsPeriodicTonelli L θ`, strong monotonicity (`θ * ‖v₁ - v₂‖^2 ≤ ⟪DvL L y v₁ - DvL L y v₂, v₁ - v₂⟫`) implies `∃! v, DvL L y v = p` for every `(y, p)` (including the degenerate case `n = 0`, where `EuclideanSpace ℝ (Fin 0)` is a singleton). Thus the velocity $v$ is unique, and neither `velOfMom` nor `hamOfTonelli` depends on a choice of representative.

4. **Characterization vs source:**
   - Tran's Hamiltonian $H$ is the Legendre transform $H(y, p) = \sup_{v \in \mathbb{R}^n} (p \cdot v - L(y, v))$ (`chapter2-HJ.tex`, lines 488–527), used in Appendix D (`appendix-minimizers.tex`, lines 217–240) and Chapter 7 (`chapter-weakkam.tex`, lines 17–38, 121–145) under `eq: L Tonelli`.
   - Under `IsPeriodicTonelli L θ`, `hamOfTonelli L y p` is an exact characterization (not merely a weak consequence) of the Legendre transform: by strict convexity of $v \mapsto L(y, v)$, the concave function $v \mapsto p \cdot v - L(y, v)$ attains its unique global maximum at the unique solution $v_0 = \operatorname{velOfMom}(L, y, p)$ of $D_v L(y, v_0) = p$, giving `hamOfTonelli L y p = ⨆ v, (inner ℝ p v - L y v)` (proved in `PDEBase.Control.hamOfTonelli_eq_iSup`, `lean/PDEBase/Control/MinimizerRegularity.lean`, line 171). Moreover, `velOfMom L` is $C^1$ (`contDiff_velOfMom`, line 224) and `DvL (hamOfTonelli L) y p = velOfMom L y p` and `DxL (hamOfTonelli L) y p = -DxL L y (velOfMom L y p)` (`DvL_hamOfTonelli`, line 344; `DxL_hamOfTonelli`, line 357), matching Tran's Hamilton system.
   - Outside `IsPeriodicTonelli`, `hamOfTonelli` does not characterize the Legendre supremum (e.g., for $L(y, v) = -\frac{1}{2}\|v\|^2$, `velOfMom L y p = -p` and `hamOfTonelli L y p = -\frac{1}{2}\|p\|^2` whereas $\sup_v (p \cdot v - L(y, v)) = +\infty$; for $L \equiv 0$ and $p \neq 0$, `hamOfTonelli L y p = 0` instead of $+\infty$). This is properly scoped by the name (`hamOfTonelli`), title, and explicit disclosure in `## Statement`, `## Behaviour`, and `## Fidelity`.

5. **Arbitrary choice and junk values:**
   - `velOfMom` invokes `Classical.choose` on `∃ v, DvL L y v = p`, falls back to the junk value `0` when no such `v` exists, and relies on `DvL` (`gradient`), which returns `0` where `L y` is not differentiable.
   - For general (non-Tonelli) $L$, `velOfMom` can indeed depend on an arbitrary choice (for instance, for the double-well $L(y, v) = (v^2 - 1)^2$ in $n = 1$ at $p = 0$, $D_v L(y, v) = 0$ holds at $v \in \{-1, 0, 1\}$, yielding different values of `hamOfTonelli`: $0$ at $v = \pm 1$ vs $-1$ at $v = 0$) or hit the `0` fallback (for $L \equiv 0$, $p \neq 0$).
   - Under `IsPeriodicTonelli L θ`, **no arbitrary choice and no junk value can occur**: $L \in C^2$ everywhere (no `fderiv` junk), `∃! v, DvL L y v = p` everywhere (so `Classical.choose` is uniquely determined and canonical, unlike proof-dependent parameter choices kept out of `Spec/`), and the `else 0` branch is unreachable.
   - Every theorem and lemma in the repository mentioning `velOfMom` or `hamOfTonelli` (`DvL_velOfMom`, `velOfMom_DvL`, `hamOfTonelli_eq_iSup`, `contDiff_velOfMom`, `hasFDerivAt_hamOfTonelli`, `DvL_hamOfTonelli`, `DxL_hamOfTonelli`, and `minimizer_regularity` in `Challenges/PDEBase/Control/PeriodicActionMinimizers.lean`) assumes `IsPeriodicTonelli L θ`, confirming the note's claim that no theorem uses the non-Tonelli case.

## Source against note

- The note accurately describes both `velOfMom` and `hamOfTonelli`, states their exact formulas, explains their coincidence with the Legendre transform $H(y, p) = \sup_v (p \cdot v - L(y, v))$ and its partial derivatives $D_p H = v$ and $D_x H = -D_x L(\cdot, v)$ under `IsPeriodicTonelli`, and explicitly notes that Lean defines $H$ through inversion of $D_v L$ rather than as a supremum (citing `hamOfTonelli_eq_iSup`).
- Citation note (non-blocking): `## Fidelity` cites `appendix-minimizers.tex`, lines 216–230; lines 231–239 of the same proof sketch also use $H \in C^2(\mathbb{T}^n \times \mathbb{R}^n)$ and energy conservation, and the general supremum definition of the Legendre transform appears in `chapter2-HJ.tex`, lines 488–527.
- Move from `PDEBase.Control.MinimizerRegularity` to `PDEBase.Spec.Control.PeriodicTonelli` is recorded in `docs/SPEC_CHANGES.md` (11 December 2026).

## Note against Lean

- `## Statement` matches `velOfMom` and `hamOfTonelli` in `lean/PDEBase/Spec/Control/PeriodicTonelli.lean` (lines 80–92) exactly: arbitrary $L : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, $y, p \in \mathbb{R}^n$, choice of $v$ with `DvL L y v = p` or `0` otherwise, and `H(y, p) = inner ℝ p v - L y v`.
- `## Behaviour` claims (strong monotonicity and surjectivity of $v \mapsto D_v L(y, v)$, uniqueness and $C^1$ regularity of `velOfMom`, equality with $\sup_v (p \cdot v - L(y, v))$, $D_p H = v$, $D_x H = -D_x L(\cdot, v)$, and non-Tonelli non-uniqueness/junk value being unused by theorems) are all verified against `lean/PDEBase/Control/MinimizerRegularity.lean` and `Challenges/PDEBase/Control/PeriodicActionMinimizers.lean`.
- Both Lean docstrings accurately describe their declarations; `contDiff_velOfMom` referenced in `velOfMom`'s docstring exists as a public theorem in `PDEBase.Control.MinimizerRegularity`.

## Vacuity and junk values

- **Satisfiability / witness:** For any $n \ge 1$ (and trivially $n = 0$), $L(y, v) = \frac{1}{2}\|v\|^2$ satisfies `IsPeriodicTonelli L 1`, with `DvL L y v = v`, `velOfMom L y p = p`, and `hamOfTonelli L y p = \frac{1}{2}\|p\|^2 = \sup_v (p \cdot v - \frac{1}{2}\|v\|^2)`.
- **Junk values:** Both the `else 0` fallback and `Classical.choose` non-uniqueness (and `gradient`'s `0` fallback on non-differentiable functions) are explicitly disclosed in `## Statement`, `## Behaviour`, and `## Fidelity`, and are completely excluded under `IsPeriodicTonelli L θ`, which every theorem using `velOfMom` or `hamOfTonelli` assumes.

## Mechanical warnings

- `python3 tools/mfg.py coherence` reports zero warnings for `Tonelli-Legendre-Hamiltonian` (none of the 9 pre-existing missing-wikilink errors on `docs/tran-ch7-notes` involve this note).
- No zero-argument `Prop`-valued definition appears in the closure.

## Verdict

Verdict: PASS

Both `velOfMom` and `hamOfTonelli` match their note and docstrings, are canonical and representative-independent on the intended domain `IsPeriodicTonelli L θ`, characterize Tran's Legendre Hamiltonian and inverse velocity map exactly there, and transparently disclose their unbundled non-Tonelli fallback behavior, which no theorem invokes.
