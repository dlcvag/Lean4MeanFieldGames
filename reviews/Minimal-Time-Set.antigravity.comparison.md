# Fidelity audit: `Minimal-Time-Set`

- **Note:** `vault/PDEBase/HamiltonJacobi/Minimal-Time-Set.md`
- **Declaration:** `PDEBase.HamiltonJacobi.minimalTimeSet` (`lean/PDEBase/Spec/HamiltonJacobi/MaximalSubsolutionFormulas.lean:56–60`)
- **Challenge:** none (library specification definition in `Spec/`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter2-HJ.tex`, the admissible-time sets in Theorem 2.49 (lines 1888–1895, with $K = \{0\}$) and Theorem 2.54 (lines 1974–1982)
- **Misprints checked:** `paper_registry/misprints/Tran2021.md` (no misprint concerns these sets)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `cf5688e17532a8eb1d25fe565cd07b6f30bd19685b76accb6ba93a6242b9e8bf`
- **Date:** 2026-12-13

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In `literature/books/Tran2021/chapter2-HJ.tex`, Section 2.7 (lines 1888–1895 and 1974–1982):
- Given ambient Euclidean space $\mathbb{R}^n$, a speed function $a : \mathbb{R}^n \to \mathbb{R}$, a starting set $K \subset \mathbb{R}^n$ ($K = \{0\}$ in Theorem 2.49, general closed $K$ in Theorem 2.54), and a point $x \in \mathbb{R}^n$, the set whose infimum gives the minimal time is
  $$\bigl\{ t > 0 : \exists\, \gamma \in \mathrm{AC}([0, t], \mathbb{R}^n),\ \gamma(0) \in K,\ \gamma(t) = x,\ \lvert \gamma'(s) \rvert \le a(\gamma(s)) \text{ a.e.} \bigr\}.$$

## Binder and hypothesis table

Every binder of `PDEBase.HamiltonJacobi.minimalTimeSet` (`lean/PDEBase/Spec/HamiltonJacobi/MaximalSubsolutionFormulas.lean:56–60`; no project-defined structures appear in the binders):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). |
| `a` | `(a : EuclideanSpace ℝ (Fin n) → ℝ)` | source | Front speed function $a : \mathbb{R}^n \to \mathbb{R}$ (lines 1893, 1979). |
| `K` | `(K : Set (EuclideanSpace ℝ (Fin n)))` | source | Starting set $K \subseteq \mathbb{R}^n$ ($\{0\}$ in Theorem 2.49, general closed $K$ in Theorem 2.54). |
| `x` | `(x : EuclideanSpace ℝ (Fin n))` | source | Target point $x \in \mathbb{R}^n$ (lines 1893, 1979). |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `{t | 0 < t ∧ ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), AbsolutelyContinuousOnInterval γ 0 t ∧ γ 0 ∈ K ∧ γ t = x ∧ ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) t)), ‖deriv γ s‖ ≤ a (γ s)}`.
   - Matches Tran Theorems 2.49 and 2.54 verbatim. Representing curves on $[0, t]$ as total functions $\gamma : \mathbb{R} \to \mathbb{R}^n$ satisfying `AbsolutelyContinuousOnInterval γ 0 t` is equivalent because every AC curve on $[0, t]$ extends continuously by constants outside $[0, t]$ without changing its derivative on $(0, t)$.
2. **Carrier / type — PASS:**
   - Returns `Set ℝ`, matching the set of positive real times $t > 0$ whose greatest lower bound is taken in Theorems 2.49 and 2.54.
3. **Well-defined independently of representatives — PASS:**
   - Direct set comprehension on `a`, `K`, `x`; no quotient representatives are used.
4. **Characterizes what the source means — PASS:**
   - Exact characterization of the admissible-time set in Theorems 2.49 and 2.54.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - Uses no `Classical.choose`, no `sInf`, no division, and no Bochner integral.
   - Because `γ` is absolutely continuous on `[0, t]` into finite-dimensional `EuclideanSpace ℝ (Fin n)`, each coordinate is AC on `[0, t]` and therefore differentiable at a.e. `s ∈ (0, t)` by Lebesgue's theorem; thus `deriv γ s` equals the genuine derivative a.e. on `(0, t)` with no junk-value distortion.

## Vault note and mechanical `mfg.py coherence` check

- `vault/PDEBase/HamiltonJacobi/Minimal-Time-Set.md` matches the Lean definition and Tran's source accurately.
- `python3 tools/mfg.py coherence` reports `coherence: 1400 notes, 0 problems` with zero mechanical warnings on `Minimal-Time-Set`.
