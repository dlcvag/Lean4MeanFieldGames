# Fidelity Audit: `Subgradients-Certify-Optima`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Source: I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (1999), Chapter III, Section 4, Proposition III.4.1 (extremality relations, equations (4.19)–(4.21), p. 61; converse direction). (Brezis 2011 treats Fenchel–Rockafellar duality in Section 1.4 without stating this general linear-operator extremality sufficiency explicitly.)

- Setting: real normed (or locally convex) vector spaces $E, F$, continuous linear operator $A : E \to F$ with adjoint $A^* : F^* \to E^*$.
- Functions: $f : E \to (-\infty, +\infty]$ and $g : F \to (-\infty, +\infty]$ proper functions.
- Points: $x \in E$ and $q \in F^*$ satisfying the subgradient (extremality) conditions $-A^* q \in \partial f(x)$ and $q \in \partial g(Ax)$.
- Conclusion: $x$ is a global minimizer of $z \mapsto f(z) + g(Az)$ on $E$, $q$ is a global maximizer of $D(q') = -f^*(-A^* q') - g^*(q')$ on $F^*$, and strong duality holds: $\inf_{z \in E} [f(z) + g(Az)] = \sup_{q' \in F^*} D(q')$. Neither convexity, lower semicontinuity, completeness, nor a constraint qualification is required for this direction.

## Binder and hypothesis table

Declaration audited: `AnalysisBase.Convex.subgradients_certify_optima` (challenge `Challenges.AnalysisBase.Convex.Optimality`, lines 26–36).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E F : Type*}` | typing | Underlying carrier types of the two spaces. |
| `[NormedAddCommGroup E]`, `[NormedSpace ℝ E]` | standing | Real normed vector space $E$ (standing setting of the Convex chapter / Brezis Ch. 1). |
| `[NormedAddCommGroup F]`, `[NormedSpace ℝ F]` | standing | Real normed vector space $F$. |
| `(f : E → EReal)` | source | Extended-real primal function $f : E \to [-\infty, +\infty]$. |
| `(g : F → EReal)` | source | Extended-real primal function $g : F \to [-\infty, +\infty]$. |
| `(hf : IsProper f)` | source | Properness of $f$: `∀ x, f x ≠ ⊥` and `∃ x, f x ≠ ⊤` (functions into $(-\infty, +\infty]$ with nonempty domain in Ekeland–Témam Ch. III §4). |
| `(hg : IsProper g)` | source | Properness of $g$: `∀ y, g y ≠ ⊥` and `∃ y, g y ≠ ⊤`. |
| `(A : E →L[ℝ] F)` | source | Continuous linear operator $A : E \to F$. |
| `(x : E)` | source | Candidate primal minimizer $x \in E$. |
| `(q : StrongDual ℝ F)` | source | Candidate dual maximizer $q \in F^*$. |
| `(hfx : -(q.comp A) ∈ subdifferential f x)` | source | Subgradient condition $-A^* q \in \partial f(x)$ from Ekeland–Témam Proposition III.4.1 (`q.comp A` is $A^* q$). |
| `(hgx : q ∈ subdifferential g (A x))` | source | Subgradient condition $q \in \partial g(Ax)$ from Ekeland–Témam Proposition III.4.1. |

## Theorem audit: constants, witnesses, vacuity, and junk values

- **Constants and witnesses:** None; all variables `x` and `q` are inputs, and the conclusion asserts universal optimality of `x` and `q` and equality of the primal infimum and dual supremum.
- **EReal arithmetic and junk values:** Because `hf : IsProper f` and `hg : IsProper g`, `f z ≠ ⊥` and `g (A z) ≠ ⊥` for all `z`, so `f z + g (A z)` never forms `⊤ + ⊥`. Likewise, properness implies `conjugate f p > ⊥` and `conjugate g q' > ⊥` for all dual functionals, so `-conjugate f (-(q'.comp A)) - conjugate g q'` adds two elements of `[⊥, ⊤)` and never triggers `⊤ + ⊥`. Membership in `subdifferential` requires finiteness at `x` and `A x` (`≠ ⊥` and `≠ ⊤`), preventing vacuous subgradient inequalities.
- **Vacuity:** Trivially satisfiable, e.g. `E = F = ℝ`, `A = id`, `f = g = 0`, `x = 0`, `q = 0`.

## Note vs. Lean comparison

The vault note `vault/AnalysisBase/Convex/Subgradients-Certify-Optima.md` matches the Lean signature in `Challenges/AnalysisBase/Convex/Optimality.lean` in every hypothesis and conclusion, and accurately notes that no qualification condition, convexity, or completeness is needed.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `Subgradients-Certify-Optima`.
