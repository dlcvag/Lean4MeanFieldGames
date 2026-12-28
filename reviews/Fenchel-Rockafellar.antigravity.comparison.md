# Fidelity Audit: `Fenchel-Rockafellar`

Verdict: PASS

## Source premises and quantifiers (reconstructed before reading note and Lean)

Sources:
1. H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations* (2011), `literature/books/foundations/Brezis2011.pdf`, Section 1.4, Theorem 1.12, printed p. 15 (PDF p. 30): for a real normed vector space $E$ (not assumed complete) and convex functions $\phi, \psi : E \to (-\infty, +\infty]$ with $x_0 \in D(\phi) \cap D(\psi)$ at which $\phi$ is continuous, $\inf_{x \in E} \{\phi(x) + \psi(x)\} = \sup_{f \in E^*} \{-\phi^*(-f) - \psi^*(f)\} = \max_{f \in E^*} \{-\phi^*(-f) - \psi^*(f)\}$.
2. I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (1999), Chapter III, Section 4, Theorem III.4.1 and Remark III.4.2: for real topological (in particular normed) vector spaces $V, Y$, a continuous linear operator $\Lambda \in \mathcal{L}(V, Y)$, and proper convex functions $F : V \to (-\infty, +\infty]$, $G : Y \to (-\infty, +\infty]$ (not assumed lower semicontinuous), if $\inf \mathcal{P} = \inf_{u \in V} [F(u) + G(\Lambda u)]$ is finite and there exists $u_0 \in V$ with $F(u_0) < +\infty$, $G(\Lambda u_0) < +\infty$, and $G$ continuous at $\Lambda u_0$, then $\inf \mathcal{P} = \sup \mathcal{P}^* = \sup_{p^* \in Y^*} [-F^*(\Lambda^* p^*) - G^*(-p^*)]$ and the dual problem has at least one solution $p^* \in Y^*$.

## Binder and hypothesis table

Declaration audited: `AnalysisBase.Convex.fenchel_rockafellar` (challenge `Challenges.AnalysisBase.Convex.FenchelRockafellar`, lines 57–75).

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E F : Type*}` | typing | Underlying carrier types of the two normed spaces. |
| `[NormedAddCommGroup E]`, `[NormedSpace ℝ E]` | standing | Real normed vector space $V$ (Ekeland–Témam Ch. III §4 / Brezis Ch. 1). |
| `[CompleteSpace E]` | ruled | Restricted stepping stone (decided 22 November 2026 in `plan.md` section 7, "Restricted statements and project lemmas"): the sources do not require completeness; the Statement names real Banach spaces, is true as written, and the Fidelity section states that this note proves less. |
| `[NormedAddCommGroup F]`, `[NormedSpace ℝ F]` | standing | Real normed vector space $Y$ (Ekeland–Témam Ch. III §4). |
| `[CompleteSpace F]` | ruled | Restricted stepping stone (decided 22 November 2026 in `plan.md` section 7, "Restricted statements and project lemmas"): the sources do not require completeness; the Statement names real Banach spaces, is true as written, and the Fidelity section states that this note proves less. |
| `(f : E → EReal)` | source | Extended-real primal function $f : E \to [-\infty, +\infty]$. |
| `(g : F → EReal)` | source | Extended-real primal function $g : F \to [-\infty, +\infty]$. |
| `(hf : IsProper f)` | source | Properness of $f$: `∀ x, f x ≠ ⊥` and `∃ x, f x ≠ ⊤` (functions into $(-\infty, +\infty]$ with nonempty domain in Ekeland–Témam / Brezis). |
| `(hg : IsProper g)` | source | Properness of $g$: `∀ y, g y ≠ ⊥` and `∃ y, g y ≠ ⊤`. |
| `(hfc : ConvexOn ℝ {x with f x < ⊤} (fun x => (f x).toReal))` | source | Convexity of $f$ on its effective domain (standard encoding in `EReal` since Mathlib lacks `EReal` scalar multiplication). |
| `(hgc : ConvexOn ℝ {y with g y < ⊤} (fun y => (g y).toReal))` | source | Convexity of $g$ on its effective domain. |
| `(hfl : LowerSemicontinuous f)` | ruled | Restricted stepping stone (decided 22 November 2026 in `plan.md` section 7, "Restricted statements and project lemmas"): neither Brezis Theorem 1.12 nor Ekeland–Témam III.4.1 requires lower semicontinuity; the Statement names $f, g \in \Gamma_0$ (lower semicontinuous), is true as written, and the Fidelity section states that this note proves less. |
| `(hgl : LowerSemicontinuous g)` | ruled | Restricted stepping stone (decided 22 November 2026 in `plan.md` section 7, "Restricted statements and project lemmas"): same as `hfl`, explicitly named in Statement and disclosed in Fidelity. |
| `(A : E →L[ℝ] F)` | source | Continuous linear operator $\Lambda : V \to Y$ in Ekeland–Témam Chapter III Section 4. |
| `(hCQ : ∃ x, f x < ⊤ ∧ g (A x) < ⊤ ∧ ContinuousAt g (A x))` | source | Qualification condition of Ekeland–Témam Remark III.4.2 (and Brezis Theorem 1.12 for $A = \mathrm{id}$). |
| `(hP : (⊥ : EReal) < ⨅ x, f x + g (A x))` | source | Lower finiteness $P > -\infty$ (together with `hCQ`, implies $P \in \mathbb{R}$, matching Ekeland–Témam III.4.1). |

## Theorem audit: constants, witnesses, vacuity, and junk values

- **Witness dependence:** The witnesses `r : ℝ` (the common primal/dual value) and `q : StrongDual ℝ F` (a dual maximizer) may depend on `E, F, f, g, A`, matching Ekeland–Témam III.4.1 and Brezis Theorem 1.12.
- **EReal arithmetic and junk values:** Because `hf : IsProper f` and `hg : IsProper g`, `f x ≠ ⊥` and `g (A x) ≠ ⊥` everywhere, so `f x + g (A x)` never forms `⊤ + ⊥`. Likewise, properness implies `conjugate f p > ⊥` and `conjugate g q' > ⊥` for all dual elements `p, q'`, so `-conjugate f (-(q'.comp A)) - conjugate g q'` adds two elements of `[⊥, ⊤)` and never triggers `⊤ + ⊥`. For the dual maximizer `q`, `conjugate f (-(q.comp A)) < ⊤` and `conjugate g q < ⊤` together with properness ensure both conjugates are finite reals. `q.comp A` is literally $A^* q$.
- **Vacuity:** Trivially satisfiable, e.g. `E = F = ℝ`, `A = id`, `f x = (x^2 : EReal)`, `g y = (y^2 : EReal)`, where `r = 0` and `q = 0`.
- **Restricted-statement ruling check (`plan.md` section 7, 22 November 2026):** All three conditions are satisfied: (1) the Statement explicitly states "Let $E$ and $F$ be real Banach spaces, $f, g$ proper, convex on their domains and lower semicontinuous (so $f, g \in \Gamma_0$)"; (2) the Statement is true as written; (3) the Fidelity section states that both books prove the theorem without lower semicontinuity (and without completeness) and that this note proves less.

## Note vs. Lean comparison

The vault note `vault/AnalysisBase/Convex/Fenchel-Rockafellar.md` matches the Lean signature in `Challenges/AnalysisBase/Convex/FenchelRockafellar.lean` in every quantifier and conjunct: finiteness of $P = r$, finiteness of $f^*(-A^* q)$ and $g^*(q)$, attainment $D(q) = r$, universal upper bound $D(q') \le r$, and supremum equality $\sup_{q'} D(q') = r$.

## Mechanical coherence warnings

`python3 tools/mfg.py coherence` reported no warnings for `Fenchel-Rockafellar`.
