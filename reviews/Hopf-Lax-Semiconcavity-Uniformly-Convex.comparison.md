# Comparison: Hopf-Lax-Semiconcavity-Uniformly-Convex

Auditor: codex (OpenAI). Date: 2026-11-24.

Verdict: PASS

The mathematical Statement and actual Lean theorem faithfully express Evans §3.3.3(a), Lemma 4, p.130, including the coefficient `1 / (θ * t)`. The note's obsolete remark about the location and missing note for `hopfLax` needs cleanup, but does not change its mathematical contract.

## Audit order and evidence

This is an independent source-first audit dated 24 November 2026. I read `plan.md` §§7 and 14 and the PDF skill, inventoried local literature including ignored files, then read and visually inspected Evans, *Partial Differential Equations*, second edition, printed pp.120–130 (PDF pp.136–146). Before opening any requested note, including front matter, or its Lean/challenge, I wrote the source premises to the `/private/tmp/hopf-order-*-premises.md` drafts. Only afterwards did I read the notes, actual declarations, specification definitions and relevant proof steps. I did not read any existing comparison, another system's audit, or `tests/fixtures/audit/`. This comparison was completed in a temporary file before replacing the requested report. No audit record, approval, source file, challenge or note was changed; no build was performed by this auditor.

Source: `literature/books/foundations/Evans2010.pdf`, citation `evansPartialDifferentialEquations2010`. Source equations and inequalities were checked against page images, not OCR alone. The incidental bound-variable typo in p.120 (13), whose index is printed `q` while its integrand uses `v`, is read as a supremum over `v`, consistent with p.121. This does not change any theorem audited here; the task expressly permits only comparison files, so this source typo is recorded here with its intended reading and the misprint registry remains unmodified.

## Premises reconstructed before the note

Evans §3.3.2 assumes an autonomous real Hamiltonian on finite-dimensional Euclidean space, convex and superlinear, with its real finite Legendre transform `L = H*`. The initial datum `g` is globally Lipschitz (p.123 (20)). Formula (21) defines `u(x,t)` for every `x` and `t > 0` as the attained minimum of `t L((x-y)/t) + g(y)`. These standing assumptions carry into §3.3.3(a).

At p.130, uniform convexity means `H` is C² and a fixed real `θ > 0` satisfies `D²H(p)[ξ,ξ] ≥ θ |ξ|²` for every `p,ξ`. Lemma 4 asserts, for every `x,z` and every positive `t`,

`u(x+z,t) - 2u(x,t) + u(x-z,t) ≤ |z|² / (θ t)`.

It does not assume that `g` is semiconcave. The constant is independent of `x,z,g` and the choice of minimizer. The preceding Lemma 3, which instead assumes semiconcavity of `g`, is a different theorem. This reconstruction was frozen in `/private/tmp/hopf-order-semi-premises.md` before note inspection.

## Binder and hypothesis inventory

Each repeated occurrence of a binder listed below has the same interpretation. The definition binders are included because the theorem uses them; there are no project-defined structure fields in the closure.

| Binder or hypothesis | Classification |
|---|---|
| `{n : ℕ}`: finite Euclidean dimension, including zero; `plan.md` section 14, “The setting” (explicit Euclidean differential calculus); the zero-dimensional proof is below | ruled |
| `{H : EuclideanSpace ℝ (Fin n) → ℝ}`: autonomous Hamiltonian | source |
| `{L : EuclideanSpace ℝ (Fin n) → ℝ}`: real Legendre transform | standing |
| `{g : EuclideanSpace ℝ (Fin n) → ℝ}`: initial datum from p.123 (20) | standing |
| `{K : NNReal}`: a specified global Lipschitz bound; its value is a real `K ≥ 0`, its only subtype field is that nonnegativity | standing |
| `{θ : ℝ}` | source |
| `hH_smooth : ContDiff ℝ 2 H` | source |
| `hθ : 0 < θ` | source |
| `hH_uconv : ∀ p ξ, θ * ‖ξ‖² ≤ fderiv ℝ (fderiv ℝ H) p ξ ξ` | source |
| Universal `p` and `ξ` inside `hH_uconv` | source |
| `hL : ∀ q, L q = ⨆ p, inner ℝ p q - H p` | standing |
| Universal `q` and supremum index `p` inside `hL` | standing |
| `hg : LipschitzWith K g` | standing |
| `{t : ℝ}` and `ht : 0 < t` | source |
| `(x : EuclideanSpace ℝ (Fin n))` | source |
| `(z : EuclideanSpace ℝ (Fin n))` | source |
| `hopfLax`'s `L,g,x,t`, repeated at `x+z,x,x-z` | source |
| `hopfLaxInf`'s `L,φ,x,τ`, with `φ=g` and `τ=t` here | source |
| Infimum index `y : EuclideanSpace ℝ (Fin n)` in `hopfLaxInf` | source |
| Inner product, Euclidean norm, continuous-linear-map and real arithmetic instances | typing |
| Negative-time branch of `hopfLax`, outside this theorem's positive-time domain; `docs/SPEC_CHANGES.md`, “23 November 2026: definitions stated by 25 contract packets, moved unchanged into Spec/”, HopfLax entry, and `plan.md` section 14, “The setting”; harmless extension verified below | ruled |

## Source against note; note against Lean

The actual declaration is `lean/PDEBase/HamiltonJacobi/HopfLaxSemiconcavity.lean:325`. Its signature matches the displayed note signature. The Hessian inequality is the coordinate-free form of (35), since in an orthonormal Euclidean basis `D²H(p)[ξ,ξ]` is the coordinate quadratic form. Its quantifiers are global and independent; neither `θ` nor `K` depends on `p,ξ,x,z,t`. The formal conclusion contains exactly the three intended values and coefficient, with no hidden absolute value or reverse inequality.

Evans's separate convexity/superlinearity assumptions are consequences here, not missing premises: integrating the Hessian lower bound gives `H(p) ≥ H(0) + DH(0)[p] + θ‖p‖²/2`. Thus `H` is strongly convex and superlinear, the Legendre supremum is finite, and finite convex `H` yields arbitrarily steep linear lower bounds on `L`. No C² assumption on `L` or differentiability/semiconcavity assumption on `g` has been added.

Using an infimum instead of the source's minimum loses nothing in this theorem. The family is nonempty and bounded below; in finite dimension it is also coercive and continuous and hence attained. The proof is allowed to use approximate minimizers instead. Time zero is correctly excluded: arbitrary Lipschitz initial data need not be semiconcave. There is no exponent endpoint omitted. When `n=0`, `x=z=0` and the left side is zero, as is the right side. The negative-time extension is never evaluated here.

The note's Fidelity says the definition still lives outside Spec and has no note, although `lean/PDEBase/Spec/HamiltonJacobi/HopfLax.lean` and `vault/PDEBase/HamiltonJacobi/Hopf-Lax-Function.md` now exist. This is stale descriptive metadata, not a mathematical defect.

## Definition checks (separate judgments)

- **Body — PASS:** `hopfLaxInf` is exactly the infimum of the displayed action and `hopfLax` selects it at positive time. The real supremum in `hL` is the intended Legendre transform under these assumptions.
- **Carrier/type — PASS:** Euclidean space has the Euclidean norm, and the transform and value are finite real numbers under the theorem's bounds. The unrestricted real `iInf`/`iSup` definitions alone would not guarantee this; this judgment is for their use here.
- **Representative independence — PASS:** There is no quotient representative; equal input functions have identical values. Any different extensions to negative time agree on the open positive-time domain used here.
- **Characterization — PASS:** The bounded real supremum characterizes the dual value, and the bounded real infimum characterizes the variational minimum. No arbitrary output merely consistent with a bound is substituted.
- **Choice dependence — PASS:** Supremum and infimum values are unique. A minimizer or approximate minimizer used in the proof does not enter the definition or conclusion.

## Independent proof, dependencies and nonvacuity

Taylor's formula gives Evans (36), the midpoint strong-convexity inequality. For arbitrary `p₁,p₂,v₁,v₂`, rewrite the average pairings using their midpoints and differences. Apply (36), then complete the square in `‖p₁-p₂‖` to bound the remaining term by `‖v₁-v₂‖²/(8θ)`. Taking the two suprema proves (37): the dual midpoint inequality for `L`. All suprema are finite by the displayed quadratic lower bound for `H`.

Choose an `ε/2` approximate minimizer `y` for the value at `(x,t)` and reuse it at `x±z`. The `g(y)` terms cancel. Apply (37) at `v₁=(x+z-y)/t` and `v₂=(x-z-y)/t`, whose difference is `2z/t`. Multiplication by `2t` gives the coefficient `1/(θt)` and an error `ε`; let `ε↓0`. This proof also justifies all harmless presentation generalizations under `plan.md` section 14. It does not postulate a hidden semiconcavity conclusion.

The approximate minimizer may depend on `H,L,g,x,t,ε`, but the conclusion has no witness. A growth-bound constant used internally may depend on `H` and `K`; it disappears from the final estimate. The final coefficient depends only on `θ,t`. For every dimension, `H(p)=‖p‖²/2`, `L(q)=‖q‖²/2`, `θ=1`, `g=0`, `K=0`, `t=1` satisfies the hypotheses. This is a mathematical witness, not a newly compiled Lean example.

## Junk values, readability and strength

C² regularity makes both Fréchet derivatives genuine; positive `θ,t` protect both denominators. `bddAbove_legendre_term` establishes the nonempty real supremum is bounded; `legendre_exists_linear_lower_bound` and Lipschitz `g` bound the Hopf–Lax family below. The real-order fallback values are therefore not used. No integral occurs in this target. All hypotheses have their usual textbook meanings. The conclusion is the full regularizing semiconcavity estimate of Lemma 4, not an auxiliary lemma standing in for it. No mathematical counterexample or failing hypothesis was found.

## Mechanical warnings and scope

The supplied read-only coherence output `/private/tmp/lean4mfg-fidelity-coherence.txt` covers 986 notes. Its two failures concern stale generated book/status editions, its three task warnings concern GPSM notes, and its aggregate notice concerns missing upstream notes. It reports no zero-argument `Prop` warning for this statement. Direct inspection also found no such project predicate in this statement's closure. No corresponding Hopf–Lax challenge is named by the note or present in `Challenges/PDEBase/HamiltonJacobi/`; this comparison audits the actual theorem. This fidelity judgment does not certify a fresh build or challenge check.

The usual compact-support/domain-density, scalar L-infinity duality, unsupported vector-target and L1 weak-compactness traps are not used. The space is explicit finite-dimensional Euclidean space with real scalar output. No theorem conclusion is smuggled in through a project bundle; the relevant project declarations are plain functions/predicates, with no structure fields to hide extra assumptions.
