# Comparison: Hopf-Lax-Solves-Hamilton-Jacobi

Auditor: codex (OpenAI). Date: 2026-11-24.

Verdict: PASS

The note and actual theorem express Evans's pointwise differentiability theorem, §3.3.2 Theorem 5, with a valid, disclosed omission of unnecessary smoothness of `H`. They do not purport to be the distinct almost-everywhere theorem without its additional regularity argument.

## Audit order and evidence

This is an independent source-first audit dated 24 November 2026. I read `plan.md` §§7 and 14 and the PDF skill, inventoried local literature including ignored files, then read and visually inspected Evans, *Partial Differential Equations*, second edition, printed pp.120–130 (PDF pp.136–146). Before opening any requested note, including front matter, or its Lean/challenge, I wrote the source premises to the `/private/tmp/hopf-order-*-premises.md` drafts. Only afterwards did I read the notes, actual declarations, specification definitions and relevant proof steps. I did not read any existing comparison, another system's audit, or `tests/fixtures/audit/`. This comparison was completed in a temporary file before replacing the requested report. No audit record, approval, source file, challenge or note was changed; no build was performed by this auditor.

Source: `literature/books/foundations/Evans2010.pdf`, citation `evansPartialDifferentialEquations2010`. Source equations and inequalities were checked against page images, not OCR alone. The incidental bound-variable typo in p.120 (13), whose index is printed `q` while its integrand uses `v`, is read as a supremum over `v`, consistent with p.121. This does not change any theorem audited here; the task expressly permits only comparison files, so this source typo is recorded here with its intended reading and the misprint registry remains unmodified.

## Premises reconstructed before the note

Evans pp.120–123 assumes real finite convex superlinear dual functions `L,H` on Euclidean space, with `H=L*`, `L=H*`. Section 3.3.2(b), p.123, carries a smoothness assumption on `H` and imposes global Lipschitz continuity of `g`. Formula (21) defines `u` by an attained minimum for each positive time. At pp.127–128, Theorem 5 states that whenever `u` is differentiable at any point `(x,t)` with `t>0`, its derivatives satisfy `u_t+H(D_xu)=0`. Differentiability of `u` is a pointwise hypothesis, not a conclusion assumed everywhere. Theorem 6, separately, obtains Lipschitz regularity, differentiability a.e., the PDE a.e. and the initial value. The source-first record is `/private/tmp/hopf-order-solves-premises.md`.

## Binder and hypothesis inventory

There are no project-defined structures/bundles in this statement. The project definitions `Superlinear`, `conjugate`, `hopfLax` and `hopfLaxInf` are expanded below; none has an extra field.

| Binder or hypothesis | Classification |
|---|---|
| `{n : ℕ}`, including zero; `plan.md` section 14, “The setting” (explicit Euclidean differential calculus), with zero-dimensional proof below | ruled |
| `{H : EuclideanSpace ℝ (Fin n) → ℝ}` | source |
| `{g : EuclideanSpace ℝ (Fin n) → ℝ}` | standing |
| `{K : NNReal}`: explicit nonnegative Lipschitz constant; fields are a real value and its nonnegativity proof | standing |
| `hH : ConvexOn ℝ Set.univ H` | source |
| `hs : Superlinear H` | source |
| `hg : LipschitzWith K g` | standing |
| `{x : EuclideanSpace ℝ (Fin n)}` | source |
| `{p : EuclideanSpace ℝ (Fin n)}`: specified spatial derivative | source |
| `{t : ℝ}` | source |
| `{ut : ℝ}`: specified time derivative | source |
| `ht : 0 < t` | source |
| `hdiff : HasFDerivAt u ((innerSL ℝ p).coprod (ut • ContinuousLinearMap.id ℝ ℝ)) (x,t)` | source |
| Pair binder `z : EuclideanSpace ℝ (Fin n) × ℝ` in `hdiff` | typing |
| Dual evaluation `q` in `L(q)`, and supremum variable `w` in `H*(q)` | standing |
| `conjugate`'s generic carrier `E`, `NormedAddCommGroup E`, `NormedSpace ℝ E`, instantiated by the same Euclidean space here | typing |
| `conjugate`'s function argument `f`, instantiated by the EReal coercion of `H`, and its continuous-dual argument, instantiated by `innerSL ℝ q` | standing |
| `conjugate`'s supremum index `x` (called `w` in the theorem's expansion) | standing |
| `Superlinear`'s function argument and growth variable `q`; here that function is `H` | source |
| `hopfLax`'s `L,g,x,t` and `hopfLaxInf`'s corresponding `L,φ,x,τ` | source |
| Infimum index `y` in `hopfLaxInf` | source |
| Euclidean, real, norm, inner-product and continuous-linear-map instances, and coercions into EReal | typing |
| Negative-time extension by `g`; `docs/SPEC_CHANGES.md`, “23 November 2026: definitions stated by 25 contract packets, moved unchanged into Spec/”, HopfLax entry; `plan.md` section 14, “The setting”; locality proof below | ruled |

The omitted smoothness assumption is a relaxation, not an unlisted restricting binder. Its justification is `plan.md` section 14, “The setting” and “Porting” (weakest hypotheses within the chosen readable setting), with the independent proof below. It serves the stated Hamilton–Jacobi use while preserving concrete Euclidean calculus.

## Source against note; note against Lean

`lean/PDEBase/HamiltonJacobi/HopfLaxSolution.lean:406` agrees with the note's generated signature. `HasFDerivAt` asserts an actual derivative, not an equality involving a fallback `fderiv`. Applied to `(v,τ)`, the displayed continuous linear map is exactly `⟨p,v⟩+ut τ`. All `x,p,t,ut` are universally quantified under this assertion. The theorem contains no assumed PDE, minimizer existence, biconjugacy or smoothness of the value function beyond pointwise differentiability.

The note explicitly discloses the source's standing smoothness and its omission. Finite real convex functions on all of Euclidean space are continuous. Superlinearity makes the dual finite, and convex duality then recovers `H=L*`; no differentiability of `H` is needed. The change from minimum to infimum is harmless because the family is continuous, coercive and attained. At a positive time a neighborhood remains in the positive half-space, so the negative-time extension cannot affect the derivative.

The Statement is the full Theorem 5, not the a.e. conclusion of Theorem 6. Its title is qualified by the precise Statement and summary, and the note explicitly identifies the a.e. result as a separate consequence. Time zero is correctly excluded. If `n=0`, the space is a singleton: `L(0)=-H(0)` and `u(0,t)=g(0)-tH(0)` for `t>0`. The only spatial derivative is zero and `ut=-H(0)`, so the conclusion remains substantive despite the growth filter being bottom.

## Definition checks (separate judgments)

- **Body — PASS:** `Superlinear H` is the limit of `H(q)/‖q‖` along `comap norm atTop`; `conjugate f ℓ` is `sup_x (ℓ(x)-f(x))`; `hopfLaxInf` and the positive branch of `hopfLax` are the source formula.
- **Carrier/type — PASS:** The conjugate is initially EReal, then converted with `.toReal`. Superlinearity and convexity make it finite everywhere, and the resulting real Hopf–Lax infimum is finite. `EuclideanSpace ℝ (Fin n)` supplies precisely the intended inner product and norm.
- **Representative independence — PASS:** These are pointwise functions, not choices of quotient representatives. The Euclidean vector and continuous dual representations agree under `innerSL`; time extensions agree locally at every audited point.
- **Characterization — PASS:** For these hypotheses the extended supremum equals the finite attained real dual maximum, and the real infimum equals its attained minimum. The growth predicate is equivalent to the standard eventual-growth condition; its explicitly disclosed singleton case causes no false PDE claim.
- **Choice dependence — PASS:** Both values are uniquely specified by order; the proof's maximizing/minimizing points do not occur in the statement. No arbitrary chosen derivative is allowed: the asserted derivative is unique.

## Independent proof and witness dependencies

This proves the disclosed nonsmooth-H generalization under `plan.md` section 14. Finite convex `H` is continuous. For a fixed dual vector `q`, superlinearity makes `H(w)-⟨q,w⟩` coercive, so its minimum exists and `L(q)` is finite. Taking suprema preserves convexity. Testing the conjugate against vectors of fixed arbitrarily large radius shows `L` superlinear; the compact-sphere bound on `H` supplies the additive constant. A supporting affine plane to the finite convex function `H` gives `L*=H` without differentiating `H`.

For fixed arbitrary `v` and `h>0`, the dynamic-programming identity gives `u(x+hv,t+h)-u(x,t) ≤ hL(v)`. Differentiate using `hdiff` to obtain `ut+⟨p,v⟩≤L(v)` for every `v`; taking the conjugate gives `ut+H(p)≤0`. An attained minimizer `y` at `(x,t)` supplies `q=(x-y)/t`. At `(x-hq,t-h)`, using the same competitor and `0<h<t` gives `u(x-hq,t-h)-u(x,t)≤-hL(q)`. Its derivative yields `ut+⟨p,q⟩≥L(q)`, hence `ut+H(p)≥0` by the dual inequality. These inequalities prove equality and use no smoothness of `H`.

The minimizer depends on `H,g,x,t` and is not uniform or uniquely claimed. The arbitrary velocity in the first inequality is universally quantified before taking its supremum. Dual attainment may depend on `H,q`. No auxiliary witness or constant occurs in the conclusion. A nonvacuous example in every dimension is `H(p)=‖p‖²/2`, `g=0`, `u=0`, derivative `p=0,ut=0` at every positive time. This witness was reasoned mathematically, not newly compiled.

## Junk values, readability and strength

`exists_conjugate_maximizer` and `conjugate_coe_toReal_of_superlinear` establish that `.toReal` never sees infinity. `hopfLaxInf_attained` supplies a genuine nonempty bounded-below minimum. `t>0` protects inversion, and the norm quotient in superlinearity is evaluated eventually away from zero whenever the growth filter is nontrivial. The bottom filter at dimension zero was handled explicitly above. `HasFDerivAt` excludes derivative-zero fallback. No Bochner integral appears. There is no overstrong regularity assumption or weakened PDE in the target. The hypotheses read as standard Euclidean convex analysis. No mathematical counterexample or failing hypothesis was found.

## Mechanical warnings and scope

The supplied read-only coherence output `/private/tmp/lean4mfg-fidelity-coherence.txt` covers 986 notes. Its two failures concern stale generated book/status editions, its three task warnings concern GPSM notes, and its aggregate notice concerns missing upstream notes. It reports no zero-argument `Prop` warning for this statement. Direct inspection also found no such project predicate in this statement's closure. No corresponding Hopf–Lax challenge is named by the note or present in `Challenges/PDEBase/HamiltonJacobi/`; this comparison audits the actual theorem. This fidelity judgment does not certify a fresh build or challenge check.

The usual compact-support/domain-density, scalar L-infinity duality, unsupported vector-target and L1 weak-compactness traps are not used. The space is explicit finite-dimensional Euclidean space with real scalar output. No theorem conclusion is smuggled in through a project bundle; the relevant project declarations are plain functions/predicates, with no structure fields to hide extra assumptions.
