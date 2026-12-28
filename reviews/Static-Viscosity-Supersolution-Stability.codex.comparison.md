# Fidelity comparison: static viscosity supersolution stability

## Source premises, recorded before opening Lean or the challenge

Source: Tran (2021), author's source in `literature/books/Tran2021/`.
`chapter1-HJ.tex:772–789`, Theorem 1.17, quantifies over sequences of
Hamiltonians H_k on R^n × R^n, initial data u_{0,k} on R^n, and viscosity
solutions u_k on R^n × [0,∞). They converge locally uniformly to H, u_0,
and u, respectively. For every natural k, u_k solves (u_k)_t + H_k(x,Du_k)=0
in positive time and has the prescribed initial data. The conclusion is the
same Cauchy problem for u,H,u_0. Continuity of the Hamiltonians and the
continuous viscosity-solution convention are standing assumptions; Definition
1.5 uses BUC on each time strip, C^1 touching tests at interior points, strict
extrema, and initial inequalities. Its printed Du in the test inequality is
read as the derivative of the test, as the preceding derivation explicitly
states. At a minimum the inequality is ≥ 0. The theorem's proof treats the
subsolution half and says the supersolution half is analogous.

`chapter-periodic.tex:249–323`, Theorem 4.3, instead fixes arbitrary p in R^n,
with continuous H periodic in its spatial variable and coercive in momentum.
For each positive discount λ there is a periodic Lipschitz solution v^λ.
The normalized w^λ = v^λ - v^λ(0) has uniform bounds and a uniform Lipschitz
bound. Along a subsequence λ_j → 0, w^{λ_j} → v uniformly on the torus and
λ_j v^{λ_j}(0) → -c. The equation is
λ_j w^{λ_j} + H(y,p+Dw^{λ_j}) = -λ_j v^{λ_j}(0).
Line 321 invokes stability to conclude H(y,p+Dv)=c. This is an invoked
principle, not a separately printed static supersolution stability theorem.
The existence of the convergent subsequence and c belongs to that application;
stability itself is conditional on convergence, and introduces no new constant.
Periodicity, coercivity, and Lipschitz estimates produce compactness in that
application rather than entering the local touching-test passage to the limit.

The expected local principle is: for any continuous equation operator and
continuous supersolutions converging locally uniformly, with locally uniformly
convergent operators, every lower touching test for the limit satisfies the
limiting nonnegative inequality. It has no boundary or initial-data assertion
when used for a static equation. This is a derived principle, not the literal
statement of Theorem 1.17.

## Comparison and verdict

Verdict: PASS

This passes as the explicitly identified project lemma, not as a transcription
of Theorem 1.17 or as the whole of Theorem 4.3. The note has `sources: []`, marks
itself `project-lemma`, and states the restrictions. Its citations to the two
source passages are accurate. The bibliography key used by the supporting
definition note is present in `bibliography/mfgv10_nn.bib:16365`.

Further source check: `chapter1-HJ.tex:392–399` defines D-minus by the
liminf of the first-order remainder divided by distance, and
`chapter1-HJ.tex:466–484` already considers continuous F(x,r,p) on an open
spatial domain and continuous u, with F(x,u(x),p) ≥ 0 for every lower
subgradient. Thus value dependence is not an invention in the underlying
static definition, although it is absent from Theorem 1.17's operator.

The Lean statement at `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:65`
agrees with the note and the challenge at
`Challenges/PDEBase/HamiltonJacobi/CellProblemExistence.lean:31`, binder for
binder. In particular, operator continuity is only on the open domain times
the full value and momentum spaces, while continuity of every approximant and
locally uniform convergence are on all of R^n. No sign assumption on err is
present or needed. The supersolution inequality uses **plus** err. No
subsolution assertion or initial condition is silently claimed.

The source-local versus globally continuous/convergent distinction is
explicitly disclosed in Fidelity item 3. For this project lemma the global
hypotheses follow the printed whole-space stability framework and its actual
periodic-lift application. They are not being substituted for a claimed
full local theorem. Constant perturbations are a specialization of varying
operators, not an additional structural hypothesis on a general theorem
advertised as proved. The open-domain static formulation is allowed by
`plan.md` section 14's concrete PDE setting and identified-use requirement;
the independent proof below verifies it.

## Binder and hypothesis table

Repeated definition parameters are identified with the theorem parameters;
rows below also expand the quantified contents of the two project predicates.
Neither predicate is a structure with additional fields. The unrelated
coercivity structure in the same specification file is not used by this
statement.

| Binder or hypothesis | Classification | Meaning and justification |
|---|---|---|
| `n : ℕ` | standing | Finite Euclidean spatial dimension; dimension zero is harmless as checked below. |
| `Ω : Set (EuclideanSpace ℝ (Fin n))` | source | Open spatial domain of Tran's static equation and Definition 1.9. |
| `hΩ : IsOpen Ω` | source | Explicit in that static setting; allows interior touching tests. |
| `F : ℝⁿ → ℝ → ℝⁿ → ℝ` | source | Operator of the static equation preceding Definition 1.9; values outside Ω are immaterial. |
| `hF_cont` | source | Joint continuity on Ω × ℝ × ℝⁿ, exactly the static source assumption. |
| `u : ℕ → ℝⁿ → ℝ` | source | Sequence of approximants, with the time variable omitted in this static analogue. |
| `v : ℝⁿ → ℝ` | source | The specified locally uniform limit; not an existentially selected replacement. |
| `err : ℕ → ℝ` | ruled (plan.md, section 14) | Concrete specialization F_k = F + err_k of converging equations, serving the cell-problem application; proved below. |
| `hu_cont : ∀ k, Continuous (u k)` | standing | Continuity required by the viscosity convention, here on the whole-space domain of the approximants; the note explicitly discloses this restriction. |
| `k : ℕ` in `hu_cont` | source | Every approximant, not merely a chosen subsequence. |
| `htend : TendstoLocallyUniformly u v atTop` | source | Locally uniform convergence on the whole spatial space, the static version of the printed convergence assumption. |
| `herr : Tendsto err atTop (nhds 0)` | ruled (plan.md, section 14) | Exactly ensures F_k → F uniformly; no rate or sign imposed. |
| `hsup : ∀ k, IsStaticViscositySupersolution Ω (F + err k) (u k)` | ruled (plan.md, section 14) | Static supersolution half of the stability argument, proved below and needed in the cited application. |
| `k : ℕ` in `hsup` | source | Supersolution condition for every approximant. |
| `x : ℝⁿ` in supersolution hypothesis and conclusion | source | Every tested spatial point. |
| `x ∈ Ω` in that predicate | source | Tests only on the PDE domain. |
| `p : ℝⁿ` in that predicate | source | Every lower subgradient, not one chosen derivative. |
| `p ∈ frechetSubdiffWithin Ω u x` (and the version for v) | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026) | Relative differential; on open Ω equals the source differential. |
| Generic `E : Type*` in `frechetSubdiffWithin` | typing | Instantiated here with ℝⁿ; no abstract-space extension of this theorem. |
| `[NormedAddCommGroup E]` | typing | Canonical Euclidean norm and additive operations. |
| `[InnerProductSpace ℝ E]` | typing | Canonical real Euclidean dot product representing the differential. |
| `Ω`, `u`, `x`, and set element `p` of `frechetSubdiffWithin` | source | The same domain, function, point and candidate subgradient already quantified above. |
| `ε : ℝ` in `frechetSubdiffWithin` | source | Every remainder tolerance, equivalent to the source liminf definition. |
| `0 < ε` | source | Positive tolerances only. |
| `y` eventually in `𝓝[Ω] x` | ruled (pending_decisions.md, R13; docs/SPEC_CHANGES.md, 4 December 2026) | All sufficiently close points in Ω; the neighbourhood can depend on ε, x, u and p. |

## Independent mathematical check and dependency of witnesses

Fix x in Ω and a C^1 test φ touching v from below there. Subtract a small
positive multiple of |y-x|² from φ so that the minimum is strict, without
changing its gradient at x. Choose a closed ball about x contained in Ω.
Continuity and locally uniform convergence imply that minima x_k of
u_k - φ on this ball exist and lie in its interior for large k, and x_k → x.
To see convergence, every closed annulus separated from x has a positive
minimum gap for v - φ; uniform convergence preserves that gap. Moreover
u_k(x_k) → v(x), and Dφ(x_k) → Dφ(x).
The supersolution hypothesis gives
0 ≤ F(x_k,u_k(x_k),Dφ(x_k)) + err_k.
Joint continuity and err_k → 0 give 0 ≤ F(x,v(x),Dφ(x)).
The equivalence of lower touching tests and Fréchet subgradients yields
exactly the conclusion. It follows from the first-order remainder condition
by constructing a C^1 upper bound for its vanishing modulus and subtracting
that bound from the affine tangent; no differentiability of v is assumed.
This proves the allowed static, value-dependent general statement directly,
without coercivity, monotonicity in r, periodicity, or a Lipschitz estimate.

The proof in Lean at lines 78–103 instead reflects u to -u and F to
-F(x,-r,-p). The approximant inequality becomes -F - err ≤ 0, exactly the
subsolution stability theorem's error sign, and reflection back restores
F ≥ 0. This agrees with the direct argument.

There are no constants or witnesses in the conclusion: v and F are the
original universally quantified data. Auxiliary balls, test functions and
minimizers can depend on the chosen contact point and test; they are not
uniform constants promised by the statement. In the application at
`lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:416`,
err_k = λ_k K R_c + |a_k-c| tends to zero and bounds the spatially varying
discount residual. The supersolution use at line 457 establishes F + err_k ≥ 0
from that upper bound. Thus the constant-error restriction really suffices;
it does not falsely equate the residual to a spatial constant.

## Definitions, vacuity, junk values, and readability

For the definitions used here:

- Body: PASS. `IsStaticViscositySupersolution` at
  `lean/PDEBase/Spec/HamiltonJacobi/StaticViscosity.lean:86` is exactly the
  universal nonnegative test over `frechetSubdiffWithin` at line 60. The
  latter is u(x) + p·(y-x) - ε|y-x| ≤ u(y) eventually, with the correct sign.
- Carrier/type: PASS. Real Euclidean functions and Euclidean subgradients
  match Tran; project predicates impose no hidden bundle assumptions.
- Independence of representatives: PASS. There are no quotient representatives.
  Relative neighbourhoods only inspect the restriction of u to Ω.
- Characterization: PASS in this theorem's setting. Openness makes relative
  and ambient differentials equal. Continuity is deliberately external under
  R13; hu_cont supplies it for u_k, and local uniform convergence supplies it
  for v. The source's continuous viscosity notion is therefore recovered.
- Arbitrary choice: PASS. Neither definition uses `Classical.choose` or a
  totalized derivative. Empty subdifferentials simply impose no test at that
  point, as the source explicitly explains after its differential results.

A nonempty satisfiability example is Ω = ℝⁿ, u_k = v = 0, err_k = 0,
F(x,r,p) = r. Every required inequality is 0 ≥ 0. The predicate is not
identically true: for the same zero function and F = -1, p = 0 is a lower
subgradient and the conclusion fails. No junk integrals, division, extrema
operators, or fallback derivatives appear in the statement's definitions.
An empty Ω gives an intentionally vacuous domain assertion. At n = 0 the
space is a singleton and the nonempty-domain assertion reduces to passage to
the limit in 0 ≤ F(0,u_k(0),0)+err_k, so no missing positive-dimension premise
hides a failure.

All hypotheses have standard mathematical meanings. The open Euclidean
setting is readable and serves the documented periodic application. This
is a useful supporting lemma, expressly not the whole cell-existence theorem,
so it does not replace that theorem with a weak target. The listed traps
about compact support, L-infinity duality, vector-valued spaces, and weak
L1 compactness do not occur; this proof uses finite-dimensional local compactness
and scalar continuous functions.

## Mechanical checks and citation detail

`mfg.py coherence` emitted no warning or failure for this statement and no
argument-free Prop warning. It exited 1 for eight other notes missing links
to Smooth-Periodic-Function, and reported 458 upstream declarations without
notes. Those are not hidden hypotheses of this theorem. Inspection of its
definitional closure likewise finds no fixed proposition assumed as data.
No build, fingerprint refresh, audit recording or record mutation was run.

The Lean and challenge docstrings say the stability phrase is at line 312;
it is at line 321, correctly cited in the note. This is a nonsemantic locator
error: line 312 is in the convergent-subsequence display of the same proof.
No new source misprint was found. The earlier test-gradient misprint is
already recorded as row 1 in `paper_registry/misprints/Tran2021.md`; the
static definition used here prints the correct subgradient inequality.
No other auditor's comparison was consulted.

Form validation: `mfg.py audit-form` is run on this comparison before delivery.
