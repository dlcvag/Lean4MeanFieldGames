# Fidelity comparison for `Control-Hamiltonian`

## Source premises and quantifiers

I read the author's Chapter 2 LaTeX before the note or Lean. Its SHA-256 agrees with the `chapter2-HJ.tex` entry in `paper_registry/inventory/Tran2021-sources.sha256:16`.

Let the state and momentum range over the same Euclidean space $\mathbb R^n$, with Euclidean norms and dot product. Fix a compact metric control space $V$, understood to have at least one element so that constant controls are admissible and the displayed supremum is real. The section gives jointly continuous drift $b\colon\mathbb R^n\times V\to\mathbb R^n$ and cost $f\colon\mathbb R^n\times V\to\mathbb R$. Each has a global bound and a spatial Lipschitz bound uniform over $v$ with positive real constants, which may be enlarged to one common constant. The section also fixes a positive discount and works with measurable control paths for the trajectory and value function. These objects do not enter the pointwise formula. `literature/books/Tran2021/chapter2-HJ.tex:14–24,43–72,108–135`.

For every $(x,p)\in\mathbb R^n\times\mathbb R^n$, the formula labeled `H optimal control` assigns $H(x,p)=\sup_{v\in V}(-b(x,v)\cdot p-f(x,v))$. Here $v$ is a single control value. Joint continuity and compactness give a finite attained supremum. Alternatively the uniform bounds and nonemptiness alone give a nonempty set bounded above for this pointwise operation. The chapter's momentum convexity convention is realized by the formula, as the adjacent theorem explains. `literature/books/Tran2021/chapter2-HJ.tex:144–153,165–181`.

## Binders and hypotheses

There are no explicit hypotheses or project bundle fields in `controlHamiltonian`. The last row records the control value bound by the body. `lean/PDEBase/Spec/Control/ControlHamiltonian.lean:26–33`.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, dimension of the Euclidean state and momentum spaces | source (`chapter2-HJ.tex:16–18,150`) |
| `V : Type*`, control values indexed by a type with no topology required | ruled (section 14 of `plan.md:1024–1039`, justified below) |
| `b : EuclideanSpace ℝ (Fin n) → V → EuclideanSpace ℝ (Fin n)`, drift | source (`chapter2-HJ.tex:54–62`) |
| `f : EuclideanSpace ℝ (Fin n) → V → ℝ`, running cost | source (`chapter2-HJ.tex:114–122`) |
| `x : EuclideanSpace ℝ (Fin n)`, state | source (`chapter2-HJ.tex:150–153`) |
| `p : EuclideanSpace ℝ (Fin n)`, momentum | source (`chapter2-HJ.tex:150–153`) |
| `v : V`, index of the supremum | source (`chapter2-HJ.tex:152`) |

## Source, note and Lean

The note's formula has the source's two minus signs, Euclidean dot product, variable order, control index and real codomain. Curried functions on the Lean side encode the two source product domains. The note explicitly states the larger input domain and the default at inputs where a real least upper bound fails to exist. This is the condition under which the rule on Lean conventions in section 7 permits reading the Statement as written. The compactness, continuity and spatial Lipschitz assumptions in the source's control problem are external to the defining expression. `vault/PDEBase/Control/Control-Hamiltonian.md:12–20,30–35`, `lean/PDEBase/Spec/Control/ControlHamiltonian.lean:26–33`, `plan.md:547–549`.

For the generality under section 14, fix $x,p$ and any nonempty indexing set. The family needs only an upper bound. In particular, if $\|b(x,v)\|\le C_b$ and $|f(x,v)|\le C_f$ uniformly in $v$, Cauchy–Schwarz gives the upper bound $C_b\|p\|+C_f$. Real completeness gives a unique least upper bound. The same operation thus serves the estimates on arbitrary control families in `lean/PDEBase/Control/ControlHamiltonian.lean:102–108,130–139` and the compact metric control problem in `lean/PDEBase/Control/DiscountedViscosity.lean:389–402`. For example, on $V=(0,1)$ with $b=0$ and $f(x,v)=-v$, it returns the genuine supremum $1$ even though the supremum is unattained. `plan.md:1024–1039`, `lean/PDEBase/Control/ControlHamiltonian.lean:37–55`.

The note's Fidelity sentence that theorems using the definition assume globally bounded $b,f$ overstates the hypotheses of the attainment helper. For $V$ a singleton and $b(x,*)=x$, $f(x,*)=x$ on $\mathbb R$, the helper applies at each fixed $x,p$ although both coefficients are globally unbounded. Its compactness and continuity of the fixed-$x$ slices imply the needed pointwise upper bound. The defining equation, the stated guard and the bounded-coefficient targets still agree. `vault/PDEBase/Control/Control-Hamiltonian.md:20,33`, `lean/PDEBase/Control/ControlHamiltonian.lean:58–76`.

## Definition assessments

- **Body — PASS.** Real `inner` is the Euclidean dot product and the indexed conditional supremum has exactly the displayed summand. The component at a single control value uses no trajectory, time integration or discount. `lean/PDEBase/Spec/Control/ControlHamiltonian.lean:29–33`.
- **Carrier — PASS.** State, momentum and drift all use the same Euclidean space with finite index `Fin n`. The $n=0$ case has one spatial point and zero drift, so the formula reduces to $\sup_v(-f(0,v))$. The codomain is $\mathbb R$ with the guarded total operation stated in the note. `vault/PDEBase/Control/Control-Hamiltonian.md:14–20`, `lean/PDEBase/Spec/Control/ControlHamiltonian.lean:29–33`.
- **Representatives — PASS.** The data are pointwise maps on the control type and Euclidean points. There is no almost-everywhere quotient. A bijective reindexing of $V$ preserves the set of summand values and therefore preserves the result.
- **Characterization — PASS.** A nonempty bounded-above family makes the result an upper bound of all summands and at most every other upper bound. For source data, at fixed $x,p$, the continuity of the two coefficient slices, the dot product with fixed $p$ and subtraction make the summand continuous on $V$. Its nonempty compact image in $\mathbb R$ has a greatest element. This recovers and attains the real supremum in the source at every pair. `lean/PDEBase/Control/ControlHamiltonian.lean:58–76`, `.lake/packages/mathlib/Mathlib/Algebra/Order/Archimedean/Real/Basic.lean:114–125`.
- **Arbitrary choices and default — PASS.** The value on the guarded domain is uniquely determined. The upstream construction of the real least upper bound uses classical choice, whose output is forced by uniqueness. Outside that domain the explicit default is $0$. For example, $V=\mathbb N$, $b=0$ and $f(x,v)=-v$ gives an unbounded family and hence a zero default, as does an empty index. Both cases are outside the source's control assumptions. `.lake/packages/mathlib/Mathlib/Algebra/Order/Archimedean/Real/Basic.lean:114–125,167–169`, `vault/PDEBase/Control/Control-Hamiltonian.md:20`.

The guard has nontrivial examples. With one control, $n=1$, $b=1$ and $f=2$, the unique summand is $-p-2$ at every $x$, and its supremum is that value. There are no derivative, integral, division, duality, compact-support or weak compactness conventions in the definition. Its carrier and guard can be stated with basic Euclidean and order terminology. The definition is the full Hamiltonian formula within Theorem 2.3, and has no separate theorem challenge. The viscosity-solution claim is outside the scope of this definition. `literature/books/Tran2021/chapter2-HJ.tex:144–154`, `vault/PDEBase/Control/Control-Hamiltonian.md:1–9,12–24`.

## Checks

`mfg.py coherence` reported no statement warnings for this comparison when run against the current exports. It exited with a stale `docs/ledger.csv` and also noted globally that 436 upstream declarations lack notes. `mfg.py audit-form` accepted this comparison.

Verdict: PASS
