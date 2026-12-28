# Fidelity comparison for Hopf–Lax with the quadratic Hamiltonian

## Source reconstruction before the note and Lean

Tran’s Chapter 2, subsection “The Hopf–Lax formula,” assumes a real-valued Hamiltonian on Euclidean space, independent of the position, convex in momentum and superlinear in the Euclidean norm. The Lagrangian is its Legendre transform. For given real-valued bounded uniformly continuous initial data $u_0$ and the viscosity solution $u$ of $u_t+H(Du)=0$ with trace $u(\cdot,0)=u_0$, the theorem says that for every $x\in\mathbb R^n$ and every $t>0$, $u(x,t)$ is the infimum of $tL((x-y)/t)+u_0(y)$ over all $y\in\mathbb R^n$, and some such $y$ attains it. The source’s Chapter 2 standing convexity assumption is repeated in this subsection. The source imposes the BUC convention of boundedness and uniform continuity on $u_0$. [Chapter 2, lines 14–18 and 859–894](../literature/books/Tran2021/chapter2-HJ.tex) [Appendix, line 169](../literature/books/Tran2021/appendix-HJ-notions.tex)

In the first example after the theorem the fixed Hamiltonian is $H(p)=\lVert p\rVert^2/2$, with $L(v)=\lVert v\rVert^2/2$. The same hypotheses on the initial data and solution apply. The full-space cost reduces to $\lVert x-y\rVert^2/(2t)+u_0(y)$. For each $x,t,u_0$ the example asserts the existence of a minimizing point. The preceding proof identifies attainment as a separate consequence of continuity, boundedness and superlinearity. The division only appears at positive times. At $t=0$ the source separately prescribes the initial trace. [Chapter 2, lines 901–945](../literature/books/Tran2021/chapter2-HJ.tex)

## Source, note and Lean

The note's Statement specifies the Hopf–Lax function as the object under study, with the quadratic Hamiltonian fixed, and its Fidelity section identifies the source's solution representation and explicitly limits its own claim to the formula and attainment. It excludes the second item of Example 2.27, the separate formal Burgers computation. These limits fit the restricted-statement ruling in [plan.md, section 7](../plan.md). The targets establish the first item's algebraic specialization and its actual minimum, both printed in the example. The equality with the infimum follows from the least-element result. The printed identity for the viscosity solution still requires its identification with the envelope for BUC data. The linked Lipschitz result does not supply that identification at the source's regularity and direction. [Quadratic note, lines 13–35](../vault/PDEBase/HamiltonJacobi/Hopf-Lax-Quadratic-Hamiltonian.md) [Viscosity solution note, lines 35–42](../vault/PDEBase/HamiltonJacobi/Hopf-Lax-Viscosity-Solution.md) [Chapter 2, lines 880–894 and 939–970](../literature/books/Tran2021/chapter2-HJ.tex)

Both Lean targets quantify over each dimension, datum, point and positive time as in the note. `Bornology.IsBounded (Set.range u₀)` is ordinary two-sided boundedness on $\mathbb R$. `Set.range` and `iInf` use the same full Euclidean domain and the same additive cost with denominator $2t$. `IsLeast` includes membership in that range, so it implies an attaining point. The point may depend on $n,u_0,x,t$. The least value is uniquely determined. At dimension zero the space is a singleton and the formula yields the sole datum value. The quotient only occurs for $t>0$. The linked definition supplies the separate trace $u(x,0)=u_0(x)$. Both challenge signatures match the library signatures and the configuration names both targets. [Library, lines 109–164](../lean/PDEBase/HamiltonJacobi/HopfLaxEnvelope.lean) [Challenge, lines 31–48](../Challenges/PDEBase/HamiltonJacobi/HopfLaxEnvelope.lean) [Challenge configuration](../Challenges/PDEBase/HamiltonJacobi/HopfLaxEnvelope.json) [Hopf–Lax specification, lines 30–37](../lean/PDEBase/Spec/HamiltonJacobi/HopfLax.lean)

## Binders and hypotheses

The table covers both target signatures and their unfolded expressions. The targets take no project-defined structure or bundle. The two clauses of `IsLeast` are listed to make the witness and its scope explicit.

| Binder or hypothesis | Classification |
|---|---|
| `{n : ℕ}`, with `EuclideanSpace ℝ (Fin n)` carrying Euclidean geometry | standing (the book's Euclidean dimension; the zero-dimensional case follows by taking the singleton) |
| `{u₀ : EuclideanSpace ℝ (Fin n) → ℝ}` | source |
| `hu₀_bdd`, bounded range of `u₀` | source (the bounded part of BUC, line 888) |
| `hu₀_cont`, continuity of `u₀` | ruled (plan.md section 14, weaker regularity for the attainable envelope; proof below) |
| `x : EuclideanSpace ℝ (Fin n)` | source |
| `{t : ℝ}` | source |
| `ht : 0 < t` | source |
| `y : EuclideanSpace ℝ (Fin n)` in the range and the indexed infimum | source |
| Membership clause of `IsLeast`, expressed by some minimizing `y` in Euclidean space | source |
| Lower-bound clause of `IsLeast`, quantified over all candidate values from Euclidean space | source |
| Ignored spatial argument in `fun _ p => …`, instantiated to `0` in `lagrangianOfHamiltonian` | typing (the source's Hamiltonian is autonomous, so any position gives the same result) |
| Momentum `p` in the fixed Hamiltonian and the conjugate supremum | source |
| Velocity `v` of the Legendre transform, evaluated at `t⁻¹ • (x - y)` in the envelope | source |

For fixed $x,t$, the cost is continuous and bounded below by $m+\lVert x-y\rVert^2/(2t)$, where $m$ is a lower bound of $u_0$. Its sublevel at the value obtained from $y=x$ is nonempty, closed and bounded, hence compact. Minimizing on this sublevel minimizes over the entire space. This proves the extension of the formula and attainment under section 14 in the same geometric setting, where the formula applies to bounded continuous data independently of solution theory. For example, $\sin(y^2)$ on $\mathbb R$ is bounded and continuous but fails uniform continuity at the pairs $\sqrt{2\pi k+\pi/2}$ and $\sqrt{2\pi k+3\pi/2}$. [Plan, section 14](../plan.md)

## Definitions, vacuity and coherence

- **Legendre transform.** The body is the extended-real supremum of the dual pairing minus the Hamiltonian, followed by `toReal`. On the quadratic input this supremum is finite and attained at $p=v$, since $p\cdot v-\lVert p\rVert^2/2=\lVert v\rVert^2/2-\lVert p-v\rVert^2/2$. The real carrier therefore represents the source value exactly. The spatial coordinate is ignored by this Hamiltonian, and the Riesz pairing is the Euclidean inner product. The inputs are pointwise maps and vectors, with no choice of representative or maximizer affecting the value. [Specification, lines 30–34](../lean/PDEBase/Spec/HamiltonJacobi/LagrangianOfHamiltonian.lean) [Conjugate body, lines 34–37](../lean/AnalysisBase/Spec/Convex/Basic.lean) [Tran's Definition 2.13, lines 488–493](../literature/books/Tran2021/chapter2-HJ.tex)
- **Hopf–Lax function.** The body selects the real indexed infimum at positive times. Its index space is nonempty and the family has the finite lower bound established above, so the conditionally complete real order gives the ordinary infimum. This value is a uniquely specified order extremum of pointwise data. The proof of attainment is additional and the definition does not select an optimizer. Positive time prevents the inverse and the quotient from taking a division-by-zero value. The expression consists of pointwise arithmetic and order operations. [Specification, lines 30–37](../lean/PDEBase/Spec/HamiltonJacobi/HopfLax.lean) [Definition note, lines 14–23](../vault/PDEBase/HamiltonJacobi/Hopf-Lax-Function.md)
- **Vacuity and readability.** Take $n=1$, $u_0\equiv1$, $x=0$ and $t=1$. The least value is $1$, attained at $y=0$. Every premise is ordinary Euclidean analysis and the positive-time hypothesis has an immediate role in the formula.
- **Mechanical check.** `mfg.py coherence` reported `1129 notes, 0 problems` with no fixed-`Prop` warnings. The signatures and specification bodies were checked as source text.

Verdict: PASS
