# Fidelity comparison — Hopf-Lax-Function

Auditor: codex. Date: 2026-11-30.

## Source premises (recorded before opening Lean or challenges)

Source: Evans2010.pdf, printed pp. 120–124, section 3.3.2(b), formula (21). Local sources were inspected directly; no other comparison was read.

H:Rⁿ→R is smooth, convex and superlinear; L=H* is its conjugate; g:Rⁿ→R is Lipschitz. For every x∈Rⁿ and t>0, u(x,t)=min over y∈Rⁿ of t L((x−y)/t)+g(y). The preceding variational formula minimizes actions over C¹ curves ending at x. Coercivity and continuity give attainment; the definition has no arbitrary minimizing representative. At initial time the data are g; negative time is not part of the source formula.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| n : ℕ, including n=0; Euclidean extension, plan.md section 14 | ruled |
| L : EuclideanSpace ℝ (Fin n) → ℝ in both definitions | source |
| φ : EuclideanSpace ℝ (Fin n) → ℝ in hopfLaxInf | source |
| g : EuclideanSpace ℝ (Fin n) → ℝ in hopfLax | source |
| x : EuclideanSpace ℝ (Fin n) in both definitions | source |
| τ : ℝ in hopfLaxInf, total parameter with positive-time source meaning | typing |
| t : ℝ in hopfLax, with explicit nonpositive-time branch | typing |
| y : EuclideanSpace ℝ (Fin n), infimum index | source |

## Comparison

Verdict: PASS

Source against note: Evans (21), verified on printed p. 123, is a minimum under the standing smooth-convex-superlinear Hamiltonian and Lipschitz-data assumptions. The note states a totalized infimum definition and explains both why it equals that minimum under the source hypotheses and why arbitrary data need not give a genuine real infimum. It does not state the PDE or variational theorem for arbitrary functions. Its source correspondence is the positive-time coercive regime, while nonpositive-time values are explicitly an extension.

Note against Lean: `PDEBase/Spec/HamiltonJacobi/HopfLax.lean:31,36` uses the real iInf over y of τ L(τ⁻¹ • (x−y))+φ(y), with exactly the source sign, time factor, and displacement. The second definition returns it only for 0<t and returns g(x) otherwise. n is an implicit binder inherited from the local variable declaration. The sibling Superlinear predicate is not in the definition closure and contributes no hidden hypothesis or bundled field.

Definition checks, for both targets:

- Body: PASS. The two branches and infimum objective agree with the Statement.
- Carrier/type: PASS as a deliberately totalized real-valued expression. A genuinely extended-real variational value would be a different object outside the bounded-below regime, and the note says so explicitly.
- Representatives: PASS. Pointwise actual functions, not Lp equivalence classes; changing g on a singleton can change the infimum, as it should for pointwise initial data.
- Characterization: PASS in the source regime. Under convex superlinear L and Lipschitz g, choose K greater than Lip(g). A bound L(q)≥K‖q‖−M yields objective ≥(K−Lip(g))‖y‖−K‖x‖−tM+g(0), which is coercive for t>0. Continuity and finite-dimensional compactness give a minimizer, so real iInf equals Evans's minimum. The implementation's `bddBelow_term` and subsequent lemmas explicitly use such growth bounds.
- Arbitrary choice: PASS with the caveat in the Statement. There is no choice of minimizer in these definitions. An unbounded-below real iInf returns zero, a disclosed arbitrary totalization rather than −∞. At τ=0 in the raw helper, Lean additionally uses 0⁻¹=0: the objective reduces to φ(y). Thus the displayed division is Lean-totalized at zero, not a source zero-time formula. The public hopfLax avoids that evaluation at t=0 by returning g(x).

Independent dimension-zero check (plan.md section 14): the ambient space has one point, so the infimum is the single value t L(0)+g(0) for t>0; for t≤0 the public function is g(0). This is a well-defined Euclidean specialization.

Non-vacuity and adversarial cases: L(q)=‖q‖²/2 and g=0 give minimum zero at y=x, for every t>0. Conversely L=0, g(y)=y in dimension one has infimum −∞, whereas real iInf returns zero. The Statement now includes this exact distinction, so it does not falsely assert zero is a lower bound. Time positivity prevents division-by-zero in the source regime; no integrals or derivatives are in the definition. There is no false weak L¹ compactness, L∞ representation, or compact-support inference. No output witnesses/constants exist; the minimizer and PDE theorems are separately named rather than replaced by this definition.

## Mechanical checks and scope

`python3 tools/mfg.py coherence` completed with exit 1 because the built book and status editions are stale. Five warnings concern unrelated task statuses, and an aggregate notice reports 392 upstream declarations without notes. No warning for this note or its target closure, including a zero-argument Prop warning, was printed. No generated file was rewritten. This was a source/signature/body audit, without a new Lean build. No other comparison or seeded-test fixture was read.
