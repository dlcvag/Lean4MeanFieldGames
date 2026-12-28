# Audit comparison: `Hamiltonian-Lagrangian`

Verdict: PASS

## Source reconstruction

From Diogo A. Gomes and Michele Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions* (`gomesTimeDependentFirstOrder2024`, §2.2, pp. 6–7):

For a Hamiltonian $H : \mathbb{R}^d \to \mathbb{R}$ (or $H(x, p)$ with $x$ suppressed), the Fenchel conjugate is
$$
H^*(v) = \sup_{p \in \mathbb{R}^d} \bigl( p \cdot v - H(p) \bigr) \in \mathbb{R} \cup \{+\infty\},
$$
and the paper's Lagrangian is $L(v) = H^*(-v)$, with the perspective action $\Phi(m, w) = m L(w/m) = m H^*(-w/m)$ for $m > 0$.

## Proof sketch (section 14 generalization)

The definition generalizes $\mathbb{R}^d$ to an arbitrary real inner product space $E$ (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]`). Only the real inner product $\langle v, p \rangle$ (via `innerSL ℝ v : StrongDual ℝ E`) is used in $\sup_{p \in E} (\langle v, p \rangle - H(p))$, so the definition is well-formed and identical in any real inner product space, and reduces to $H^*$ on $\mathbb{R}^d$ when $E = \text{EuclideanSpace } \mathbb{R} \text{ (Fin } d\text{)}$.

## Definition verdicts

1. **Body:** PASS. `hamiltonianLagrangian H v` unfolds to `conjugate (fun p : E => (H p : EReal)) (innerSL ℝ v)`, i.e., `⨆ p : E, (⟪v, p⟫_ℝ : EReal) - (H p : EReal)`, which is exactly the positive Fenchel conjugate $H^*(v)$.
2. **Carrier or type:** PASS. `EReal`-valued function on a real inner product space `E`, allowing $+\infty$ without junk values and generalizing $\mathbb{R}^d$ cleanly per `plan.md` section 14.
3. **Representative-independence:** PASS. No quotients or equivalence-class representatives appear.
4. **Characterization vs. consistency:** PASS. Exact definition of $H^*(v)$ from Gomes & Ricciardi §2.2. The note explicitly and accurately states that this is the positive conjugate $H^*$ rather than $v \mapsto H^*(-v)$, and that `Potential-Perspective-Functional` applies the sign `-m⁻¹ • w` to recover $m H^*(-w/m) = m L(w/m)$.
5. **Arbitrary choice / junk values:** PASS. `⨆` is taken in the complete lattice `EReal`, so unbounded-above sets genuinely evaluate to `⊤` ($+\infty$) rather than a junk value; `E` is nonempty (`0 : E`); and every term `(⟪v, p⟫_ℝ : EReal) - (H p : EReal)` is a difference of finite reals, so no `⊤ - ⊤` indeterminacy can occur. No `Classical.choose`, derivative, integral, or division appears.

## Fidelity and sanity checks

- **Note vs. Lean:** The note matches `MFG.Potential.hamiltonianLagrangian` in `MFG.Spec.Potential.Basic` accurately, including the sign-convention clarification added after the 30 November 2026 audit.
- **Mechanical warnings:** None reported for `Hamiltonian-Lagrangian`.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type u_1}` | ruled | Generalization from $\mathbb{R}^d$ to a real inner product space, allowed by `plan.md` section 14 (no geometry beyond the inner product enters). |
| `[NormedAddCommGroup E]` | typing | Typeclass required for `InnerProductSpace ℝ E` and `StrongDual ℝ E`. |
| `[InnerProductSpace ℝ E]` | ruled | Inner product structure generalizing the Euclidean dot product on $\mathbb{R}^d$, allowed by `plan.md` section 14. |
| `(H : E → ℝ)` | source | Real-valued Hamiltonian $H(p)$ in Gomes & Ricciardi §2.2. |
| `(v : E)` | source | Dual / velocity argument $p^*$ (written $v$) at which $H^*$ is evaluated. |
