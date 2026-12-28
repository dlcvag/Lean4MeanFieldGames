# Fidelity comparison: Hamiltons-ODE

Auditor: codex (OpenAI). Date: 2026-11-24.

## Source premises, recorded before opening the note body or Lean

Front matter was consulted to locate the citation; that preliminary output included its summary. The note body and all Lean were still unopened. The reconstruction below was written after reading the source, before opening the note body, implementation, or challenge. No other comparison or audit fixture was read.

Evans, Partial Differential Equations, second edition (2010), §3.3.1(b), Theorem 2, printed pp. 118–119 (PDF pages 134–135), bibliography key evansPartialDifferentialEquations2010. In Euclidean ℝⁿ, let L(v,x) be a smooth autonomous Lagrangian. Assume for every x,p that p=DᵥL(v,x) has a unique solution v=v(p,x), smooth in (p,x). For any C² critical curve x on [0,T], T>0, satisfying d/ds DᵥL(ẋ,x)=DₓL(ẋ,x) on 0<s<T, set p(s)=DᵥL(ẋ(s),x(s)) for 0≤s≤T and H(p,x)=p·v(p,x)−L(v(p,x),x). Then ẋ=DₚH and ṗ=−DₓH on 0≤s≤T, and H(p(s),x(s)) is constant there. The rendered source has ≤ signs in equations (8) and (10); its text extraction drops these bars, so the rendered pages control this reconstruction. Minimization is not assumed at this stage: the preceding paragraph explicitly allows any critical point. The inverse is global; both existence and uniqueness matter. No convexity condition replaces this inverse hypothesis. Energy depends on the chosen trajectory and L; there is no universal energy constant.

## Binder and hypothesis table

| Binder or hypothesis | Classification | Comparison |
|---|---|---|
| `n : ℕ` | ruled | Euclidean dimension from Evans; zero dimension is a harmless extension under plan.md section 14, with the proof sketch below. |
| `L : ℝⁿ × ℝⁿ → ℝ` | source | Autonomous Lagrangian, velocity coordinate first. |
| `H : ℝⁿ × ℝⁿ → ℝ` | source | Hamiltonian, momentum coordinate first, completely constrained by `hH_def`. |
| `v : ℝⁿ × ℝⁿ → ℝⁿ` | source | Global inverse velocity map from equation (9). |
| `hL : ContDiff ℝ 2 L` | ruled | Plan.md section 14, concrete calculus setting; lowering smoothness to C² is disclosed, and the independent chain-rule argument below verifies sufficiency. |
| `hv : ContDiff ℝ 1 v` | ruled | Plan.md section 14; disclosed C¹ generalization of the smooth inverse, proved sufficient below. |
| `p₀` in `h_inv` | source | Every momentum. |
| `q₀` in `h_inv` | source | Every position. |
| `w` in `h_inv` | source | Every candidate velocity. |
| `h_inv : p₀ = DᵥL(w,q₀) ↔ w=v(p₀,q₀)` | source | Existence and uniqueness of the inverse, both directions of source equation (9). |
| `p₀` in `hH_def` | source | Every momentum in the definition of H. |
| `q₀` in `hH_def` | source | Every position in the definition of H. |
| `hH_def` | source | H=p·v−L(v,q), the displayed source definition. |
| `t : ℝ` | source | Final time. |
| `ht : 0 < t` | source | Positive-duration interval from the calculus-of-variations setup. |
| `x : ℝ → ℝⁿ` | source | Critical C² curve, extended outside the source interval for typing. |
| `p : ℝ → ℝⁿ` | source | Generalized momentum curve, locally constrained by `hp_def`. |
| `hx_reg : ContDiffOn ℝ 2 x (Icc 0 t)` | source | Source C² closed-interval trajectory regularity. |
| `s` and membership `s ∈ Ioo 0 t` in `hx_el` | ruled | Owner's restricted-statement decision in plan.md section 7, “Restricted statements and project lemmas”: open-interval scope is explicit in Statement and Fidelity. |
| Euler–Lagrange identity `hx_el` | source | −d/ds(DᵥL(ẋ,x))+DqL(ẋ,x)=0, with the same signs. |
| `s` and membership `s ∈ Ioo 0 t` in `hp_def` | ruled | Owner's restricted-statement decision in plan.md section 7; the note explicitly permits unconstrained endpoint values of p. |
| momentum identity `hp_def` | source | Source equation (8), restricted to the disclosed interval. |
| `s` and membership in the ODE/differentiability conclusion | ruled | Owner's restricted-statement decision in plan.md section 7; endpoints deliberately excluded for the reason in Fidelity. |
| local variables `p'`, `q` in the partial maps of H | typing | The arguments of the displayed momentum and position partial derivatives. |
| local `r` in the energy curve | typing | Variable of the composition r↦H(p(r),x(r)). |
| `s₁` and membership in the energy equality | ruled | Owner's restricted-statement decision in plan.md section 7; all interior times. |
| `s₂` and membership in the energy equality | ruled | Owner's restricted-statement decision in plan.md section 7; all interior times, compared with s₁. |

All project-defined bundle fields are accounted for: there are none. The only structures in the public signature are standard Euclidean and differential-calculus types.

## Source against note; note against Lean

The rendered source includes endpoints in equations (8) and (10). The note accurately records this difference and states its own open-interval scope clearly. Under section 7 this is an admissible restricted statement; it must not count as coverage of the full endpoint theorem. The endpoint omission has an explicit mathematical reason, satisfying the separate endpoint rule: p is not constrained at the endpoints, and the derivatives used in Lean are two-sided. For example, with n=1, t=1, L(v,q)=v²/2, H(p,q)=p²/2, x=0, and p zero on (0,1) but p(0)=1, all Lean premises hold but energy at zero differs from interior energy. The note does not claim this excluded conclusion.

The signatures in `lean/PDEBase/Control/EulerLagrange.lean:601` and `Challenges/PDEBase/Control/EulerLagrange.lean:41` agree. They reproduce every component of the note's Statement: differentiability of p, differentiability of both partial maps of H, the two canonical equations, the certified zero derivative of energy, and its pairwise equality throughout the open interval. No minimization hypothesis is smuggled in; Evans expressly works with critical curves at this point. The iff inverse hypothesis cannot be satisfied merely by an arbitrary right inverse with nonunique fibers.

## Independent proof and definition checks

The inverse identity gives `DᵥL(v(p,q),q)=p`. Differentiating H gives
`DH(p,q)(δp,δq)=v(p,q)·δp−DqL(v(p,q),q)·δq`, because the terms containing Dv cancel. This uses only L∈C² and v∈C¹. On the curve, inverse uniqueness gives ẋ=v(p,x). Since x is locally C² and L is C², the momentum expression is locally C¹; its equality to p on a neighborhood of every interior time certifies p's differentiability. Euler–Lagrange then gives ṗ=DqL(ẋ,x)=−DqH(p,x). The chain rule yields energy derivative `DₚH·ṗ+DqH·ẋ=0`. The mean value theorem on subintervals gives pairwise equality. For n=0 all vectors and derivatives vanish and H is constant by its definition, so the zero-dimensional extension also holds. This proves the concrete generalizations used in the table independently of the Lean proof.

The inverse and Hamiltonian are explicit constrained maps: their defining bodies agree with Evans; their carriers are ordinary Euclidean function spaces; no quotient representatives are used; the iff characterizes the inverse rather than merely asserting a compatible value; and no `Classical.choose` or fallback defines either map. Thus these five definition checks pass for the definitions embedded as premises.

There is no existential constant or unspecified witness. The conserved energy is the value along the given L,H,v,x,p; it may depend on the trajectory, exactly as in the source. Nonvacuity is witnessed by L(v,q)=‖v‖²/2, v(p,q)=p, H(p,q)=‖p‖²/2, and x=p=0 with t=1. C² regularity makes every derivative in `hx_el` genuine at the interior times where it is used. Differentiability conclusions and `HasDerivAt` explicitly protect the Hamiltonian derivatives from totalized zero values. No integrals or divisions occur in the statement. Compact-support, scalar-duality, and L¹-compactness pitfalls are inapplicable. The result retains both canonical dynamics and energy conservation; it is not merely an algebraic compatibility lemma.

The read-only coherence command emitted no warning for this note and no argument-free `Prop` warning. Its stale generated-edition failures are unrelated. No audit record or build was run or changed.

Verdict: PASS

The disclosed interior-time theorem is faithful to its note and challenge, and qualifies under the owner's restricted-statement decision. The reduced regularity and zero-dimensional case are valid by the explicit proof above; endpoint coverage remains outside this result.
