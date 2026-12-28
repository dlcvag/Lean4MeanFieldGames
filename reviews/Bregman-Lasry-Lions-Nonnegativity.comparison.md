# Fidelity comparison — codex, 2026-11-24

## Source premises reconstructed before opening note body or Lean

The citation keys were read alone to locate the sources. This section was written before inspecting the note body, implementation, or challenge.

Sources: `literature/books/GomesPimentelVoskanyan2016.pdf`, printed p. 13, §1.1.5, Theorem 1.3 and equations (1.23)–(1.24); `literature/papers/FerreiraGomesTada2021/FGT_Jan2020.tex`, Assumptions `Hconv` and `Hmono` (convexity and operator monotonicity, respectively). GPV considers two classical MFG solutions with nonnegative probability densities, common initial density and terminal value, and strictly monotone coupling. Its displayed algebraic identity is for quadratic H(p)=|p|²/2. Pointwise the momentum vectors p₁,p₂ are arbitrary, the masses m₁,m₂ are nonnegative; the derivative difference term is paired with the momentum difference. The general separated Hamiltonian version uses differentiability and convexity of p↦H(x,p), with x a fixed parameter. Convexity says H(q)−H(p)−DₚH(p)·(q−p)≥0 for every p,q. The algebraic identity itself does not need positivity or convexity; those enter the sign conclusion. The source's integrated PDE uniqueness conclusion additionally needs coupling monotonicity, admissibility, traces and integration by parts and must not be confused with this pointwise algebra.

## Source against note; note against Lean

Verdict: PASS — the nonnegative weighted supporting remainders give exactly the stated Hamiltonian sign estimate, including vacuum weights.

GPV (1.24), after negating, gives (m₁+m₂)|p₁−p₂|²/2≥0 for its quadratic Hamiltonian. The note openly replaces the quadratic gradient with a supplied supporting vector field and writes the full supporting inequality. That is an exact standard subgradient condition, not an assumption of the desired two-density conclusion. For differentiable H it follows from convexity; for nondifferentiable H it allows a choice of subgradient at each point. Production line 109 and challenge line 42 in `LasryLionsMonotone.lean` agree exactly with the note. In particular both masses may be zero, and the condition is universal in x,p,q, not merely at the displayed two points.

The ancillary locator “FeGoTa21, Proposition 5.4” does not identify this formula in the local TeX: Section 5 concerns a bilinear form and Lax–Milgram. Assumption `Hconv` is the applicable convexity premise; `Hmono` and Lemma `MORF` discuss operator monotonicity. The verified primary GPV equation and the explicit proof below establish the advertised generalization despite that locator error.

## Binder table

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| `d : ℕ` | standing | Finite real Euclidean dimension, with the harmless d=0 case. |
| `H₀` | ruled | General separated Hamiltonian: plan.md section 14 and the supporting-inequality proof below. |
| `DpH₀` | ruled | Supplied subgradient field, with the nondifferentiable extension disclosed; plan.md section 14 and proof below. |
| `hconv` | ruled | Supporting-plane formulation of convexity, generalized from differentiable/quadratic H; plan.md section 14. |
| `x` inside `hconv` | standing | Universal spatial parameter. |
| `p` inside `hconv` | source | Arbitrary base momentum for its supporting plane. |
| `q` inside `hconv` | source | Arbitrary comparison momentum. |
| `x` in the conclusion | standing | Universal spatial parameter. |
| `p₁` | source | First momentum. |
| `p₂` | source | Second momentum. |
| `m₁` | source | First real density value. |
| `m₂` | source | Second real density value. |
| `hm₁ : 0 ≤ m₁` | source | Nonnegative density, including vacuum. |
| `hm₂ : 0 ≤ m₂` | source | Nonnegative density, including vacuum. |
| `i : Fin d` in sums | typing | Coordinate index. |

There are no project bundles with hidden fields in this signature.

## Independent proof and remaining checks

The identity expands the target into m₁R(p₁,p₂)+m₂R(p₂,p₁), where R(p,q)=H(q)−H(p)−G(p)·(q−p). `hconv` makes both R terms nonnegative, and `hm₁`, `hm₂` make both products nonnegative. This argument proves the stated extension without differentiability and verifies the plan.md section 14 ruling in the concrete setting needed by the project's separated MFG uniqueness arguments. It also covers m₁=m₂=0, equal momenta and d=0. The support inequality characterizes a subgradient selection; it does not falsely assert G is the derivative.

Non-vacuity: H(p)=|p|²/2, G(p)=p has remainder |q−p|²/2. H=0 and G=0 also satisfy all premises. No constants or existential witnesses are produced: the conclusion depends exactly on the universal input fields and density/momentum values. No fderiv, integral, reciprocal, quotient representative or Classical.choose occurs. There is no project definition needing separate definition verdicts. The title is the pointwise sign assertion and does not stand in for a full PDE uniqueness theorem. Finite-dimensional real vector assumptions are explicit; the other listed support/duality/weak-compactness traps do not arise.

## Mechanical warnings and limits of this audit

`python3 tools/mfg.py coherence` was run read-only for this audit batch. It printed no statement-specific warning and no zero-argument `Prop` warning for this declaration. It exited 1 for stale generated book/status editions, with three unrelated GPSM task warnings and a global report of 388 undocumented upstream declarations. This is not a passing whole-project coherence gate. No build, audit-record command, or source edit was performed.
