# Effective-Hamiltonian-No-Flat-Part — fidelity comparison (codex)

Source premises reconstructed before opening the note, its Lean, or its challenge:
`literature/books/Tran2021/chapter-periodic.tex:1370-1382` assumes H(y,p)=½|p|²−V(y), continuous periodic V with minimum zero, and existence of a C¹ curve ξ on [0,∞), a sequence t_m tending to +∞, and a nonzero p₀ with ξ(t_m)/t_m → p₀. For every s ≥ 0 the curve has unit speed and lies in {V=0}. The source uses Euclidean lifts of torus paths, not bounded torus coordinates. Its conclusion is that the zero level set has empty interior, using the definition at lines 1238-1242 and minimum-zero lemma at 1207-1233. The proof at 1386-1405 gives positivity for every λ>0 along λp₀, indeed the bound ½λ²|p₀|⁴. Symmetry and convexity are needed to pass from the ray to empty interior. Nothing assumes ξ(0)=0, convergence along every time, or C¹ extension to negative times. Finite initial negative entries of the sequence are immaterial to its limiting property.

Verdict: PASS

The full source conclusion is present as the second conjunct at `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianNoFlatPart.lean:106` and in `Challenges/PDEBase/HamiltonJacobi/EffectiveHamiltonianNoFlatPart.lean`. The note agrees with both. The first conjunct states the ray positivity established in Tran's proof; the second closes the convexity/symmetry argument to empty interior. This does not replace “no flat part” by positivity on just one ray. The book's quantitative lower bound is stronger than the first conjunct, and the note expressly distinguishes that displayed proof estimate from the theorem's qualitative conclusion.

| Binder or hypothesis | Classification |
|---|---|
| `n : ℕ`, Euclidean dimension | standing |
| `V : ℝⁿ → ℝ` | source |
| `hV : Continuous V` | source |
| `hH` for the prescribed mechanical Hamiltonian | standing |
| `hH.continuous`, joint continuity of ½‖p‖²−V(y) | source |
| `hH.periodic`, integer-periodicity of that Hamiltonian | source |
| Integer shift `k` in `hH.periodic` | standing |
| Spatial point `y` in `hH.periodic` | source |
| Momentum `p` in `hH.periodic` | source |
| `hH.coercive`, uniform lower tail bound | standing |
| Universal real level `M` in coercivity | standing |
| Existential radius `R` in coercivity | standing |
| Universal `y` in coercivity | standing |
| Universal `p` in coercivity | standing |
| Tail premise `R ≤ ‖p‖` in coercivity | standing |
| `hVnn : ∀y, 0 ≤ V y` | source |
| Universal `y` in nonnegativity | source |
| `ξ : ℝ → ℝⁿ`, used on the nonnegative half-line | source |
| `ξ' : ℝ → ℝⁿ`, explicit derivative witness | typing |
| `hξ`, existence of the indicated derivative within `[0,∞)` | source |
| Universal `s` in `hξ` | source |
| Membership `s ∈ Ici 0` in `hξ` | source |
| `hξ'_cont : ContinuousOn ξ' (Ici 0)` | source |
| `hξ'_norm`, unit-speed equality | source |
| Universal `s` in `hξ'_norm` | source |
| Membership `s ∈ Ici 0` in the norm condition | source |
| `hξ_zero`, vanishing potential along the curve | source |
| Universal `s` in `hξ_zero` | source |
| Membership `s ∈ Ici 0` in the zero condition | source |
| `τ : ℕ → ℝ` | source |
| `hτ : Tendsto τ atTop atTop` | source |
| `p₀ : ℝⁿ` | source |
| `hp₀ : p₀ ≠ 0` | source |
| `hlim : τ_m⁻¹ ξ(τ_m) → p₀` | source |
| Sequence index `m` in `hlim` | source |
| Universal `lam : ℝ` in the first conclusion | source |
| `0 < lam` in the first conclusion | source |
| Set variable `p` in the zero level set | source |
| `y,p` in the mechanical-Hamiltonian lambda | typing |
| `IsCellConstant`: candidate real constant `c` | source |
| `IsCellConstant`: existential corrector `v` | source |
| Corrector continuity | source |
| Corrector periodicity for every integer shift and every point | standing |
| Corrector `IsCellSolution` | source |
| Static viscosity subsolution conjunct, all points and supergradients | source |
| Static viscosity supersolution conjunct, all points and subgradients | source |

All fields of the only assumption bundle, `IsPeriodicCoerciveHamiltonian`, are listed. In this mechanical case they introduce no extra condition on the book's data: continuity follows from hV; periodicity is equivalent to periodicity of V by evaluating at momentum zero; a continuous periodic V is bounded, so uniform coercivity follows. The source's minimum-zero condition is exactly hVnn plus the zero at ξ(0) already supplied by hξ_zero. There is no hidden assumption that the curve passes through the origin or that the zero set is connected.

Premises and quantifiers: a supplied derivative on `[0,∞)` with continuity is precisely the C¹ condition there; in the interior it is the ordinary derivative, at zero it is the right derivative. It neither assumes nor uses regularity at negative times. Total functions ξ and ξ' can be extended arbitrarily there, and τ is eventually positive. Thus changing negative-time values or finitely many τ entries changes no hypothesis or conclusion. Source existence of ξ,τ,p₀ can equivalently be eliminated by stating the implication for each supplied witness, as Lean does. The result is for every positive λ, not a λ depending on the endpoint or sequence index.

Proof check: set α=λ‖p₀‖²>0 and γ(s)=ξ(αs). Its velocity is α ξ'(αs), continuous and of norm α on finite nonnegative intervals. Its potential is zero. Its reward at momentum λp₀ and time T is
λp₀·(ξ(αT)−ξ(0))/T − α²/2.
At T_m=τ_m/α this tends to αλ‖p₀‖²−α²/2=λ²‖p₀‖⁴/2>0. The endpoint ξ(τ_m) moves and is unbounded in general, which is why the preceding theorem's uniformity in y is essential. The inspected proof uses that uniformity, not pointwise convergence at a fixed endpoint. Each test velocity and its action are genuinely integrable, via the continuous derivative and the exact mechanical Lagrangian ½‖v‖²+V(z). The ξ(0)/T_m term tends to zero; no missing normalization is needed.

For the second conjunct let Z={H̄=0}. The minimum theorem gives H̄≥0 and H̄(0)=0. Convexity makes Z convex and evenness of the mechanical effective Hamiltonian makes Z symmetric. If q is an interior point, a ball around q lies in Z and −q lies in Z. Taking midpoints puts a ball around zero in Z, contradicting positivity at sufficiently small positive λp₀. The proof at `lean/PDEBase/HamiltonJacobi/EffectiveHamiltonianNoFlatPart.lean:276` carries out this argument. Thus the whole of Definition 4.22 is addressed. There is no conclusion that Z is {0}: a lower-dimensional zero set remains allowed.

Witness/constant dependence: no new existential constant occurs in the conclusion. H̄ is determined by V through H; the positive ray is determined by the supplied p₀. The positive lower bound used in the proof depends only on λ and p₀. Thresholds in applying convergence may also depend on H and the sequence, but they are not part of the theorem's stated estimate.

Definition checks:

- Body: PASS. The mechanical formula has the minus sign before V; the cell equation is H(y,p+Dv)=c; empty interior is taken in the full Euclidean momentum space.
- Carrier/type: PASS. The source's torus potential is represented by an integer-periodic Euclidean function, while ξ takes Euclidean values exactly as in the source. All differentiability statements have a finite-dimensional real target.
- Representatives: PASS. Periodicity makes the potential independent of lattice representative; no representative of the torus curve is chosen discontinuously. Any modification of the total curve at negative times is irrelevant. Lifting the entire curve by a lattice vector also preserves its asymptotic direction.
- Characterization: PASS. The cell solution predicates include both Fréchet viscosity inequalities and corrector continuity/periodicity; coercivity yields the Lipschitz corrector required by the book. Minimum zero makes the displayed zero-set condition precisely the negation of having a flat part at the minimum, not a test at an irrelevant level.
- Arbitrary choice/junk: PASS. `effectiveHamiltonian` uses epsilon of `IsCellConstant`; existence/uniqueness and its identification are proved in `lean/PDEBase/HamiltonJacobi/CellProblemExistence.lean:485`, line 493 and line 500, with the specification move logged in `docs/SPEC_CHANGES.md` on 11 December 2026. The chosen corrector need not be unique, but the real constant is. `HasDerivWithinAt` asserts an actual derivative, so no default-zero derivative is used. The inverses τ_m⁻¹ are eventually of positive reals; finitely many zero terms are harmless. No unguarded integral appears in the statement or in its test-curve argument.

Vacuity: in n=1 take V=0, ξ(s)=s, ξ'(s)=1, τ_m=m+1 and p₀=1. Every premise holds, H̄(p)=p²/2, and both conclusions hold. The n=0 case has no nonzero p₀ and no unit-speed curve, as it should; it does not trivialize the admissible positive-dimensional examples. The note also gives a valid nonconstant two-dimensional potential with a straight zero channel. No use is made of L¹ boundedness as weak compactness, a false L∞ duality, or a compact-support convention. The finite-dimensional target supplies all needed integration and differentiation structure. The statement is readable and covers the source theorem, including its nontrivial empty-interior conclusion. Source labels, theorem numbering via `paper_registry/inventory/Tran2021.csv`, and the bibliography entry `bibliography/mfgv10_nn.bib:16365` were checked; no new source misprint was found.

Mechanical check and scope: `mfg.py coherence` was run without `--write`. It exited 1 solely with `docs/ledger.csv is out of date`, and also noted 371 upstream declarations without notes. It printed no statement-specific warning, including no zero-argument Prop warning, for these targets. This is not a claim that the whole-project coherence gate passed. The relevant specification bodies were inspected directly; no hidden fixed proposition was found. No ledger regeneration, build, audit recording, approval, or Git write was performed. This is a source/statement audit, not a fresh kernel replay. The final comparison form was checked with `mfg.py audit-form`.

A whitespace-normalized text comparison of the complete target signatures against their challenges found exact matches for every target of this note (seven target signatures across the five notes). This confirms textual agreement; it is not a new compiled challenge check.
