# Fidelity comparison — AG-TD2-Weak-Star

## Source premises reconstructed before reading the note or Lean

Source: `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`, authors' version, SHA256 `c493b0e2e0f7fea4b3a20808b763f4057cdd44aeb08636cffef443bddb5fecf2` (verified). Section 2, lines 360–405, fixes a bounded simply connected Lipschitz domain Ω in R², real scalars, Lebesgue measure, Sobolev equivalence classes, and zero scalar trace. A2 (611–620) fixes an integrable signed boundary flux of integral zero and its boundary primitive, with additive constant fixed. A3 (726–740) fixes a W¹,¹ lifting ψ_b with integrable distributional TD² and that trace. TD²ψ = (2ψ_xy, ψ_xx − ψ_yy). Section 5 (1102–1169) defines X_T by finite vector Radon TD², B by ψ ∈ X_T and ψ−ψ_b ∈ W¹,¹₀, and energy |TD²ψ|(Ω)/π. The source's measure weak-* topology is explicitly duality against C₀(Ω;R²), not merely smooth or compactly supported tests.

For every sequence ψ_n and candidate ψ with finite representing TD² measures, weak-* convergence means convergence of pairings for every C₀ vector field (lines 397–404). Each measure is finite individually; a separate uniform bound is not part of this definition. Such a bound follows from weak-* convergence by uniform boundedness. The source does not define weak-* as convergence against C_c alone.

This source reconstruction was written before opening the audited notes, their Lean, or their challenge.

Verdict: PASS

The revised definition characterizes the paper's weak-* convergence on its intended open-domain, Sobolev carrier. The uniform variation bound added on 12 December is essential and is present in both Spec and challenge. The note explicitly explains the equivalence and the totalization outside the meaningful carrier.

## Binder and hypothesis inventory

The definition has only three external arguments, Ω, ψs and ψ. The remaining rows expand its existential witnesses and all the project predicates used in its body. The open-domain convention and the note's explicit intended W¹,¹ domain are semantic scope, not extra Lean binders.

| Binder or hypothesis | Classification |
|---|---|
| `Ω : Set (ℝ × ℝ)`: the source domain; meaningful interpretation on open Ω | standing |
| `ψs : ℕ → ℝ × ℝ → ℝ`: the entire sequence | source |
| `ψ : ℝ × ℝ → ℝ`: candidate limit | source |
| `μs : ℕ → VectorMeasure (ℝ × ℝ) Plane`: existential representing measures | source |
| `μ : VectorMeasure (ℝ × ℝ) Plane`: existential limit measure | source |
| `n : ℕ` in every sequence clause | typing |
| `∀ n, RepresentsTD2 Ω (ψs n) (μs n)` | source |
| `RepresentsTD2 Ω ψ μ` | source |
| `C : ENNReal`: existential uniform total-variation bound, equivalent to a finite real bound | source |
| `C < ⊤`: finiteness required by C₀ weak-* convergence, by uniform boundedness | source |
| `∀ n, (μs n).variation Set.univ ≤ C`: same bound for all n | source |
| `Φ₁ : ℝ × ℝ → ℝ`: universally quantified first test component | source |
| `Φ₂ : ℝ × ℝ → ℝ`: universally quantified second test component | source |
| `Continuous Φ₁` | source |
| `Continuous Φ₂` | source |
| `HasCompactSupport Φ₁` | source |
| `HasCompactSupport Φ₂` | source |
| `tsupport Φ₁ ⊆ Ω` | source |
| `tsupport Φ₂ ⊆ Ω` | source |
| `Tendsto` of each measure pairing along `atTop` to the pairing with μ | source |
| `Plane = EuclideanSpace ℝ (Fin 2)`: finite-dimensional Euclidean value space | standing |
| `Fin 2` coordinate indices 0 and 1 in `measurePairing` | typing |
| `RepresentsTD2.1`: μ has finite total variation on `Set.univ` | source |
| `RepresentsTD2.2.1`: zero variation on Ωᶜ; realizes a measure on Ω by zero extension | typing |
| `RepresentsTD2.2.2`: equality of TD² and measure pairings for every smooth test field | source |
| Inner `Φ₁` binder in `RepresentsTD2` | source |
| Inner `Φ₂` binder in `RepresentsTD2` | source |
| `IsTestFn Ω Φ₁` in that equality | source |
| `IsTestFn Ω Φ₂` in that equality | source |
| `IsTestFn.1`: `ContDiff ℝ ∞` for each scalar test | source |
| `IsTestFn.2.1`: compact support for each scalar test | source |
| `IsTestFn.2.2`: topological support contained in Ω for each scalar test | source |
| Integration variable `p : ℝ × ℝ` and evaluation points in `dx`, `dy`, `TD2Pairing`, `measurePairing` | typing |

## Source against note; note against Lean

Source Section 2 defines convergence against all C₀ vector fields. The note does not confuse this with vague convergence: it includes a single finite bound for every μ_n and explains both directions of equivalence. The Lean body at `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:349` has exactly those existential measures, both representation clauses, `∃ C < ⊤, ∀ n, ... ≤ C`, and all six continuous/support premises before the universal convergence conclusion. It does not merely test smooth fields. There is no subsequence, eventual-only bound, or varying bound indexed by n. The change is logged in `docs/SPEC_CHANGES.md`, entry “12 December 2026: uniform variation bound in TD2WeakStar of AshrafyanGomes2026”.

## Separate definition verdicts

- **Body: PASS.** Compact-test convergence plus uniform variation is equivalent to the source's C₀ convergence by the approximation estimate below and uniform boundedness in the reverse direction.
- **Carrier/type: PASS on the explicitly intended carrier.** Functions on the plane encode representatives on open Ω. The predicate is total on all functions, but the note expressly limits the distributional interpretation to W¹,¹ functions and warns about nonintegrable inputs. There is no claim here that every arbitrary function has a distributional derivative. The three audited theorem uses supply openness and W¹,¹ membership. The definition alone should likewise not be advertised as an intrinsic distributional topology on nonopen sets or nonlocally-integrable inputs.
- **Independence of representatives: PASS.** A.e. equal Sobolev representatives give the same test pairings and hence the same unique representing measure, by smooth-test density on open Ω and zero exterior mass. Altering values outside Ω cannot affect any clause.
- **Characterization: PASS.** Every finite vector Radon measure on Ω extends by zero to a measure of the required type on the plane. Conversely the support and finite-variation conditions give such a measure on Ω. The two scalar continuous tests exhaust C_c vector fields, and their density exhausts C₀. Thus this is equivalence, not merely a necessary property of weak-* convergence.
- **Arbitrary choices and junk: PASS with the stated domain restriction.** The body uses existential measures, not `Classical.choose`; uniqueness makes the witnesses immaterial. Test pairings are genuine integrals for W¹,¹ inputs. Outside the intended locally-integrable carrier, the note explicitly warns that Lean's default integral can make representation hold spuriously; the theorem uses do not enter that case. The finite uniform bound is not an arbitrary normalization: some bound must exist, but its value has no effect on convergence.

Vacuity check: on any open Ω, ψ_n=ψ=0 is witnessed by μ_n=μ=0 and C=0. Nonzero examples are constant sequences of compactly supported smooth functions. To test the repaired clause against escape to the boundary, on (0,1)² take a_n=n+2 and ψ_n=a_n² max(x−1+1/a_n,0). TD²ψ_n=(0,a_n² δ_{1−1/a_n}⊗dy). Its total variation is a_n², so the new predicate rejects convergence to zero, although all fixed compactly supported tests eventually vanish. Pairing with (0,x(1−x)y(1−y)) is (a_n−1)/6, which diverges. This is a check of the fix, not a failure counterexample to the current definition.
## Definitions, junk values, and known traps

The reachable definitions were read in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:101`–183 and 285–357, including their bodies. Twenty-five reachable definitions were compared as text, removing comments and whitespace, against the standalone challenge and agreed. There is no assumed compactness or recovery theorem hidden in a project bundle. In particular `DenseAssumptions`, where used, contains geometry and lifting data, not the desired conclusion. Proof-internal bundles are not statement premises.

`MemW11` requires integrable functions and integrable weak gradients. `MemW110` requires integrable function and derivative candidates and an approximating sequence; passage to the limit in its test identities gives genuine weak derivatives. Thus it really is the Sobolev closure, not an arbitrary derivative chosen to make a norm zero. `TendstoW11` sums the absolute values of the two gradient components. This is equivalent to the Euclidean gradient norm: |v|₂ ≤ |v₁|+|v₂| ≤ √2 |v|₂. The convergence topology and zero-trace closure therefore agree exactly with the source, even though numerical norms differ. The note's Euclidean-norm description of convergence is correct as a topology, not a literal formula for the displayed Lean integral.

For integrable u, the distributional TD² test integrand is integrable because all test derivatives are bounded with compact support. The second derivatives in `TD2Pairing` apply to globally smooth tests, not to a nonsmooth Sobolev u; there is no junk `fderiv u = 0`. The support condition is explicitly `tsupport φ ⊆ Ω`, not compact support relative to restricted volume. The definition has the correct factor 2, order of partials, positive second-derivative sign and difference xx−yy. The supremum defining `TD2Variation` uses Euclidean unit test fields; negating tests shows that `ENNReal.ofReal` does not lose the negative half of the dual norm. Riesz representation on open Ω identifies this supremum with the finite Radon measure norm, not a different seminorm. This bridge is stated and proved in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/RelaxedEnergy.lean:34`.

In `RepresentsTD2`, finiteness is on the whole plane and variation outside Ω is zero. Finite Borel measures on the plane are regular, so no Radon condition is lost. `Plane` has the Euclidean norm, unlike the sup norm of the coordinate product used as the base. Continuous compactly supported fields are bounded and integrable against the finite variation, so vector-integral fallbacks are inactive. For `TD2WeakStar`, let C bound the sequence's total variations and let V be that of the limit. Approximate any F ∈ C₀ uniformly by F_j ∈ C_c. The error in the difference of pairings is at most (C+V)‖F−F_j‖∞; first pass n→∞ and then j→∞. Conversely convergence for all C₀ tests implies uniform boundedness of the representing functionals. The added bound therefore fixes the former vague-convergence weakness, without adding an excessive premise to any theorem.

The Sobolev predicates, TD² representation predicates and energies respect equality almost everywhere on Ω on their stated Sobolev domain. Interior smoothness is separately a condition on the selected recovery representatives. Uniqueness of weak derivatives and of representing measures removes dependence on representatives or existential witnesses. No claim identifies (L∞)* with L¹. The only measure duality is C₀* with finite vector measures, with finite-dimensional Euclidean values. No use is made of the false assertion that a bounded L¹ sequence has a weakly convergent subsequence.
## Mechanical checks and scope of this audit

`mfg.py coherence` was run without `--write`. It printed no argument-free-Prop warning for this statement (or any other statement). Its five failures were stale generated book entries for AG-Relaxed-Closedness, AG-Relaxed-Compactness, AG-Strict-Recovery and AG-TD2-Weak-Star, and an out-of-date `docs/ledger.csv`. It also reported the project-wide backlog of 476 upstream declarations without notes; this is not a new hidden premise of this statement. These are recorded here, not repaired: only the four requested comparison files may change. The reachable source definitions were independently inspected for fixed claims; none was found. This is a fidelity audit of the current text, not a fresh compilation, kernel replay, or certification that generated records are current.

The bibliography key `ashrafyanQuantifyingMinimizingCollision2026` matches the authors and title in the local source. The source hash matches `paper_registry/AshrafyanGomes2026.toml`; no arXiv-version substitution was made. No other system's comparison or seeded fixture was read. The final form was checked with `mfg.py audit-form`.
