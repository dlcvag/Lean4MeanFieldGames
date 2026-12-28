# Fidelity comparison (codex)

## Source premises and quantifiers

Source checked directly in `literature/books/Tran2021/` (the shared literature copy), with bibliography key `tranHamiltonJacobiEquationsTheory2021`. This reconstruction precedes reading the Lean and challenge.

`chapter2-HJ.tex:1463–1469,1910–1956`: the ambient space is R^n; H is bounded and uniformly continuous on each bounded momentum strip, convex in momentum at every x, and uniformly coercive in momentum. K is a given closed set. The equation is H(x,Du)=mu on its complement, with u<=0 on K. The critical level is the infimum over real mu admitting a globally Lipschitz subsolution. For each mu at least that infimum, the displayed envelope is the pointwise supremum over continuous functions that are C^{0,1} off K and are viscosity subsolutions there with the boundary inequality. These are universal choices of H,K,mu,x, not existentially selected data. Theorem 2.52 claims that this envelope is C^{0,1} off K and solves the equation there. A Lipschitz bound may depend on H and mu; no uniform numerical bound is printed. The source does not explicitly exclude empty K or require attainment of the infimum. Those boundary issues require separate checking, rather than silently treating them as assumptions.


## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Meaning / source correspondence |
|---|---|---|
| `n : ℕ` | standing | Dimension of Rⁿ; zero dimension allowed and discussed below. |
| `H : Euc n → Euc n → ℝ` | source | Arbitrary Hamiltonian parameter of all three definitions. |
| `μ : ℝ` | source | Level parameter in the class and envelope; bound μ≥μ* is reserved for theorems. |
| `K : Set (Euc n)` | source | Constraint set; definitions are total, closedness is a theorem hypothesis. |
| `u : Euc n → ℝ` | source | Candidate constrained subsolution; existentially quantified for the critical level. |
| Class field `Continuous u` | source | Continuity on all of Rⁿ, including K. |
| Class field `LocallyLipschitzOn Kᶜ u` | ruled (docs/SPEC_CHANGES.md, 13 December 2026, Theorem 2.52 / misprint 46) | The explicitly recorded local reading of C^{0,1}, not an equivalence with the printed bounded Lipschitz space. |
| Class field `IsStaticViscositySubsolution Kᶜ (H-μ) u` | source | Equation inequality only off K. |
| Class boundary point `x` | source | Every point in K. |
| Class boundary hypothesis `x ∈ K` | source | Only points of the constraint set carry this inequality. |
| Class field `u x ≤ 0` | source | Nonpositive, not identically zero, boundary data. |
| Critical-level internal `μ : ℝ` | source | All real levels admitting a globally Lipschitz constrained subsolution. |
| Critical-level witness `C : NNReal` | source | Existential global Lipschitz constant. |
| Critical-level field `LipschitzWith C u` | source | Global Lipschitz condition, deliberately different from local regularity of the envelope class. |
| Envelope evaluation point `x : Euc n` | source | Every ambient point, including points in K. |
| Envelope image variable `u ∈ constrainedSubsolutions H μ K` | source | All candidates, no selection of a single candidate. |
| Dummy value argument in `fun x _ p => H x p - μ` | typing | Static-viscosity API has a value slot, but this PDE does not depend on u itself. |
| Viscosity test point `x` | source | Every spatial test point. |
| Viscosity domain hypothesis `x ∈ Ω` | source | Tests occur only on the PDE domain. |
| Viscosity upper test slope `p` | source | Every Euclidean slope. |
| Upper test hypothesis `p ∈ frechetSuperdiffWithin Ω u x` | source | The source upper Fréchet differential; H(x,p)-c ≤ 0 is required. |
| Superdifferential tolerance `ε : ℝ` | typing | Every real error tolerance. |
| Superdifferential hypothesis `0 < ε` | typing | Positive tolerance in the equivalent epsilon definition of limsup. |
| Superdifferential nearby point `z`, eventually in `𝓝[Ω] x` | typing | u(z) ≤ u(x)+p·(z-x)+ε‖z-x‖; on open Ω this is precisely the ambient test. |

## Source against note; note against Lean

The three bodies at `lean/PDEBase/Spec/HamiltonJacobi/MaximalSubsolutionFormulas.lean:71,80,91` match the numbered Statement. In particular, the critical level keeps the source's **global** Lipschitz requirement; it is not silently replaced by the larger locally Lipschitz class. Global Lipschitz regularity implies the continuity and local Lipschitz conditions used by the latter, so the prose description in item 2 agrees with the separate Lean formula.

There is a real, expressly recorded departure from the literal source for the envelope class. `literature/books/Tran2021/appendix-HJ-notions.tex:186–223` defines C^{0,1} as bounded and globally Lipschitz; this is not the local class. Misprint 46 and `docs/SPEC_CHANGES.md` (13 December entry) record the adopted interpretation, and the note spells it out. Removing boundedness is necessary even for H(p)=(p-1)², K={0}, μ=0: the natural candidate u(x)=x is unbounded, whereas a globally bounded candidate with u′=1 off 0 cannot exist. Removing cross-K Lipschitz control is a further interpretation, not something that follows merely from that example. The note honestly distinguishes it using minus the Cantor function on K equal to the Cantor set, H(p)=|p|, μ=0: it is continuous and locally constant off K but not Lipschitz across arbitrarily close complementary intervals. The recorded reading is mathematically coherent because coercivity bounds slopes on every ball off K; it does not control oscillation through K. This pass is for that documented corrected definition, not a claim of literal equality with the appendix's class.

`LocallyLipschitzOn` uses neighborhoods relative to Kᶜ; for closed K these are equivalent to ambient neighborhoods at points off K. For arbitrary K the definition remains the relative notion, as usual. The generalized bare parameters make no regularity assertion about H. Continuity is included, so discontinuous fake viscosity solutions do not enter the class. On the closed-set setting Kᶜ is open and the relative Fréchet tests are exactly Tran's tests.

## Separate definition verdicts

- **Body: PASS.** All three formulas match the Statement, including boundary inequality and the distinction between the two candidate classes.
- **Carrier/type: PASS.** Ordinary pointwise real functions and real-valued total infimum/supremum operations. The Statement explicitly describes their default-zero cases; it does not present them as extended-real suprema.
- **Representative independence: PASS.** No quotient or almost-everywhere representative is selected. The viscosity and continuity conditions concern pointwise functions.
- **Characterization: PASS for the recorded corrected reading.** Membership is an iff conjunction of the required properties, and the envelope ranges over every such member. The Cantor example shows why no equivalence with the literal bounded/global class is being claimed.
- **Arbitrary choice/junk values: PASS with the stated domain convention.** No `Classical.choose` occurs in these bodies. `sInf` and `sSup` are uniquely determined when genuine, and otherwise have the explicit zero value stated in the note. In particular K=univ makes the critical-level set all of R and its real infimum zero, although its extended-real infimum would be minus infinity. K=empty can give an unbounded envelope. An empty class at an unattained critical level also gives zero; it does not then define a source maximal solution.

Under the theorem's actual assumptions the candidate class is nonempty and point values are bounded above by C_μ dist(x,K): follow a segment to a nearest point of the nonempty closed set and use the coercive local slope bound plus continuity. Thus the supremum is genuine there. The critical-level infimum is genuine for a proper closed K, since constants supply large admissible levels, while the global lower bound of H excludes sufficiently negative ones. In dimension zero K is either empty or the whole singleton, already covered by the stated totalization.

Nonvacuity: H(p)=|p|, K={0}, μ=1 admits u=0 and envelope |x|. The derivative and integral fallback traps do not occur in these three bodies: viscosity tests use inequalities, not an evaluation of the candidate's nonexistent derivative. All definitions are readable without hidden bundles.

The sentence in “Why it matters” saying “for μ≥μ* it is a viscosity solution” should be read with the nonemptiness qualification in the linked theorem and this note's own Fidelity section; taken alone it is too broad. The explicit Statement defines only the totalized objects and does not assert that false unconditional theorem.

Verdict: PASS
The current definitions characterize the explicitly documented corrected class and expose their real-infimum/supremum defaults. This is not approval of the unqualified printed critical-level theorem or of treating local and global Lipschitz classes as identical.

## Mechanical warnings and scope

Ran `mfg.py coherence` without `--write`. It printed no argument-free-Prop warning for this statement (indeed no `warning:` line), but reported the existing out-of-date `docs/ledger.csv` and 367 upstream declarations without notes project-wide. Those are not passing build results. The actual Spec bodies and challenge text above were inspected as well: their predicates have data parameters and no fixed, unproved proposition is smuggled into a hypothesis. No records or generated files were changed. This is a fidelity audit of statements, not a claim that the open targets have proofs; no build or kernel replay was performed.

The four listed traps about compact support on restricted measures, the dual of L-infinity, vector-valued compactness and weak compactness of bounded L-one families are not used here. The vector space is explicitly finite-dimensional real Euclidean space.

Form validation: `mfg.py audit-form` is run on this report with the other five comparisons. No other system's comparison was read.
