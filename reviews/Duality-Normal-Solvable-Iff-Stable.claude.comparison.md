# Duality-Normal-Solvable-Iff-Stable: Claude comparison

Verdict: PASS. The Lean is Ekeland-Témam Corollary III.2.1 (the three conditions (i), (ii), (iii) are equivalent) under hypothesis (2.1), Φ in Γ0(V x Y). V and Y are real normed spaces, paired with their continuous duals: V and Y carry the norm topology and V* carries the weak-* topology. The definitions of normality, stability and solvability match Definitions 2.1 and 2.2 and (1.1) for this pairing, including the subtle points: k is lower semicontinuous for the weak-* topology, and dual stability asks for a subgradient in V, not in V**. One remark, which does not fail the audit: the source works with general paired locally convex spaces. The Statement names the normed setting, and the Fidelity section names the source's general duality, but it could say in so many words that the note covers the normed case only.

## Premises (from the source)

Source: I. Ekeland and R. Témam, *Convex Analysis and Variational Problems*, SIAM 1999, `literature/books/foundations/EkelandTemam1999.pdf` (a scanned PDF with no text layer; I read the page images of printed pp. 46-52). Corollary 2.1 is on printed p. 52 (PDF page 67).

- Standing setting (Chapter III, Section 1, p. 46): V and V* are topological vector spaces placed in duality by a bilinear pairing, and likewise Y and Y*. As in Chapter I, they carry locally convex topologies compatible with the pairing. Φ : V x Y -> R-bar. The primal problem P is inf_u Φ(u, 0). The dual problem P* is sup_{p*} -Φ*(0, p*), where Φ* is the conjugate on V* x Y* for the pairing <(u*, p*), (u, p)> = <u*, u> + <p*, p>. P is a minimisation problem, P* is written as a maximisation problem, and the perturbations of P* are by v* in V* (so that -P*'s value function is k(v*) = inf_{p*} Φ*(v*, p*)).
- Section 2 standing hypothesis (2.1), p. 49: Φ in Γ0(V x Y), meaning convex, lower semicontinuous, never -∞ and not identically +∞.
- (2.2): h(p) = inf_u Φ(u, p).
- (1.1): a solution of P is a u with Φ(u, 0) = inf P (and similarly for P*).
- Definition 2.1 (p. 51): P is normal if h(0) is finite and h is l.s.c. at 0.
- Definition 2.2 (p. 51): P is stable if h(0) is finite and h is subdifferentiable at 0. For P*, this is read in the pairing (V*, V), so its subgradients lie in V and its topology is one compatible with that pairing (for instance weak-*).
- Corollary 2.1 (p. 52), under (2.1): equivalent are (i) P and P* normal and have some solutions; (ii) P and P* stable; (iii) P stable and has some solutions.
- No constants or witnesses: this is an equivalence of properties.

## Comparison with the note and the Lean

Lean (`lean/AnalysisBase/Convex/Lagrangian.lean`) and challenge (`Challenges/AnalysisBase/Convex/Lagrangian.lean`, line 19) are the same statement, the one shown in the note's generated block.

Definitions, from `lean/AnalysisBase/Spec/Convex/Basic.lean`:

- `IsProper f`: never `⊥`, and some value is not `⊤`. That is "never -∞, not identically +∞".
- `conjugate f p = ⨆ x, (p x : EReal) - f x`, the Fenchel conjugate on the continuous dual. Because Φ is never `⊥`, the EReal subtraction has no ambiguous case. With `ustar.coprod pstar`, it is Φ*(u*, p*) for the pairing <u*, u> + <p*, p>, as in the source.
- `subdifferential f x = {p | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y, f x + p (y - x) ≤ f y}`, the continuous supporting functionals at a finite point. "Subdifferential nonempty" therefore includes "f(x) finite", which is exactly Definition 2.2's "h(0) finite and h subdifferentiable at 0". It is not vacuous at ±∞.

Hypotheses:

- `hΦc : ConvexOn ℝ {z | Φ z < ⊤} (fun z => (Φ z).toReal)` together with `hΦ`: on the effective domain Φ is real valued (it is never `⊥`), so `toReal` loses nothing. `ConvexOn` includes convexity of the domain. Together these are equivalent to convexity of the extended-valued Φ.
- `hΦl`: lower semicontinuity in the product norm topology. For a convex function, this is equivalent to weak lower semicontinuity (closed convex sets are weakly closed), so it is the Γ0 condition for the pairing.

The `let` bindings:

- `h p = ⨅ u, Φ (u, p)` is (2.2).
- `k u* = ⨅ p*, Φ*(u*, p*)` is the value function of -P* under its perturbations, as the source sets up.
- `P_normal`: h(0) finite, and h l.s.c. at 0 in the norm topology. For convex h (Lemma 2.1), lower semicontinuity at a point is equivalent in the norm and weak topologies, because it says h(0) equals the closed convex hull's value, and the norm and weak closures of a convex epigraph agree. This is Definition 2.1.
- `Pstar_normal`: k(0) finite and k l.s.c. at 0 for the weak-* topology (through `WeakDual`). That is the topology compatible with the pairing (V*, V), which is the one the source's Prop 2.1 argument (k** equal to k's l.s.c. hull) needs. Using the norm topology of V* here would be wrong for non-reflexive V, and the note avoids it.
- `P_solvable`: some ū with Φ(ū, 0) = h(0), which is (1.1).
- `Pstar_solvable`: some p̄* with -Φ*(0, p̄*) = -k(0), which is (1.1) for P*.
- `P_stable`: ∂h(0) nonempty in Y*. With the finiteness built into `subdifferential`, this is Definition 2.2.
- `Pstar_stable`: some u in V with J_V(u) in ∂k(0). By the definition, this means k(0) is finite and k(v*) >= k(0) + v*(u) for all v*: a subgradient in V for the pairing (V*, V). This is Definition 2.2 for P*. The note explains why asking for an arbitrary element of V** would be wrong on c_0.
- Conclusion: (i ↔ ii) ∧ (ii ↔ iii). The source states (i ↔ ii) and (i ↔ iii), which says the same thing.

Note against Lean: the Statement lists each property in words that match the Lean, including the weak-* topology and the canonical image J_V(u). Fidelity cites Corollary III.2.1 on p. 52, which I checked against the page.

Vacuity: Φ ≡ 0 is proper, convex and l.s.c. Then h ≡ 0, ∂h(0) = {0}, Φ*(u*, p*) = 0 if (u*, p*) = 0 and +∞ otherwise, k(0) = 0, and J(0) is in ∂k(0). So all the properties hold, and the hypotheses are satisfiable.

Setting: the source works with arbitrary paired locally convex spaces. The Lean uses a normed V and Y with their continuous duals, which is one admissible pairing (norm topology on V and Y, weak-* on V* and Y*). The Statement names this setting. Section 14 of plan.md fixes normed, Banach or Hilbert spaces as the default setting for functional analysis. The Fidelity section describes the source's separating duality, but does not say outright that the note proves only the normed case. I'd add that sentence, but the Statement is explicit, so I don't count it as presenting a restricted case as the source's theorem.

| Binder or hypothesis | Classification | Why |
|---|---|---|
| `V : Type*` with `NormedAddCommGroup V`, `NormedSpace ℝ V` | ruled | plan.md section 7, "Restricted statements", and section 14's functional-analysis setting: a normed space with its continuous dual is one of the source's paired spaces, and the Statement names it |
| `Y : Type*` with `NormedAddCommGroup Y`, `NormedSpace ℝ Y` | ruled | same as V: plan.md section 7, "Restricted statements", and section 14 |
| `Φ : V × Y → EReal` | source | Φ : V x Y -> R-bar |
| `hΦ : IsProper Φ` (never `⊥`; finite somewhere) | standing | (2.1), Φ in Γ0: never -∞, not identically +∞ |
| `hΦc : ConvexOn ℝ {z with Φ z < ⊤} (toReal ∘ Φ)` | standing | (2.1), Φ convex |
| `hΦl : LowerSemicontinuous Φ` | standing | (2.1), Φ l.s.c. |
| `h`, `k` (`let`) | source | (2.2), and the value function of the dual problem |
| `P_normal`, `Pstar_normal` (`let`) | source | Definition 2.1, for P and P* |
| `P_solvable`, `Pstar_solvable` (`let`) | source | (1.1), "has some solutions" |
| `P_stable`, `Pstar_stable` (`let`) | source | Definition 2.2, for P and P* |

## Constants and witnesses

None. The conclusion is a pair of equivalences between properties, as in the source.

## Mechanical warnings

The `let`-bound `Prop`s are local abbreviations that depend on Φ, not fixed claims assumed as hypotheses. The Spec definitions `IsProper`, `subdifferential` and `conjugate` all take arguments. There is no `Prop` with no arguments in the closure.
