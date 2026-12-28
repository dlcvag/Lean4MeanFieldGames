# Fidelity comparison: Saddle-Point-Iff-Variational-Inequalities

Auditor: claude (Anthropic family), 2026-11-22.

## Source premises (reconstructed before reading the Lean)

Source read: Ekeland and Témam, Chapter VI, §1, Proposition 1.6, printed pp. 169-170, equations (1.17)-(1.20) (PDF pp. 184-185), with the Definition 5.2 of Gâteaux differentiability on printed p. 23 (PDF p. 38). I opened the page images of printed pp. 168-171 and 21-23.

Premises: (1.13)-(1.16) plus (1.17): for every u ∈ 𝒜, p ↦ L(u,p) is Gâteaux-differentiable; (1.18): for every p ∈ ℬ, u ↦ L(u,p) is Gâteaux-differentiable. Conclusion: (ū,p̄) ∈ 𝒜×ℬ is a saddle point iff ⟨∂L/∂u(ū,p̄), u-ū⟩ ≥ 0 for all u ∈ 𝒜 (1.19), and ⟨∂L/∂p(ū,p̄), p-p̄⟩ ≤ 0 for all p ∈ ℬ (1.20). Equation (1.20) is printed with ∂L/∂v in place of ∂L/∂p (misprint; the proof says it is analogous).

Gâteaux differentiability: the book's Definition 5.2 (Chapter I, printed p. 23) takes F : V → ℝ and requires the one-sided limit as λ → 0₊ of (F(u+λv)-F(u))/λ to equal ⟨v,u*⟩ for every v ∈ V with u* ∈ V*. Applied to v and -v this gives a two-sided derivative along each line, which is exactly `HasDerivAt (fun t => F (u + t • v)) (⟨u*,v⟩) 0`. The Lean `StrongDual ℝ V` is V*. So the Lean hypothesis is the book's notion for a function defined on all of V (the Lean L is total on V×Z). The book writes L on 𝒜×ℬ only and implicitly relies on such an extension (or one-sided directions into 𝒜); the Lean requires the genuine two-sided derivative at points of A, which for L given only on A×B is a mild extra reading (not a restriction when A is open, e.g. the whole space). I record this as `source` with this caveat.

## Binder table (`AnalysisBase.Convex.isSaddlePointOn_iff_variational_inequalities`)

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `V Z`, `NormedAddCommGroup`, `NormedSpace ℝ` | ruled | Normed spaces instead of reflexive Banach spaces (section 14). Reflexivity, completeness, closedness, non-emptiness and semicontinuity are not used; sketch below. |
| `A B`, `hA : Convex ℝ A`, `hB : Convex ℝ B` | source | Convexity from (1.13)-(1.14); closed/non-empty dropped (more general). |
| `L : V → Z → ℝ` | source | Real-valued L, total as discussed. |
| `hL_conv`, `hL_conc` | source | Convex in u, concave in p (1.15)-(1.16); semicontinuity dropped, not used. |
| `Lu' : V → Z → StrongDual ℝ V`, `hLu : ∀ p ∈ B, ∀ u ∈ A, ∀ v, HasDerivAt (t ↦ L (u+t•v) p) (Lu' u p v) 0` | source | (1.18): Gâteaux differentiability in u with differential Lu' (see caveat above). The existential 'there exists Lu'' of the printed Statement is the implicit argument. |
| `Lp' : V → Z → StrongDual ℝ Z`, `hLp : ∀ u ∈ A, ∀ p ∈ B, ∀ q, HasDerivAt (t ↦ L u (p+t•q)) (Lp' u p q) 0` | source | (1.17): Gâteaux differentiability in p. |
| `ubar : V`, `hu : ubar ∈ A`, `pbar : Z`, `hp : pbar ∈ B` | source | (ū,p̄) ∈ 𝒜×ℬ as in the statement of Proposition 1.6. |

Proof sketch that the more general statement is true. (⇒) If (ū,p̄) is a saddle point and u ∈ A, then t ↦ L(ū+t(u-ū),p̄) is ≥ L(ū,p̄) on [0,1] (convexity of A), so its derivative at 0 is ≥ 0, which is ⟨Lu'(ū,p̄),u-ū⟩ ≥ 0; the p inequality is symmetric. (⇐) For u ∈ A convexity of g(t)=L(ū+t(u-ū),p̄) on [0,1] gives L(u,p̄)-L(ū,p̄) ≥ g'(0) = ⟨Lu',u-ū⟩ ≥ 0, and likewise L(ū,p) ≤ L(ū,p̄) by concavity. Together these give L(ū,p) ≤ L(ū,p̄) ≤ L(u,p̄), which is the saddle condition (and equivalent to the exchange formula by transitivity).

## Constants and witnesses

Conclusion: an iff between the saddle property and the two variational inequalities, with Lu'(ū,p̄), Lp'(ū,p̄) the Gâteaux differentials from the hypotheses. Matches (1.19)-(1.20), with the misprint ∂L/∂v read as ∂L/∂p.

## Traps

- `fderiv` junk: avoided; the differentials are explicit hypotheses, and `HasDerivAt` asserts differentiability. The hypotheses are satisfiable (L(u,p) = u² - p² on ℝ×ℝ).
- Vacuity: neither side of the iff is trivial.
- Restriction of class: none, apart from the total-L reading of the Gâteaux notion discussed above, which is the standard notion for F: V → ℝ.
- Statement standing alone: 'saddle point' is not defined in the Statement; it is the standard notion (L(ū,p) ≤ L(ū,p̄) ≤ L(u,p̄)), equivalent to the Lean formula (Mathlib's `IsSaddlePointOn` plus membership). Acceptable, a minor point. 'Directional derivative of t ↦ L(u+tv,p) at 0' means the two-sided derivative; that is how it must be read to match the Lean.
- Mathlib restatement: no (uses the project's `isMinOn_iff_variational_inequality`, not a Mathlib lemma).
- Erratum: printed ∂L/∂v in (1.20).

Verdict: PASS

Reasons: the hypotheses are the book's (1.17)-(1.18) in the book's own notion of Gâteaux differentiability, the conclusion is (1.19)-(1.20), and the extra generality (no reflexivity or semicontinuity) is justified by my sketch.
