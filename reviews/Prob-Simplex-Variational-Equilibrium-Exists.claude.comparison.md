# Claude audit of Prob-Simplex-Variational-Equilibrium-Exists

## Premises (source first)
Ferreira, Gomes and Üçer (2025, revised manuscript, `literature/papers/FerreiraGomesUcer2025/FGU-monotone_revised.tex`), Theorem 2.16 (label `thm:monotone.abstract-weak`): X reflexive Banach, K ⊂ X nonempty convex, A : K → X' monotone and coercive; then ∃ u ∈ cl K with ⟨A[v], v - u⟩ ≥ 0 for all v ∈ K (weak VI). Remark 2.17 (`rmk:hemicontinuous-upgrade`): if moreover u ∈ K and A is hemicontinuous, u solves the strong VI ⟨A[u], v - u⟩ ≥ 0 for all v ∈ K. The proof notes that for bounded K the result is a corollary of Debrunner–Flor, without coercivity.

## Binder table
| Binder or hypothesis | Classification | Why |
|---|---|---|
| ι, [Fintype ι] | ruled | X = R^ι, a finite-dimensional (reflexive) space: a restricted case, plan.md section 7, "A stepping stone may be approved" (decided by the owner on 22 Nov 2026); the title and Statement name the simplex setting and the Fidelity calls it a specialization |
| [Nonempty ι] | source | K nonempty (the simplex is empty for empty ι) |
| A : (ι → ℝ) → (ι → ℝ) | source | the operator, valued in R^ι ≅ X' via the dot product |
| hCont : ContinuousOn A (ProbSimplex ι) | source | continuity on K implies the hemicontinuity of Remark 2.17 |
| hMono : IsLasryLionsMonotoneOn (ProbSimplex ι) A | source | monotonicity of A on K, ⟨A m₁ - A m₂, m₁ - m₂⟩ ≥ 0 |
| K = ProbSimplex ι | ruled | a compact convex K: same stepping-stone ruling (plan.md section 7, decided by the owner on 22 Nov 2026); boundedness replaces coercivity as the source's proof itself says |

## Source against note
The note states the strong VI on the simplex, which is Theorem 2.16 plus Remark 2.17 for K = Δ(ι), closed so that u ∈ cl K = K. Coercivity is dropped because K is bounded, which the source's proof allows. It is a restricted case of the source's theorem, named as such in the title and Fidelity ("finite-state simplex specialization").

## Proof sketch of the restricted case
Δ(ι) is nonempty, compact and convex, and A is continuous on it, so Hartman–Stampacchia (or Debrunner–Flor for the weak VI, then Minty via Remark 2.17, as the Lean proof does) gives m* ∈ Δ(ι) with Σ_i A_i(m*)(ν_i - m*_i) ≥ 0 for all ν ∈ Δ(ι).

## Note against Lean (and challenge)
Lean `MFG.FiniteState.exists_probSimplex_variational_equilibrium`: `∃ m_star ∈ ProbSimplex ι, ∀ ν ∈ ProbSimplex ι, 0 ≤ ∑ i, A m_star i * (ν i - m_star i)`, matching the note. The challenge `Challenges.MFG.FiniteState.Existence` states it verbatim.

## Junk values and vacuity
No derivatives, integrals or divisions. Satisfiable: A = 0 or A = id. Not a weak target for the restricted setting: it is the strong VI, not the weak one.

## Remark (not affecting the verdict)
The Fidelity would be clearer if it stated the source's general setting (reflexive Banach space, coercive A, weak VI) and said explicitly that the note proves less; it says "specialization", which suffices. "Omitted from challenges" is out of date.

Verdict: PASS
