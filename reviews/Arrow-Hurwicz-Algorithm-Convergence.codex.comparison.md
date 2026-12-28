# Fidelity comparison: Arrow-Hurwicz-Algorithm-Convergence

Auditor: codex. Date: 2026-11-23.

Source reconstruction (recorded before opening the Lean or challenge; citation-location extraction preceded it): Ekeland–Temam, Convex Analysis and Variational Problems (1999), Chapter VII §1.2, printed pp. 191–193 (PDF pp. 206–208), Proposition 1.2 and (1.33)–(1.50). V and Z are real Hilbert spaces; B is a nonempty closed convex subset of Z. Universally fix bounded linear Φ:V→Z and A:V→V′, symmetric and coercive with some fixed α>0 and ⟨Av,v⟩≥α‖v‖² for every v. Fix ℓ∈V′. The printed quadratic is J(v)=⟨Av,v⟩−2⟨ℓ,v⟩, but (1.39) uses Au−ℓ+Φ* p=0: these have a factor-of-two discrepancy. The source asserts a saddle pair (ū,p̄) for J(v)+⟨p,Φv⟩, with p̄∈B; its proof uses the stationarity equation and projection fixed-point condition. For arbitrary p⁰∈B and u⁰∈V, select positive steps ρ₁,ρ₂ (depending only on A,Φ and their bounds) and define uⁿ⁺¹=uⁿ−ρ₁ S⁻¹(Auⁿ−ℓ+Φ*pⁿ), pⁿ⁺¹=Π_B(pⁿ+ρ₂Φuⁿ⁺¹). Conclusion: uⁿ→ū strongly. Proof uses β with ‖I−ρ₁S⁻¹A‖≤β<1 and ρ₁ρ₂‖Φ‖²<2(1−β). No convergence of pⁿ is asserted. Completeness and canonical Riesz identification are standing Hilbert-space conventions. The source's asserted saddle existence for unrestricted unbounded B needs independent scrutiny.

Verdict: PASS

This is a valid, explicitly conditional convergence result for the corrected quadratic normalization. The note openly states its saddle-point hypothesis and explains why the source's unconditional saddle-existence claim cannot be retained. The actual iteration, coupled step condition and strong primal convergence agree with the source's proof. No dual convergence is silently asserted.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| universe `u_1` | typing | Primal universe level only. |
| universe `u_2` | typing | Dual universe level only. |
| `V : Type u_1` | source | Primal space. |
| `Z : Type u_2` | source | Dual-iteration space. |
| `[NormedAddCommGroup V]` | source | Hilbert norm on V. |
| `[InnerProductSpace ℝ V]` | source | Real inner-product geometry. |
| `[CompleteSpace V]` | source | V is Hilbert. |
| `[NormedAddCommGroup Z]` | source | Hilbert norm on Z. |
| `[InnerProductSpace ℝ Z]` | source | Real inner-product geometry. |
| `[CompleteSpace Z]` | source | Z is Hilbert. |
| `B : Set Z` | source | Dual constraint set. |
| `hB_conv : Convex ℝ B` | source | Convexity in (1.33). |
| `A : V →L[ℝ] V` | source | Bounded linear A, canonically Riesz-identified. |
| `ℓ : V` | source | Linear term, canonically Riesz-identified. |
| `Φ : V →L[ℝ] Z` | source | Bounded linear coupling. |
| `hA_symm` | source | Symmetry in (1.34). |
| `u : V` in `hA_symm` | source | Arbitrary first symmetry test vector. |
| `v : V` in `hA_symm` | source | Arbitrary second symmetry test vector. |
| `u_bar : V` | source | Primal component of the chosen saddle. |
| `p_bar : Z` | source | Dual component of the chosen saddle. |
| `hp_bar : p_bar ∈ B` | source | Feasibility of the saddle multiplier. |
| `hsaddle` | ruled | `plan.md` §7, owner decision of 22 November, restricted statements: Statement explicitly assumes a saddle and Fidelity explicitly explains source's false existence assertion and this conditional scope. |
| `v : V` inside `IsSaddlePointOn` | source | All primal competitors. |
| `v ∈ Set.univ` inside `IsSaddlePointOn` | typing | Automatic membership in the full primal domain. |
| `q : Z` inside `IsSaddlePointOn` | source | All dual competitors. |
| `q ∈ B` inside `IsSaddlePointOn` | source | Dual competitors are feasible. |
| `u : ℕ → V` | source | Arbitrary primal iteration sequence. |
| `p : ℕ → Z` | source | Arbitrary dual iteration sequence. |
| `ρ₁ : ℝ` | source | Fixed primal step. |
| `ρ₂ : ℝ` | source | Fixed dual step. |
| `hρ₁ : 0 < ρ₁` | source | Strictly positive primal step. |
| `hρ₂ : 0 < ρ₂` | source | Strictly positive dual step. |
| `hstep` | source | The quantitative negativity condition in the source proof, p.193, with β=‖I−ρ₁A‖. |
| `hu_step` | source | Primal recurrence (1.41), after Riesz identification. |
| `n : ℕ` in `hu_step` | source | Recurrence holds at every time step. |
| `hp_mem` | source | Feasibility of every pⁿ, including n=0. |
| `n : ℕ` in `hp_mem` | source | Every dual iterate. |
| `hp_proj` | source | Metric projection (1.43), stated by its minimizing property. |
| `n : ℕ` in `hp_proj` | source | Every dual update. |
| `q : Z` in `hp_proj` | source | Every competitor for the distance minimum. |
| `q ∈ B` in `hp_proj` | source | Only feasible competitors. |

Source corrections, with explicit checks: the printed J(v)=⟨Av,v⟩−2⟨ℓ,v⟩ has derivative 2Av−2ℓ, whereas the source recurrence and stationarity use Av−ℓ. The note consistently uses half that printed J throughout the saddle assumption and iteration. With V=Z=ℝ, B={1}, A=I, ℓ=0, Φ=I, the printed L has minimizer −1/2 but the recurrence has fixed point −1; this verifies the discrepancy. For the second correction, take V=Z=ℓ², B=Z, A=I, Φ(x)_k=x_k/k for k≥1 and ℓ_k=1/k. A saddle would require Φū=0, hence ū=0, and Φ*p̄=ℓ, hence p̄_k=1, impossible in ℓ². Thus a saddle is not guaranteed by (1.33)–(1.36). The note's explicit conditional theorem is acceptable under the cited §7 ruling, and does not establish the source's false unconditional existence claim or count as its full coverage.

No coercivity or closure sleight of hand: hstep forces β=‖I−ρ₁A‖<1 since its left side is nonnegative. Consequently ⟨Av,v⟩≥(1−β)‖v‖²/ρ₁, providing positive uniform coercivity. Closedness of B is used in the source only to ensure existence of projections. The note assumes actual minimizers at every update, states only convexity of B, and supplies p_bar∈B, so neither feasibility nor an empty-set loophole is hidden. This extension is valid under `plan.md` §14: the proof below uses only convexity and those actual minimizing witnesses, not closure. This avoids a chosen arbitrary projection on a nonclosed set.

Independent proof of this extension and convergence: saddle inequalities give Aū−ℓ+Φ*p̄=0 and ⟨q−p̄,Φū⟩≤0 for q∈B. Define w_n=u_n−ū, r_n=p_n−p̄, λ=ρ₂/ρ₁>0 and β as above. Convexity plus the minimizing property yields the projection variational inequality and then ‖r_{n+1}‖≤‖r_n+ρ₂Φw_{n+1}‖. Combine this with w_{n+1}=(I−ρ₁A)w_n−ρ₁Φ*r_n and Cauchy–Schwarz to obtain E_{n+1}+γ‖w_{n+1}‖²≤E_n, where E_n=‖r_n‖²+λβ‖w_n‖²≥0 and γ=λ[2(1−β)−ρ₁ρ₂‖Φ‖²]>0. Telescoping proves square summability and w_n→0. Every step is valid for a convex nonclosed B when the given projections exist.

Note against Lean: the independent challenge and implementation have identical assumptions and conclusion. `IsSaddlePointOn` is the upstream predicate ∀v∈V,∀q∈B,L(ū,q)≤L(v,p̄); its lack of membership fields is correctly compensated by `hp_bar`, with ū∈univ automatic. The Hilbert adjoint is the genuine upstream adjoint, not an arbitrary linear map. No project-defined structure hides a hypothesis. `Tendsto u atTop (nhds u_bar)` is norm/strong convergence on V. The update uses u(n+1) in the dual step, which is essential and matches (1.43).

Constants and nonvacuity: the conclusion has no existential constant or newly chosen limit; the specified saddle's primal component is the limit. Admissible steps can depend on A, its norm/coercivity and ‖Φ‖, with no dependence on n or initial data. For example V=Z=ℝ, A=I, ℓ=0, Φ=0, B=ℝ, ρ₁=ρ₂=1, p_n=p₀ and u_{n+1}=0 satisfy all assumptions with (ū,p̄)=(0,0). The hypotheses quantify arbitrary sequences satisfying the actual recurrence, not a sequence whose convergence has been assumed. The only division in the stated quadratic is by 2. No junk derivative, integral, `Classical.choose`, or representative choice occurs. The target is substantial primal convergence. The usual support/duality/L¹ subsequence traps do not apply, and vector geometry is correctly Hilbertian.

Mechanical warnings and verification: `python3 tools/mfg.py coherence` was run read-only by the coordinating auditor and exited 0 (686 notes, 0 problems). It printed no warning for this statement, and no zero-argument `Prop` warning. Its three unrelated open-task warnings concern GPSM notes; the global missing-upstream-note count is not a statement-specific warning. I inspected the named declaration, its independent challenge, relevant definitions, and the local source; I did not compile, record an audit, or inspect another comparison. No new axiom or formal proof certification is claimed by this review.
