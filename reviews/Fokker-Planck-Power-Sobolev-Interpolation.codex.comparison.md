# Fidelity comparison: Fokker-Planck-Power-Sobolev-Interpolation

Auditor: codex. Date: 2026-12-12.

## Source premises and quantifiers

Source reconstructed before opening the target Lean or challenge: `literature/books/GomesPimentelVoskanyan2016.pdf`, Lemma 4.14 and (4.21)–(4.25), p. 42, together with Proposition 4.10. For smooth nonnegative m on the unit torus with ∫m=1, choose β₀>1, θ>1, β_{n+1}=θβ_n, 1<q<d/(d−2), and κ=(d+2q−dq)/(q((θ−1)d+2)). Here 2*=2d/(d−2), so this finite-critical-exponent argument is in d>2. The conclusion is ‖m^{β_{n+1}}‖_q≤C(∫m^{β_n})^{θκ}[1+(∫|D(m^{β_{n+1}/2})|²)^{1−κ}]. The proof first establishes Hölder interpolation (4.24), then derives (4.25) using the Sobolev inequality and mass one. C is uniform in m, with allowed dependence on dimension and the fixed exponents. The source does not assume the desired Sobolev bound as an independent hypothesis.

## Comparison and verdict

Verdict: PASS

This passes as the explicitly conditional Sobolev-interpolation step stated in the note, under `plan.md` §7, “Restricted statements and project lemmas”. It must not count as a proof of all of Lemma 4.14 from just smoothness, nonnegativity and mass one. Both the Statement and Fidelity make `hsob` an assumption and explain the omitted derivation from Proposition 4.10. This is the combination of the two inequalities in the source proof, with its analytic input exposed.

The handwritten Statement agrees with `lean/PDEBase/FokkerPlanck/PowerIteration.lean:814` and `Challenges/PDEBase/FokkerPlanck/PowerIteration.lean:220`. In particular, the current signatures include `hf_diff` and `hf_grad`, as logged in `docs/SPEC_CHANGES.md`, 12 December 2026. The generated listing in the note still omits those two hypotheses. That listing is stale and needs regeneration by the record/export workflow; the present pass is for the current theorem and the handwritten mathematical Statement. I have not changed the generated block. The Lean docstring's remark that Proposition 4.10 is “not yet” in the library is also historical; the note correctly points to the separately formalized Sobolev result without claiming to apply it here.

The `GPV` bibliography key identifies the inspected book. I checked the cross-referenced `Fokker-Planck-Power-Interpolation` Statement, which specifies β_n>0, and the printed formulas (4.21)–(4.25), including the exponents on both sides.

## Binder and hypothesis table

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `θ : ℝ` | source |
| `q : ℝ` | source |
| `βn : ℝ` | source |
| `βnext : ℝ` | source |
| `κ : ℝ` | source |
| `C_S : ℝ`, externally supplied Sobolev constant | ruled (plan.md section 7, Restricted statements and project lemmas; conditional input explicitly disclosed) |
| `hd : 2 < (d : ℝ)` | standing |
| `hθ : 1 < θ` | source |
| `hq1 : 1 < q` | source |
| `hq2 : q < d/(d−2)` | source |
| `hβn : 0 < βn`, allowing more than the source's βn>1 | ruled (plan.md section 14, Lp generalization with independent proof below) |
| `hβnext : βnext = θ*βn` | source |
| `hκ`, explicit expression (4.23) | source |
| `hCS : 0 < C_S` | ruled (plan.md section 7, disclosed conditional Sobolev input) |
| `m : EuclideanSpace ℝ (Fin d) → ℝ` | ruled (plan.md section 14, cell formulation without periodicity; proof below) |
| `hm_cont : Continuous m` | ruled (plan.md section 14, reduced regularity for the interpolation argument; proof below) |
| `hm_nonneg`, including universal spatial binder x | source |
| `hf_diff`, differentiability of m^{βnext/2} | ruled (docs/SPEC_CHANGES.md, 12 December 2026, five PDEBase challenges) |
| `hf_grad`, integrability of the squared gradient on Q | ruled (docs/SPEC_CHANGES.md, 12 December 2026, five PDEBase challenges) |
| `hsob`, the Sobolev estimate for this function with this constant | ruled (plan.md section 7, explicitly disclosed restricted conditional statement) |
| `euclideanCell` dimension parameter | typing |
| expanded cell membership: spatial x, coordinate i and 0<x_i≤1 | standing |
| integration variables x and gradient-function variable y | typing |

No project-defined structure or bundle supplies additional assumptions: the only project definition in the statement closure is `euclideanCell`.

## Independent mathematics and dependencies

Write s=2d/(d−2), B=βnext and E=∫_Q|∇m^{B/2}|². The exponent assumptions imply 0<κ<1 and

`1/(qB) = κ/βn + (1−κ)/(sB/2)`.

Hölder, then raising to B, gives

`(∫m^{qB})^{1/q} ≤ (∫m^{βn})^{θκ}(∫m^{sB/2})^{2(1−κ)/s}`.

This argument is still valid for 0<βn≤1: the actual Hölder weights are qBκ/βn and 2q(1−κ)/s, which are positive and sum to one. It does not require calling L^{βn} a Banach norm. Raise `hsob` to the positive power 1−κ and use `(E+1)^{1−κ}≤E^{1−κ}+1`. This yields exactly `C_S^{1−κ}` times the other two factors in the target, with no loss of exponent or normalization. The proof uses no periodicity or mass-one assumption after `hsob` has been supplied. These facts justify the generalizations under `plan.md` §14 and their identified use in the polynomial iteration.

Constant dependence: the conclusion's constant is exactly C_S^{1−κ}; it depends only on the given Sobolev constant and the exponent parameters. However, no uniform Sobolev constant is constructed here before m is supplied. Applying this as the full source lemma requires a separately uniform C_S derived from the normalized torus Sobolev inequality. This distinction is essential, not cosmetic. For example, with m=A constant, E=0 and `hsob` requires A^B≤C_S. Thus one cannot simply erase `hsob` for arbitrary unnormalized m while retaining a fixed C_S. The note does not erase it. At q=1 or q=d/(d−2) the source's strict exponent choice is not claimed by this target; it faithfully retains (4.22).

Definition body: PASS. `euclideanCell` at `lean/AnalysisBase/Spec/Domains/Torus.lean:43` is the coordinate half-open cube. Carrier/type: PASS, real functions on Euclidean space with Lebesgue measure. Representative independence: PASS; these are actual continuous functions, not quotient functions with derivatives taken from an arbitrary representative. Characterization: PASS; the energy is the classical squared gradient of f, not an arbitrary nonnegative scalar under the same name. Arbitrary choice: PASS; no chosen witness or zero-default operation is used to supply the energy.

Vacuity: choose d=3, θ=2, q=2, βn=2, βnext=4, κ=1/10, C_S=1 and m=1. All hypotheses hold and both sides are one. Nonconstant smooth positive periodic densities have genuine finite energy; the source Sobolev estimate supplies admissible constants for them. The theorem therefore has a useful nonempty class.

Junk values: `hf_diff` rules out the zero fallback for `gradient`, and `hf_grad` explicitly rules out the zero fallback for the energy integral. All other powers are continuous on the compact closure of Q, since the exponents are positive and m≥0, so their integrals are finite. The mathematical reason for those hypotheses remains valid even though the algebraic proof does not consume them. All denominators d−2,q,βn and q((θ−1)d+2) are positive. When m=0 the positive powers are zero and the inequality is valid, not a 0/0 artifact.

Readability: the assumptions are standard classical differentiability, finite Dirichlet energy, and a stated Sobolev estimate. Weak-target check: this is a conditional step, expressly presented as such, not a certificate that the source's Sobolev input has been proved here. Known traps: no L∞ duality, L¹ weak compactness, or false compact-support characterization enters; there is no unspecified Banach-valued target.

Mechanical check: the existing export yields no `disguised_theorems` warning under the read-only detector in `tools/coherence.py`; its local closure is the theorem and `euclideanCell`. Current signatures were checked directly rather than inferred from the stale generated note. No full coherence run, rebuild or fresh kernel verification is claimed.

Validation: `mfg.py audit-form` accepts this comparison. No other system's comparison was read, no expected-verdict fixture was opened, and no audit record was written.
