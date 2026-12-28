# Fidelity comparison: Fokker-Planck-Power-Differential-Inequality

Auditor: codex. Date: 2026-12-12.

## Source premises and quantifiers

Source reconstructed before opening the target Lean or challenge: `literature/books/GomesPimentelVoskanyan2016.pdf`, Proposition 4.12, pp. 41–42; Chapter 4 standing assumptions, p. 35; equation (4.2). Space is the unit flat torus. b is a smooth vector field; m is a positive smooth solution of m_t+div(bm)=Δm. Initially m is a probability density, hence mass one at every time, although that normalization is not used in this estimate. For every β>1 and conjugate 1≤p,q≤∞, there are nonnegative constants C,c for the power-energy differential inequality at every time. The proof gives C=β(β−1)/2 and c=2(β−1)/β by Young's inequality followed by Hölder. These depend only on β, not on m,b or time. Both endpoint pairs are explicitly included.

## Comparison and verdict

Verdict: PASS

The note and all three current declarations faithfully express GPV Proposition 4.12, with explicit positive constants and both conjugate endpoint pairs. The source citation `GPV` is verified against `bibliography/mfgv10_nn.bib` and the local PDF. I compared `lean/PDEBase/FokkerPlanck/PowerIteration.lean:548`, line 604 and line 649 with the challenge targets at lines 107, 139 and 171 of `Challenges/PDEBase/FokkerPlanck/PowerIteration.lean`. Their signatures agree. The additional endpoint targets are recorded in `docs/SPEC_CHANGES.md`, 12 December 2026.

## Binder and hypothesis table

Each common row applies separately to each of the three declarations; the only binders absent at the endpoints are the real p,q and their three exponent hypotheses. No caller-supplied project structure is used.

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `T : ℝ` | standing |
| `β : ℝ` | source |
| `hT : 0 < T` | standing |
| `hβ : 1 < β` | source |
| finite-case `p : ℝ` | source |
| finite-case `q : ℝ` | source |
| `hp : 1 < p` | source |
| `hq : 1 < q` | source |
| `hpq : 1/p + 1/q = 1` | source |
| `m`, scalar density | source |
| `b`, Euclidean vector drift | standing |
| `hm`, joint C¹ regularity on the closed slab | ruled (plan.md section 14, concrete classical regularity generalization; proof below) |
| `hmx`, C² regularity of each spatial slice | ruled (plan.md section 14, concrete classical regularity generalization; proof below) |
| `hmx` time binder and interval membership | standing |
| `hm_per`, integer-periodicity of each spatial slice | standing |
| `hm_per` time binder and interval membership | standing |
| `hm_pos`, strict positivity | standing |
| `hm_pos` spatial binder `x` | standing |
| `hm_pos` time binder and interval membership | standing |
| `hb`, joint C¹ regularity of drift on the slab | ruled (plan.md section 14, concrete classical regularity generalization; proof below) |
| `hb_per`, drift periodicity | standing |
| `hb_per` time binder and interval membership | standing |
| `hpde`, m_t+div(bm)=Δm | source |
| `hpde` spatial binder `x` | source |
| `hpde` time binder and closed-interval membership | source |
| each coordinate summation index `i : Fin d` | typing |
| conclusion time binder `t : ℝ` | source |
| conclusion `t ∈ Icc 0 T` | source |
| `IsPeriodic` dimension and target type parameters | typing |
| `IsPeriodic` function parameter, instantiated with m or b | standing |
| expanded `IsPeriodic`: lattice vector `k : Fin d → ℤ` | standing |
| expanded `IsPeriodic`: spatial `x` and equality f(x+k)=f(x) | standing |
| `partialDeriv` dimension parameter | typing |
| `partialDeriv` index `i`, function `f` and evaluation point `x` | typing |
| `euclideanCell` dimension parameter | typing |
| expanded cell: x and every coordinate i satisfying 0<x_i≤1 | standing |

## Proof, definitions, and failure-mode checks

Independent proof sketch, also justifying the regularity generalization in the table: multiply the PDE by βm^{β−1}, differentiate the integral in time, and integrate the spatial terms by parts on the periodic cell. This needs joint C¹ regularity, spatial C² regularity, and strict positivity, not infinite smoothness or mass one. The result is

`F′ = β(β−1)∫m^{β−1} b·∇m − β(β−1)∫m^{β−2}|∇m|²`.

Young's inequality bounds the first integral by half the drift-square term and half the dissipation. Since |∇m^{β/2}|²=(β²/4)m^{β−2}|∇m|², the remaining coefficient is exactly 2(β−1)/β. Hölder yields the stated finite-exponent estimate. At (1,∞), bound m^β by its essential supremum; at (∞,1), bound |b|² instead. These arguments do not require the false identification (L∞)*=L¹. For d=0 the spatial terms disappear and the PDE says m_t=0, so the included zero-dimensional case is consistent.

Constants: β(β−1)/2 and 2(β−1)/β are both strictly positive for β>1 and depend only on β. No witness is chosen after m or b and no hidden coefficient absorbs their norms. Finite exponents and both endpoint pairs exhaust all conjugate exponents in [1,∞]. The note's cross-reference to the Power Identity supplies precisely the regularity and PDE assumptions; that note's Statement was checked too.

Definition bodies: PASS. `IsPeriodic` at `lean/AnalysisBase/Spec/Domains/Torus.lean:27` means invariance under every integer vector, `partialDeriv` at line 31 is fderiv applied to the coordinate unit vector, and `euclideanCell` at line 43 is exactly (0,1]^d. Carrier/type: PASS; b and gradients use the Euclidean norm, and m is real-valued. Representative independence: PASS; periodic lifts give the same torus integrals on any fundamental cell, with boundary sets null. Characterization: PASS; the periodicity predicate is the full lattice equality, not a one-way surrogate. Arbitrary choice: PASS; no `Classical.choose` or default representative controls the conclusion. No `SmoothPeriodic` structure is actually used in these signatures, despite the note's link to its explanatory note.

Vacuity: m=1,b=0 satisfies every assumption for T>0 and any β>1. More informatively, for d≥1 take m(x,t)=1+(1/2)e^{−4π²t}cos(2πx₁) and b=0. It is strictly positive on the time slab, has mass one, solves the heat equation and has nonzero dissipation. The differential inequality is a genuine negative upper bound in this example.

Junk values: positivity and spatial C² regularity make both powers and their gradients classical. On a compact fundamental cell they are bounded and integrable. Joint C¹ regularity allows differentiation under the integral, including one-sided derivatives at 0 and T. Since T>0, `Icc 0 T` has unique one-sided derivative there; `derivWithin` is not its fallback value. The endpoint `eLpNorm … ⊤` is finite for the continuous spatial functions. Consequently its `.toReal` is an actual essential supremum, not the conversion of infinity to zero. The denominators β,p,q are nonzero.

Readability: all assumptions translate directly into a positive periodic classical solution and conjugate exponents. Omitting mass normalization is legitimate: the proof uses no mass constraint and both sides are homogeneous of degree β in m. This preserves the full analytic content of Proposition 4.12. There is no compact-support boundary shortcut, unjustified vector-valued generality, or L¹ weak subsequence assertion.

Mechanical check: the read-only `disguised_theorems` detector from `tools/coherence.py`, applied to the existing export for all three targets, returns no warning. Their project closures contain only the theorem and `IsPeriodic`, `partialDeriv`, `euclideanCell` (plus an internal proved periodicity helper). `IsPeriodic` has genuine parameters, and no fixed proposition is assumed. No rebuild, audit-record command, or kernel replay was performed.

Validation: `mfg.py audit-form` accepts this comparison. No other system's comparison was read, no expected-verdict fixture was opened, and no audit record was written.
