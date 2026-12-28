# Fidelity audit: GU-Monotonicity-Assumption

Auditor: codex (OpenAI), 28 November 2026. Independent comparison; no other auditor's comparison read.

## Source premises recorded before opening the note or Lean

Source: `literature/papers/GomesUcer2026/arxiv-2606.28378/src/main.tex`, SHA-256 `22ae0be3fb4f3500aed25132af45ccd2bd0af6571927a2e857539dd50932231f`, cited by `gomesExistenceStructureFirstOrder2026`. Checked the registry pin and bibliography. The local unpinned main.tex differs only editorially in the relevant mathematics (checked by a full diff).

Standing setting (Problem 1 and section 2.1): finite T > 0; spatial flat unit torus of dimension d; Q = (0,T) × torus, with Lebesgue product measure. Functions are real valued unless a spatial vector is specified. H is measurable, continuous in (p,m) and differentiable in p with continuous p-gradient, for almost every (t,x), on p in R^d and m >= 0. Initial m0 is continuous nonnegative; terminal uT is C1. BV means L1 with finite distributional derivative; the paper additionally works with an absolutely continuous spatial derivative Du in L1. The time derivative splits uniquely into an L1 density and a singular signed measure. Boundary values of BV functions are interior traces, not arbitrary point values.

Assumption onH.monotone (lines 537–547): for almost every z, for ALL p1,p2 in R^d and m1,m2>=0, (-H(z,p1,m1)+H(z,p2,m2))(m1-m2)+(m1 DpH(z,p1,m1)-m2 DpH(z,p2,m2)) dot (p1-p2)>=0. The exceptional null set is independent of all four variables. No strictness, power growth, or positive lower density is included.

## Version and mechanical checks

Current exported fingerprint: `18e36ded43a2846e1c43ad7c9de8de049db1f9efd38fed56ecb5b13efdf240a4`. The dispatching tool owns the pre-audit fingerprint; this is an additional read-only snapshot, not a recorded audit. Read the production `Spec/Definitions.lean` and the current exported signatures, including the listed constructors and projections. No challenge is assigned to this definition.

`PYTHONDONTWRITEBYTECODE=1 python3 tools/mfg.py coherence` ran against an already-current export, without rebuilding or writing the ledger. It emitted no warning for this note and no argument-free Prop warning in these fourteen closures. Its two failures concern stale generated book editions; its five task warnings concern other notes (including GPSM15-Lemma-Parameters and GPSM15-Remark-Threshold), and it reports 388 unnoted upstream declarations globally. These are not mathematical evidence against this definition. No other comparison or seeded-test fixture was read.

## Binder and hypothesis inventory

The mk constructor takes the same parameters implicitly and exactly the proof/data fields shown. Nested growth fields are listed individually; repeated bound variables have one row per mathematical role.

| Binder or hypothesis | Classification | Source or interpretation |
|---|---|---|
| d : Nat | standing | Finite torus dimension; Point d is the finite real coordinate space. |
| T : R | standing | Source finite positive horizon, supplied through the surrounding problem setting. |
| H : SpaceTime d → Point d → R → R | source | Hamiltonian. |
| DpH : SpaceTime d → Point d → R → Point d | source | Momentum derivative; implicit where carried through hpow. |
| monotone | source | The complete Lasry–Lions inequality, the only field. |
| z : SpaceTime d | source | Almost every cylinder point before all momentum/mass variables. |
| p1 : Point d | source | Every first momentum vector. |
| m1 : R | source | Every first mass argument. |
| p2 : Point d | source | Every second momentum vector. |
| m2 : R | source | Every second mass argument. |
| 0 <= m1 | source | First density nonnegative, including zero. |
| 0 <= m2 | source | Second density nonnegative, including zero. |

## Comparison

The expression is (-H1+H2)(m1-m2)+(m1 DpH1-m2 DpH2) dot (p1-p2)>=0. It is exactly monotonicity of (m,p) ↦ (-H,m DpH) under the standard bilinear pairing. Scalar multiplication by m and dotProduct over Fin d reproduce the Euclidean pairing despite the coordinate carrier's sup norm; no norm occurs in this assumption.

The a.e. z quantifier encloses every p1,m1,p2,m2. Thus one null set works for all parameter values, as the source says. Both zero-density endpoints are included. The separate semi-strict condition has not been silently assumed, and no growth, convexity, or differentiability hypothesis has been hidden in this one-field bundle. Differentiability of H and the interpretation of the separately supplied DpH are in the surrounding ProblemSetting, just as they are in the source's common setting. As a standalone predicate the code tests the displayed inequality for any pair H,DpH; the note defines exactly that inequality.

## Definition checks

- Body: PASS; signs, order of differences, mass factors and universal parameter quantifiers are correct.
- Carrier/type: PASS; finite-dimensional scalar/vector functions with a Prop-valued condition and its exact one-field constructor.
- Representative independence: PASS for changes on a common space-time null set, uniformly in the pointwise parameters. Arbitrary product-a.e. changes in (p,m) are not the source representation and need not preserve values at mass zero.
- Characterization: PASS; unfolding gives precisely the monotone-map inequality, in both directions. No sufficient-only convexity special case is substituted.
- Arbitrary choice/junk values: PASS; no integrals, powers, division, fderiv or selected witnesses.

Non-vacuity: in d=1, H=p^2-m and DpH=2p give exactly (m1-m2)^2+(m1+m2)(p1-p2)^2>=0. H=DpH=0 also satisfies the non-strict condition, appropriately. Zero-dimensional momentum spaces reduce it to monotonicity of -H in m. T<=0 produces the openly empty-domain a.e. condition; actual paper applications require T>0. This is an assumption definition, not a theorem supplying uniqueness, constants, or witnesses. The known compact-support, vector completeness, scalar duality and L1 weak-subsequence traps are absent.

Verdict: PASS — exact Lasry–Lions inequality, including mass zero and the uniform-in-parameters null set.
