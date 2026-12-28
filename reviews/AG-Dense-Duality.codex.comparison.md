# Proposition 5.7 · Duality and optimality

## Premises and quantifiers from the source

I checked `ashrafyanQuantifyingMinimizingCollision2026` in
`bibliography/mfgv10_nn.bib:16356–16363` against
`literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`.
The file has the SHA-256 recorded in `paper_registry/AshrafyanGomes2026.toml`
(`c493b0e2e0f7fea4b3a20808b763f4057cdd44aeb08636cffef443bddb5fecf2`).
Unqualified line references below are to the TeX file.

In the dense planar problem the density is one and the velocity is
$D^\perp u=(u_y,-u_x)$. Write $T u=(2u_{xy},u_{xx}-u_{yy})$ distributionally.
Both classes consist of $W^{1,1}(\Omega)$ streams differing from the fixed
lifting by a zero-trace function. In $A$, $Tu$ has an integrable vector
density and $J$ is its integrated Euclidean norm divided by $\pi$. In $B$,
$Tu$ is a finite vector Radon measure and $\mathcal J$ is its total
variation on the open domain divided by $\pi$. Equalities of Sobolev
functions are a.e. and traces are in boundary $L^1$ (362–404, 588–609,
698–711, 745–762, 1102–1169).

Fix any bounded simply connected Lipschitz domain in the plane. Assume
signed arclength-integrable boundary flux of integral zero. Fix a
$W^{1,1}$ boundary primitive with this weak tangential derivative, including
its additive constant. Fix any $W^{1,1}$ lifting $b$ with this trace and
$Tb$ in $L^1$ (Assumptions 2 and 3, 611–635 and 726–740). The nonsmooth
flux condition means precisely the prescribed trace.

The variations are all $h$ in $W^{1,1}_0$ with integrable $Th$. A dual
field is an essentially bounded planar field of norm at most one a.e.
annihilating $Th$ in the integral pairing for **every** variation.
The attained minimum on $B$ equals the infimum on $A$ and the attained
maximum of $\int Z\cdot Tb$ divided by $\pi$. For each $u$ in $A$,
minimality is equivalent to existence of a dual field with
$Z\cdot Tu=\lvert Tu\rvert$ a.e. Furthermore **every** maximizing field
satisfies this equality for **every** minimizing $u$ in $A$. No existence
of such a primal $u$ is assumed or asserted (1801–1845, 1897–1935).

Verdict: PASS

The same feasible witness attains the maximum against every competitor.
Other maximizing fields are allowed. The certificate is an equivalence, and the last conjunct
independently quantifies over all maximizing fields and minimizing streams.

## Source against note

`vault/Papers/AshrafyanGomes2026/AG-Dense-Duality.md:13–38` correctly
identifies `prop:dense_duality` (1821–1924) and `eq:weak_EL_certificate`
(1833–1841). Its item 2 reuses $g_1,g_2$ for the candidate's density.
These are fresh variables, as the Fidelity section confirms. Calling
the result independent of A2–A3 means that the full assumptions on the
domain, flux and lifting are dropped. The finite-energy part of A3
**is retained** in $b\in A(b)$ and in the explicit density. The formula
is meaningful for any such lifting. No arbitrary flux has to be realized.

The paper's first equality uses Theorem 5.6 (1893–1895). I checked
`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:447–451,469–476`.
For the same data `relaxation_identity_min` equates the two infima.
`relaxed_existence` gives a member of $B$ realizing its infimum under
the original assumptions. These results recover the full chain without
making the existence of an $A$-minimizer a premise. The separately used
`DenseAssumptions` at 238–244 has the following fields.

| Binder or hypothesis | Classification |
| --- | --- |
| Existence theorem only, `isOpen` | standing |
| `bounded` | source |
| `connected` | standing |
| `simplyConnected` | source |
| `lipschitz` | source |
| `lifting`, namely $b\in A(b)$ | source |

## Note against Lean

`CrowdCollision.dense_duality_optimality` at
`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Headline.lean:131–150`
has the same signature as `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:485–502`.
The three conclusions correspond to the three items of the Statement.
The combined target is recorded in `docs/SPEC_CHANGES.md:1688–1703`.
Numbers in the table distinguish the scopes of repeated binders.

| Binder or hypothesis | Classification |
| --- | --- |
| `Ω : Set (ℝ × ℝ)` | source |
| `hΩ : IsOpen Ω` as the only domain requirement | ruled (`docs/SPEC_CHANGES.md:771–786`, plan.md section 14) |
| `ψb` as lifting data without separate boundary parameters | ruled (`docs/SPEC_CHANGES.md:771–786`) |
| `hψb : ψb ∈ classA Ω ψb` | source |
| `gb₁`, first component of $Tb$ | source |
| `gb₂`, second component of $Tb$ | source |
| `hgb : HasTD2Density Ω ψb gb₁ gb₂` | source |
| 1. Existential `Z₁` | source |
| 1. Existential `Z₂` | source |
| 1. `IsDualField Ω Z₁ Z₂` | source |
| 1. Every competitor `W₁` | source |
| 1. Every competitor `W₂` | source |
| 1. `IsDualField Ω W₁ W₂` | source |
| 1. Integration point $p$ for the competitor pairing | standing |
| 1. Integration point $p$ for the maximizing pairing | standing |
| 1. Infimum index `ψ` | source |
| 1. `ψ ∈ classA Ω ψb` | source |
| 1. Integration point $p$ for the attained value | standing |
| 2. Arbitrary `ψ` | source |
| 2. `ψ ∈ classA Ω ψb` | source |
| 2. Candidate density `g₁` | source |
| 2. Candidate density `g₂` | source |
| 2. `HasTD2Density Ω ψ g₁ g₂` | source |
| 2. Every comparison stream `χ` | source |
| 2. `χ ∈ classA Ω ψb` | source |
| 2. Existential certificate `Z₁` | source |
| 2. Existential certificate `Z₂` | source |
| 2. `IsDualField Ω Z₁ Z₂` | source |
| 2. Almost every $p$ for restricted volume | source |
| 3. Every `Z₁` | source |
| 3. Every `Z₂` | source |
| 3. `IsDualField Ω Z₁ Z₂` | source |
| 3. Maximality for the lifting objective | source |
| 3. Every competitor `W₁` | source |
| 3. Every competitor `W₂` | source |
| 3. `IsDualField Ω W₁ W₂` | source |
| 3. Integration point $p$ for $W$ | standing |
| 3. Integration point $p$ for $Z$ | standing |
| 3. Every `ψ` | source |
| 3. `ψ ∈ classA Ω ψb` | source |
| 3. Minimality of $J(\psi)$ among all admissible streams | source |
| 3. Every comparison stream `χ` | source |
| 3. `χ ∈ classA Ω ψb` | source |
| 3. Every candidate density component `g₁` | source |
| 3. Every candidate density component `g₂` | source |
| 3. `HasTD2Density Ω ψ g₁ g₂` | source |
| 3. Almost every $p$ for restricted volume | source |

### Dual feasibility

The same predicate applies to every field in all three parts
(`examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:303–313`, `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:370–379`).

| Binder or hypothesis | Classification |
| --- | --- |
| `IsDualField` requires a.e. strong measurability of component one | standing |
| A.e. strong measurability of component two | standing |
| Almost every $p$ in $\Omega$ for the bound | source |
| $Z_1(p)^2+Z_2(p)^2\le 1$ | source |
| Every variation $h$ | source |
| $h$ belongs to `admissibleVariations Ω` | source |
| `MemW110 Ω h` | source |
| Existence of a first component of $Th$ | source |
| Existence of a second component of $Th$ | source |
| They give an $L^1$ density of $Th$ | source |
| Every representative `g₁` for testing the variation | source |
| Every representative `g₂` for testing the variation | source |
| `HasTD2Density Ω h g₁ g₂` | source |
| Integration point $p$ in the annihilator condition | standing |
| Integral of $Z\cdot Th$ vanishes | source |

Measurability and the joint squared bound give precisely the Euclidean
$L^\infty$ unit ball. Annihilation is imposed on the whole variation
space. Any two densities agree a.e., so universal testing imposes no
representative restriction. Every pairing is integrable by domination by
the integrable Euclidean length (`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Duality.lean:44–63`). The objective
is unchanged when the lifting changes by a member of $V_0$, since
the field annihilates its derivative (lines 72–87 of that file).

## Generality, dependencies and nonvacuity

On any planar open set with the supplied lifting, $A=b+V_0$. Let $M$
be the $L^1$ closure of the linear image $T V_0$. The infimum multiplied
by $\pi$ is the quotient norm of $Tb+M$. Hahn–Banach supplies a norming
functional annihilating $M$ for a nonzero coset. For the zero coset use
the zero field. Restricted planar volume is sigma-finite, and the range
is finite-dimensional Euclidean, so $(L^1)^*=L^\infty$ represents this
functional. This argument neither reverses that duality nor uses weak
compactness of bounded $L^1$ sets. It justifies the wider domain of use.

The zero field is always feasible. Thus the real maximum is nonnegative,
and `ofReal` cannot hide a negative optimum. $b$ itself bounds the primal
infimum above by a finite number. For each feasible pair the gap times
$\pi$ is the integral of $\lVert T\psi\rVert-Z\cdot T\psi\ge0$. Vanishing
of its integral gives equality a.e., including where both sides are zero.
Conversely a saturating field gives the lower bound against all competitors.
There is no division by a vanishing density or unit-length demand there.

The first field may depend on the fixed data and their representative,
never on a later competitor. The certificate may also depend on $\psi$
and its density. The last assertion allows a separate null set per pair.
No adjustable constant occurs. On the unit square $b=0$, zero density
and $Z=0$ realize all clauses. Taking $b=xy$, $Tb=(2,0)$ and $Z=(1,0)$
gives the positive value $2/\pi$ by the square calibration (2433–2456).
The note's division into three assertions makes the nested implications
readable. `mfg.py coherence` gave no warning for this note and no fixed
proposition occurs as an assumption.

## Admissibility and distributional tests

The table expands the predicates once, including conditions shared
across occurrences. There is no project structure parameter in this target.

| Binder or hypothesis | Classification |
| --- | --- |
| `classA` requires `MemW11 Ω u` | source |
| `classA` requires a first density component | source |
| `classA` requires a second density component | source |
| The pair must satisfy `HasTD2Density` for $Tu$ | source |
| `classA` requires `MemW110 Ω (u − b)` | source |
| `MemW11` requires $u$ integrable on $\Omega$ | standing |
| First weak derivative $v_1$ | standing |
| Second weak derivative $v_2$ | standing |
| Integrability of $v_1$ | standing |
| Integrability of $v_2$ | standing |
| `HasWeakGrad` tests every scalar $\phi$ | standing |
| `IsTestFn Ω φ` for the gradient test | standing |
| Weak integration by parts in $x$ | standing |
| Weak integration by parts in $y$ | standing |
| `IsTestFn` requires smoothness | source |
| Compact support | source |
| `tsupport φ ⊆ Ω` | source |
| `MemW110` uses the closure of interior test functions | ruled (owner decision, `examples/AshrafyanGomes2026/CONVENTIONS.md:6–8`, 29 November 2026) |
| The function in `MemW110` is integrable | standing |
| First limiting derivative | standing |
| Second limiting derivative | standing |
| Integrability of the first limiting derivative | standing |
| Integrability of the second limiting derivative | standing |
| Approximating sequence $\phi_n$ | ruled (same owner decision in `examples/AshrafyanGomes2026/CONVENTIONS.md:6–8`) |
| Every index $n\in\mathbb N$ | typing |
| `IsTestFn Ω (φ n)` for each $n$ | ruled (same owner decision in `examples/AshrafyanGomes2026/CONVENTIONS.md:6–8`) |
| Joint $L^1$ convergence of values and both derivatives | ruled (same owner decision in `examples/AshrafyanGomes2026/CONVENTIONS.md:6–8`) |
| `HasTD2Density` requires integrability of the first component | source |
| Integrability of the second component | source |
| Every first test component $\Phi_1$ | source |
| Every second test component $\Phi_2$ | source |
| `IsTestFn Ω Φ₁` | source |
| `IsTestFn Ω Φ₂` | source |
| Distributional pairing equals the integral against the density | source |
| Density pair $g$ in the existence test of `energyA` | source |
| Proof of density existence for the chosen branch of `energyA` | typing |
| $p$ in the integrals ranges over $\Omega$ with planar volume | standing |

**Body and carrier.** The definitions in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:84–124,153–173`
match `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Spec/Definitions.lean:79–121,151–170` in the paper package.
They test against smooth functions with compact support **inside** the open
set. The two integrations by parts for $T$ give exactly the positive
mixed term with factor two and the difference of the pure derivatives.
Taking limits in the first-order test identities recovers the weak
gradient in `MemW110`. This closure agrees with zero trace on the paper's
Lipschitz domains (TeX 394–395).

**Representatives and choice.** All Sobolev and density tests are local
to $\Omega$ and unchanged by a.e. modification. Test derivatives are
bounded on compact support. Smoothness excludes the fallback value of
`fderiv`. Integrability of the streams and densities makes the products
in the tests integrable. Distributional
uniqueness fixes the density a.e. (`examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/DualityDensity.lean:104–127`).
Thus `Classical.choose` in `energyA` gives the same integral for every
witness. Membership in $A$ excludes the fallback zero. The Euclidean
length is integrable by the sum of absolute components and $\pi>0$.

I checked this comparison with `mfg.py audit-form`.
