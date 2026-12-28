# AG-Normalization-Invariance — independent fidelity audit

## Premises and quantifiers reconstructed from the source

I read Ashrafyan and Gomes, *Quantifying and minimizing collision intensity in stationary
crowd flow*, `literature/papers/AshrafyanGomes2026/main_lipschitz_final.tex`
(`ashrafyanQuantifyingMinimizingCollision2026`). Line numbers below refer to that copy.

* Notation (362–417) fixes the plane, Lebesgue area, boundary arclength, $W^{1,1}$
  traces in boundary $L^1$, and finite vector Radon measures with Euclidean variation.
  Equal a.e. functions represent one Sobolev element. A density denotes its measure.
  In the dense problem (588–635, 726–757), $m=1$, $v=(\psi_y,-\psi_x)$, and on the
  usual simply connected Lipschitz domain a signed $L^1$ flux of integral zero
  has a boundary primitive fixed up to the chosen constant. Fix a lifting $b$ with
  that trace in $W^{1,1}$ with $Tb\in L^1$, where $T\psi=(2\psi_{xy},\psi_{xx}-\psi_{yy})$
  in distributions (698–710, 1111–1122).
* Lines 1035–1052 refer expressly to the prescribed-trace hypotheses of
  `prop:dense_coercivity` (944–982). Thus take any bounded **connected** open nonempty
  planar Lipschitz domain, any such finite-energy $b$ (no separate flux datum needed),
  and every $\psi\in W^{1,1}$ with $\psi-b\in W^{1,1}_0$ and $T\psi$ a finite vector
  measure, possibly singular.
* The zero-trace kernel $K_0$ and projection are fixed by 835–859 and 948–962.
  On any disk $B_R(a)$, $R>0$, set $q_0(x)=(|x-a|^2-R^2)/2$ and
  $P_0\psi=q_0\int_\Omega\psi q_0/\int_\Omega q_0^2$. Off disks $P_0=0$.
  For $\widehat\psi=\psi-P_0\psi$, `eq:dense_normalization_invariance` requires
  $\widehat\psi-b\in W^{1,1}_0$, **the same entire measure** $T\widehat\psi=T\psi$,
  and $P_0\widehat\psi=0$. On a nondisk normalization is the identity.
* For every $\psi\in\mathcal A$ (the integrable-density case, 745–757), also
  $\widehat\psi\in\mathcal A$ and $J[\widehat\psi]=J[\psi]$, where
  $J[\psi]=\pi^{-1}\int_\Omega |T\psi|$. The relaxed energy is
  $\pi^{-1}|T\psi|(\Omega)$ (1139–1168, 1263–1269). There is no free constant,
  choice of normalized competitor, minimizing assumption or sequence bound in 1035–1052.

## Source against note

Verdict: PASS

The disk restriction is explicit in the title, Statement and Fidelity section.
The note gives all three assertions of (4.16) on that domain and both class and
energy implications. Its link to `AG-Normalization-Invariance-Domains` points to
the separate general result, including the nondisk identity. I checked those
targets at `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean:601–623`
and the 20 December entry in `docs/SPEC_CHANGES.md`. This meets the restricted-case
rule of `plan.md` section 7. The disk statement alone should not be counted as
coverage of every domain.

**Citation correction.** The source SHA-256 agrees with
`paper_registry/AshrafyanGomes2026.toml`. The label and equation number are right,
but the note's reference to line 1056 and attribution of both consequences to a
remark are inaccurate. The display is at 1041–1047, the $\mathcal A$ consequence
at 1048–1050 and the nondisk sentence at 1051–1052. Line 1056 begins Remark 4.5's
orthogonality statement. Lines 1067–1069 mention trace and measure preservation.
The explicit $\mathcal B$ and relaxed energy assertions occur in Proposition 5.2,
lines 1263–1269, justified by (4.16) at 1283–1286. Taking a constant sequence in
$\mathcal B$ satisfies the required uniform bound and recovers the individual
claim under that proposition's data. The paper therefore contains both claims.
The mistaken locator also occurs in the energy theorem's docstring.

**Strength of the disk version.** The first statement drops both $Tb\in L^1$
and finiteness of $|T\psi|$. The note flags A3 and states the conclusion for all
test fields. Without finiteness that conclusion is distributional. With finiteness
it recovers equality as measures. In both theorems $b$ serves only to specify
a trace difference. Whenever that premise holds, $b=\psi-(\psi-b)$ is itself
Sobolev. No independent lifting or flux hypothesis is needed. The calculation
below verifies these stronger quantifiers, including both energy implications.

## Note against Lean

The two signatures in the challenge at lines 581–587 and 592–598 agree verbatim
through the statements with `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Normalization.lean:348–354,367–373`.
I checked the second declaration directly since the note's generated block prints
only the first. Short Lean filenames below refer to that solution directory.
The relevant definitions in challenge lines 92–204 agree with
`Spec/Definitions.lean:79–191`.

### `CrowdCollision.diskNormalization_invariance`

| Binder or hypothesis | Classification | Meaning |
|---|---|---|
| `c : ℝ × ℝ` specifying the disk domain | ruled (plan.md section 7, restricted statements, and docs/SPEC_CHANGES.md, 20 December 2026) | Every center, disk case of (4.16) |
| `{R : ℝ}` | source | Radius in (4.11) |
| `hR : 0 < R` | source | Open disk of positive radius |
| `{ψb : ℝ × ℝ → ℝ}` | source | Trace datum, no A3 required |
| `{ψ : ℝ × ℝ → ℝ}` | source | Arbitrary stream function |
| `hψ : MemW11 (euclDisk c R) ψ` | source | Sobolev regularity |
| `htr : MemW110 (euclDisk c R) (ψ − ψb)` | source | Original prescribed trace |
| `p` in `htr` | typing | Evaluation of the difference |
| `p` in the normalized trace conclusion | typing | Evaluation of $(\psi-P_0\psi)-b$ |
| `∀ Φ₁` | source | First component of a vector test, lines 1113–1122 |
| `∀ Φ₂` | source | Independent second component |
| `IsTestFn (euclDisk c R) Φ₁` | source | First smooth interior test |
| `IsTestFn (euclDisk c R) Φ₂` | source | Second smooth interior test |
| `p` in the normalized pairing | typing | Evaluation of the residual |
| `p` in the argument of the final `diskProj` | typing | Same residual |

### `CrowdCollision.diskNormalization_energy`

The implications are separate. Membership in either class suffices for its own
conclusion. The indented mathematical content of each membership predicate is
listed separately here. Neither target uses a project structure or bundle.
In particular `DenseAssumptions` and its simple connectivity and lifting fields
are absent.

| Binder or hypothesis | Classification | Meaning |
|---|---|---|
| `c : ℝ × ℝ` specifying the disk domain | ruled (plan.md section 7, restricted statements, and docs/SPEC_CHANGES.md, 20 December 2026) | Every center, disk case |
| `{R : ℝ}` | source | Arbitrary radius |
| `hR : 0 < R` | source | Positive radius |
| `{ψb : ℝ × ℝ → ℝ}` | source | Fixed in the input and output classes |
| `{ψ : ℝ × ℝ → ℝ}` | source | Arbitrary competitor |
| `ψ ∈ classA (euclDisk c R) ψb` | source | First implication, lines 1048–1050 |
| A. `MemW11 Ω ψ` | source | Sobolev regularity, line 750 |
| A. `∃ g₁` | source | First density component |
| A. `∃ g₂` | source | Second density component |
| A. `HasTD2Density Ω ψ g₁ g₂` | source | Integrable distributional density |
| A. `MemW110 Ω (ψ − ψb)` | source | Trace in (4.7) |
| A. `p` in the output class | typing | Evaluation of the normalized function |
| A. `p` in `energyA` | typing | Evaluation of the same function |
| `ψ ∈ classB (euclDisk c R) ψb` | source | Second implication, lines 1126–1133 and 1263–1269 |
| B. `MemW11 Ω ψ` | source | Sobolev regularity in $\mathcal X_T$ |
| B. `TD2Variation Ω ψ < ⊤` | source | Finite vector measure, including singular parts |
| B. `MemW110 Ω (ψ − ψb)` | source | Same trace in the relaxed class |
| B. `p` in the output class | typing | Evaluation of the normalized function |
| B. `p` in `energyB` | typing | Evaluation of the same function |
| Both targets, zero trace via `MemW110` closure | ruled (owner decision, `examples/AshrafyanGomes2026/CONVENTIONS.md`, 29 November 2026) | Equivalent on a disk |

### Definitions, representatives and independent check

1. **Geometry and projection.** `euclDisk` uses the strict squared Euclidean
   inequality even though the ambient product has the maximum norm. Product
   volume is planar area. `diskGenerator` has exactly the sign and factor $1/2$
   in (4.11). For $D=B_R(c)$, $|q_0|\le R^2/2$ on $D$ and
   $\int_D q_0^2=(2\pi/4)\int_0^R(r^2-R^2)^2r\,dr=\pi R^6/12>0$.
   Thus for every integrable $\psi$ the ratio $a=\int_D\psi q_0/\int_D q_0^2$
   is genuine and invariant under a.e. changes and changes outside $D$.
   See `Normalization.lean:187–223`. The unique output is $a q_0$.
   There is no existential choice of correction or adjustable constant.
2. **Trace and derivative.** `MemW11` requires an integrable function and two
   integrable weak derivatives tested by integration by parts. `MemW110` uses
   convergence of test functions and both derivatives in $L^1$. Passing to the
   limit gives the weak derivative identities. The component sum norm gives
   the same closure as the Euclidean gradient norm. On the smooth disk this
   closure is exactly the zero-trace space (source 394–395, despite the old
   line 199 in the definition comment). The polynomial $q_0$ vanishes on the
   boundary (`KernelDisk.lean:297`), has mixed derivative zero and equal pure
   second derivatives. Subtracting $a q_0$ keeps $\widehat\psi$ Sobolev and
   $\widehat\psi-b$ zero-trace, and changes no distributional pairing.
   Further $\int_D\widehat\psi q_0=\int_D\psi q_0-a\int_Dq_0^2=0$.
   Hence the second projection is the zero polynomial on the **whole plane**,
   as required by Lean's function equality. This conclusion is independent
   of the representative even though the residual itself is only canonical a.e.
3. **Test space and measure.** `IsTestFn` requires `ContDiff ℝ ∞`, compact
   support and `tsupport φ ⊆ Ω`. Zero extension gives all interior tests.
   Only smooth functions and their smooth derivatives enter `fderiv`. The
   derivatives are bounded and compactly supported, and the stream functions
   are integrable. The signed combination in `TD2Pairing` is exactly
   $2\partial_{xy}\Phi_1+(\partial_{xx}-\partial_{yy})\Phi_2$.
   Independent tests determine both components, so no direction or singular
   part can disappear. The supremum in `TD2Variation` uses the Euclidean
   unit bound. Tests are closed under negation, making truncation of negative
   pairings harmless. Uniform density in $C_0$ and Riesz identify finite
   variation with a unique finite vector measure of that mass
   (`RelaxedEnergy.lean:34–43`). Equal pairings therefore preserve all of
   $\mathcal B$ and its $\pi^{-1}$-scaled variation. The extended-real
   `energyB` stays finite on both sides.
4. **Dense energy and choice.** In $\mathcal A$ the same two integrable
   components representing $T\psi$ also represent $T\widehat\psi$.
   Testing each component of the difference separately forces any two such
   densities to coincide a.e. Thus `energyA` never uses its `else 0` branch
   under the implication, and `Classical.choose` cannot affect the integral
   (`Normalization.lean:125–160`). The Euclidean length is bounded by the
   sum of component moduli, and $\pi>0$. No nonintegrable integral, junk
   derivative or division by zero supplies an equality.

### Nonvacuity, readability and strength

Take the unit disk centered at zero with $b=xy$ and $\psi=xy+q_0$.
Reflection gives $\int_D xy q_0=0$, so normalization removes exactly $q_0$.
Both functions have density $(2,0)$ and both energies equal $2$. This exercises
nonzero projection, nonzero trace and positive energy together. Lean supplies
the generator trace above and the $xy$ example via `DiskSaddle.lean:131`
with $\kappa=1,t=0,R=1$. For a genuinely singular example, take $b=0$ and
$\psi=\eta|x|$ for a smooth interior cutoff equal to one near zero. The
second component has a line measure there, so the relaxed implication applies
independently of the dense one.

The two declarations retain the same lifting and the exact energies and
preserve the entire distribution. The stronger first conclusion needs no
measure bound. There are no unspecified constants, compactness assertions,
$L^\infty$ duality assumptions or inferences from boundedness in $L^1$.
All vector targets are explicitly two-dimensional. The pointwise formulas
are readable as the disk projection, trace difference and test identities.

`mfg.py coherence` reported 1,853 notes, zero problems and no warnings,
including none about nullary propositions. Its project-wide count of 452
upstream declarations without notes is informational.
