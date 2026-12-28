# Fidelity comparison: Mean-Quadratic-Coupling-Lasry-Lions-Identity

Auditor: codex. Source premises recorded before opening Lean or challenge; no other comparison consulted.

## Source reconstruction (premises first)

GPV, literature/books/GomesPimentelVoskanyan2016.pdf, §1.1.5, p.13, equation (1.22), defines the pairing ∫[F(x,m₁)−F(x,m₂)](m₁−m₂) dx for probability distributions. Bardi's cited article is absent from literature/; checked the published PDF at https://www.aimspress.com/aimspress-data/nhm/2012/2/PDF/1556-1801_2012_2_243.pdf. Its model is one-dimensional with quadratic state/distribution terms; it provides context rather than this exact multidimensional identity. For the intended empirical-mean coupling F(x,m)=κ|x−a(m)|²/2, a(m)=∫xm, independent expansion gives F₁−F₂=−κ x·(a₁−a₂)+κ(|a₁|²−|a₂|²)/2. Unit masses cancel the constant and first moments give pairing =−κ|a₁−a₂|². Thus the needed data are real κ, two integrable real functions with unit integrals and absolutely integrable first moments; positivity and second moments are unnecessary for this algebraic identity. This source extension needs an explicit justification, not a claim that the papers state it verbatim.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| d : ℕ | ruled | plan.md section 14: concrete Euclidean dimensions; coordinate-independent expansion below. |
| κ : ℝ | source | Signed quadratic-coupling coefficient, with no sign needed for the identity. |
| m₁ : Rᵈ → ℝ | ruled | plan.md section 14: integrable signed extension of the probability-density pairing, justified below. |
| m₂ : Rᵈ → ℝ | ruled | plan.md section 14: same signed extension. |
| hm₁ : Integrable m₁ | ruled | plan.md section 14: genuine mass for the signed extension. |
| hm₂ : Integrable m₂ | ruled | plan.md section 14: genuine mass for the signed extension. |
| h1₁ : ∫m₁=1 | source | Unit mass. |
| h1₂ : ∫m₂=1 | source | Unit mass. |
| hxm₁ : Integrable (fun x => m₁ x • x) | ruled | plan.md section 14: minimal first-moment integrability replacing the source's smooth Gaussian setting. |
| hxm₂ : Integrable (fun x => m₂ x • x) | ruled | plan.md section 14: same first-moment requirement. |
| bar_m₁ := ∫m₁(x)x dx | source | Empirical mean, a let-binding rather than an extra premise. |
| bar_m₂ := ∫m₂(x)x dx | source | Second empirical mean. |
| x in moments and pairing integrals | typing | Bound integration variable. |

No project-defined structure or hidden field occurs in the signature.

## Source → note → Lean

Read `lean/MFG/LinearQuadratic/StationaryIsotropic.lean:603` and challenge line 119; the signatures agree. Both explicitly assert integrability of the difference product before its exact identity. The note agrees with both and properly allows signed unit-integral functions.

Citation precision: GPV (local PDF) supplies the pairing, not this exact identity. Bardi's published paper explicitly mentions the empirical-mean squared-displacement coupling in §6, printed p.259, with its relation to equation (30) on p.260; this is a more direct citation than the note's §§2–3, pp.246–250. The published PDF was checked at [Bardi (2012)](https://www.aimspress.com/aimspress-data/nhm/2012/2/PDF/1556-1801_2012_2_243.pdf); no local copy is present. The target is an algebraic consequence for that coupling, not a restatement of Bardi's equilibrium existence or uniqueness theorem. The note expressly identifies the broader signed/d-dimensional formulation, so the source is not being silently credited with that exact statement.

Independent proof supporting the section-14 generalizations: set a=bar_m₁−bar_m₂. Pointwise cancellation gives the pairing integrand as
−κ⟨a,m₁(x)x−m₂(x)x⟩ + κ(‖bar_m₁‖²−‖bar_m₂‖²)(m₁(x)−m₂(x))/2.
The first term is an integrable continuous linear functional of the difference of the first-moment integrands, and the second is a constant multiple of an L¹ function. Integrating the second gives zero by unit masses; integrating the first gives −κ⟨a,a⟩. This works for signed functions in every finite Euclidean dimension. It requires no PDE, Gaussian hypothesis, second moments, or positivity. It supplies the identified use in checking Lasry–Lions signs for the concrete isotropic model.

## Vacuity, junk values, witnesses and scope

The two mass integrals and two first moments have explicit integrability hypotheses. The conclusion establishes integrability of the pairing itself, excluding a default-zero integral. Individual quadratic terms times densities may fail to be integrable without second moments, but they are subtracted pointwise before integration; the displayed expansion proves the cancellation is valid. The only division is by 2, never a parameter. There are no derivatives or arbitrary choices. EuclideanSpace carries the Hilbert norm needed for the expansion.

There are no free constants or existential witnesses in the conclusion; both means are fixed integrals of the corresponding inputs. Translated compactly supported probability densities give distinct means and a nonzero pairing when κ≠0; m₁=m₂ or κ=0 gives the correct zero. At d=0 both means are zero and the identity is valid. The sign is negative κ, and equality for distinct densities with equal means is allowed: this identity does not imply strict Lasry–Lions monotonicity or uniqueness of densities from their means. No claim about L∞ duality, L¹ weak subsequences, or test-function support is made.

Verdict: PASS — the exact integrable identity is faithful to the stated coupling, with a direct proof of the signed and multidimensional extensions. The Bardi locator can be made more precise without changing the mathematics.

## Mechanical warnings and audit limits

Ran `python3 tools/mfg.py coherence` without `--write`. It emitted no warning for this target or an argument-free project `Prop` in its statement closure. Its two failures were the pre-existing generated book and ledger being out of date; five open-task warnings concerned other notes. No audit/approval command or writing Git command was run. This is a fidelity review of the source, current Lean text and challenge where present, not a new kernel replay. No other system's comparison was read.
