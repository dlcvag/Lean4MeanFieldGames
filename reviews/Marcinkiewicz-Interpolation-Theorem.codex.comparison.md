# Fidelity comparison: Marcinkiewicz Interpolation Theorem

Auditor: codex (OpenAI), 2026-12-04. Scope: the three named targets and
`Challenges.AnalysisBase.Lp.MarcinkiewiczFull`.

## Source premises and quantifiers (recorded before opening Lean or challenge)

Source: `literature/books/foundations/Folland1999.pdf`, second edition,
§6.4 pp. 197–199 and §6.5 pp. 202–205, especially Theorem 6.28;
PDF pages 216 and 218 visually checked for the theorem and constants.
The bibliography entry `FollandRealAnalysis` agrees with this edition.
The text extraction in `Folland1999.txt` was also consulted. Process caveat:
the note's opening 65 lines were inadvertently displayed before this written
reconstruction; neither Lean nor challenge had been opened. Thus the requested
source-before-note writing order was not fully met. This reconstruction is based
on the source itself, not the note's binder classifications.

Universally quantify two arbitrary measure spaces (X,M,μ), (Y,N,ν).
There is no finiteness, σ-finiteness, probability, or geometric assumption.
Scalar measurable functions are complex-valued, with the real case included;
Lp has the usual almost-everywhere convention. For positive finite r,
λ_f(a)=μ{|f|>a}, [f]_r=sup_{a>0} a λ_f(a)^(1/r).
Weak type (r,∞) means strong type (r,∞), not the finite-exponent tail formula.

Choose p₀,p₁,q₀,q₁ in [1,∞], with p₀≤q₀, p₁≤q₁, q₀≠q₁.
Neither p₀<p₁ nor p₀≠p₁ is assumed. For each 0<t<1 define
1/p=(1−t)/p₀+t/p₁ and 1/q=(1−t)/q₀+t/q₁, taking 1/∞=0.
T is defined on D=Lp₀(μ)+Lp₁(μ), maps to measurable functions on Y,
and is sublinear: |T(f+g)|≤|Tf|+|Tg| for every f,g∈D, and
|T(cf)|=c|Tf| for every f∈D and every real c>0.
Choose C₀,C₁>0 so that for every j=0,1 and every f∈Lpⱼ,
[Tf]_qⱼ≤Cⱼ||f||_pⱼ, with the infinity convention just stated.

Conclusion: for every f∈Lp, Tf∈Lq and ||Tf||_q≤B||f||_p.
The bound depends only on endpoint exponents/constants and the interpolation
position, never on f, T, the spaces, or the measures. As p tends to a finite
endpoint pⱼ, B|p−pⱼ| remains bounded; at an infinite endpoint B remains
bounded. When p₀=p₁ the source explicitly delegates the strong bound to
Exercise 42; interpolation position is still required to specify q, and the
finite-endpoint product is identically zero.

For distinct input exponents and finite output endpoints the proof on p. 205
prints B=2(q Σⱼ Cⱼ^qⱼ (pⱼ/p)^(qⱼ/pⱼ)/|q−qⱼ|)^(1/q).
Equal input exponents were excluded at the beginning of that proof, so use of
this formula in that case needs independent justification.
Case I, p₁=q₁=∞, prints
B=2(q C₀^q₀ C₁^(q−q₀) (p₀/p)^(q₀/p₀)/(q−q₀))^(1/q).
Cases II and III include an infinite output exponent with finite corresponding
input exponent; they are not omitted from the theorem. Endpoint t=0,1 strong
bounds are not claimed, since weak type alone does not imply strong type.

## Verdict and comparison

Verdict: PASS

All three mathematical contracts faithfully express the claimed interpolation
results. There is no excess hypothesis, omitted source case, circular hypothesis,
or junk-value counterexample. This is a statement audit, not proof certification:
the three declarations occur only in
`Challenges/AnalysisBase/Lp/MarcinkiewiczFull.lean`, at lines 36, 75 and 111,
with `sorry`. The associated JSON names the future solution module
`AnalysisBase.Lp.MarcinkiewiczFull`; that production module is absent. The note
correctly labels the result queued/stated. There is therefore no second production
signature to compare and no checked proof to claim.

The source and note agree on arbitrary measure spaces, the complete exponent
range, the domain sum, both parts of sublinearity, weak-type conventions and
strong-type conclusion. The note explicitly explains its representative
formulation, t-indexing, equal-input case, and omission of homogeneity in Case I.
The Lean challenge expresses exactly that note. In particular its first target
includes p₀=p₁, either ordering of input and output endpoints, and all three
infinite-output cases. Neither σ-finiteness nor pre-existing strong Lq control
of T is smuggled into a premise.

The printed source's phrase “depends only on ... p” is ambiguous when p₀=p₁:
p is then constant while q varies. The note explicitly uses t, equivalently q
since q₀≠q₁, to resolve this degenerate parametrization. Exercise 42 and the
source's definition of interpolated q require that interpretation. For unequal
p endpoints, t and p determine one another, so there is no change of dependence.
This is a disclosed clarification, not permission for B to depend on T or f.

## Binder inventory

The following tables enumerate the outer and nested mathematical binders for
each target separately. Names assigned to anonymous arrows in the first target
are descriptive names, not extra premises. Bound variables in tail sets,
suprema, a.e. assertions, and endpoint conclusions are included. Universe
levels and the standard typeclass dictionaries are listed explicitly. No
project-defined structure, bundle, predicate, or definition occurs: the sole
import is Mathlib. Thus there are no hidden project structure fields to expand.
Upstream norm and measurability definitions are checked separately below.

### marcinkiewicz_interpolation_theorem

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| Universe levels of 𝕜, X, Y | typing | No cardinality restriction. |
| 𝕜 : Type* | standing | Scalar carrier. |
| [RCLike 𝕜] | standing | Real or complex scalar analysis; no arbitrary Banach-valued claim. |
| X : Type* | source | Input measure-space carrier. |
| Y : Type* | source | Output measure-space carrier. |
| [MeasurableSpace X] | source | Input σ-algebra M. |
| [MeasurableSpace Y] | source | Output σ-algebra N. |
| μ : Measure X | source | Arbitrary input measure. |
| ν : Measure Y | source | Arbitrary output measure. |
| p₀ : ℝ≥0∞ | source | Endpoint exponent; infinity is included. |
| p₁ : ℝ≥0∞ | source | Endpoint exponent; infinity is included. |
| q₀ : ℝ≥0∞ | source | Endpoint exponent; infinity is included. |
| q₁ : ℝ≥0∞ | source | Endpoint exponent; infinity is included. |
| hp₀ : 1 ≤ p₀ | source | Lower input range. |
| hpq₀ : p₀ ≤ q₀ | source | First exponent restriction. |
| hp₁ : 1 ≤ p₁ | source | Second input range. |
| hpq₁ : p₁ ≤ q₁ | source | Second exponent restriction. |
| hq₀₁ : q₀ ≠ q₁ | source | Distinct output endpoints. |
| C0 : ℝ≥0 | source | Finite endpoint constant C0. |
| hC0 : 0 < C0 | source | Positive weak/strong-type constant as on p. 202. |
| C1 : ℝ≥0 | source | Finite endpoint constant C1. |
| hC1 : 0 < C1 | source | Positive weak/strong-type constant as on p. 202. |
| t : ℝ | source | Interpolation parameter. |
| ht : t ∈ Ioo 0 1 | source | Strict interpolation interval. |
| p : ℝ≥0∞ | source | Interpolated input exponent. |
| q : ℝ≥0∞ | source | Interpolated output exponent. |
| hp : reciprocal equation for p | source | Source equation, with the infinite summand omitted in Case I. |
| hq : reciprocal equation for q | source | Source equation, with the infinite summand omitted in Case I. |
| T : (X → 𝕜) → (Y → 𝕜) | typing | Total extension of an operator on D; all assumptions and tested inputs are confined to D. |
| hT_meas | source | Measurable output for every member of D, using a.e. representatives. |
| hT_meas / f₀ : X → 𝕜 | source | Arbitrary domain summand. |
| hT_meas / MemLp f₀ p₀ μ | source | Summand belongs to the indicated endpoint space. |
| hT_meas / f₁ : X → 𝕜 | source | Arbitrary domain summand. |
| hT_meas / MemLp f₁ p₁ μ | source | Summand belongs to the indicated endpoint space. |
| hT_add | source | Source subadditivity on D, a.e. on Y. |
| hT_add / f₀ : X → 𝕜 | source | Arbitrary summand in one of the two domain inputs. |
| hT_add / MemLp f₀ p₀ μ | source | Endpoint membership for this summand. |
| hT_add / f₁ : X → 𝕜 | source | Arbitrary summand in one of the two domain inputs. |
| hT_add / MemLp f₁ p₁ μ | source | Endpoint membership for this summand. |
| hT_add / g₀ : X → 𝕜 | source | Arbitrary summand in one of the two domain inputs. |
| hT_add / MemLp g₀ p₀ μ | source | Endpoint membership for this summand. |
| hT_add / g₁ : X → 𝕜 | source | Arbitrary summand in one of the two domain inputs. |
| hT_add / MemLp g₁ p₁ μ | source | Endpoint membership for this summand. |
| hT_add / y : Y (a.e. ν) | source | Point at which the norm inequality is asserted. |
| hT_smul | source | Positive real homogeneity in norm, the second part of source sublinearity. |
| hT_smul / f₀ : X → 𝕜 | source | Arbitrary domain summand. |
| hT_smul / MemLp f₀ p₀ μ | source | Endpoint membership. |
| hT_smul / f₁ : X → 𝕜 | source | Arbitrary domain summand. |
| hT_smul / MemLp f₁ p₁ μ | source | Endpoint membership. |
| hT_smul / c : ℝ | source | Positive real scaling factor. |
| hT_smul / 0 < c | source | Source asks only for positive real scalars. |
| hT_smul / y : Y (a.e. ν) | source | Point at which norm homogeneity holds. |
| hT₀ | source | Endpoint weak-type estimate; at infinity this is strong type. |
| hT₀ / g : X → 𝕜 | source | Every endpoint input, not only simple or bounded functions. |
| hT₀ / MemLp g p₀ μ | source | Endpoint membership. |
| hT₀ / qⱼ ≠ ∞ | source | Guard for the finite weak quasi-norm branch. |
| hT₀ / qⱼ = ∞ | source | Guard for the essential-supremum branch. |
| hT₀ / s : ℝ≥0∞ (supremum) | source | Source positive tail level; 0 and ∞ add zero terms. |
| hT₀ / y : Y (tail set) | source | Point with extended norm greater than s. |
| hT₁ | source | Endpoint weak-type estimate; at infinity this is strong type. |
| hT₁ / g : X → 𝕜 | source | Every endpoint input, not only simple or bounded functions. |
| hT₁ / MemLp g p₁ μ | source | Endpoint membership. |
| hT₁ / qⱼ ≠ ∞ | source | Guard for the finite weak quasi-norm branch. |
| hT₁ / qⱼ = ∞ | source | Guard for the essential-supremum branch. |
| hT₁ / s : ℝ≥0∞ (supremum) | source | Source positive tail level; 0 and ∞ add zero terms. |
| hT₁ / y : Y (tail set) | source | Point with extended norm greater than s. |
| f : X → 𝕜 | source | Every interpolated input. |
| hf : MemLp f p μ | source | Membership in the interpolated space, not in both endpoints. |
| B : ℝ → ℝ≥0 (existential) | source | Finite nonnegative constants chosen before spaces, measures, T and f. |
| endpoint 0, finite / pⱼ ≠ ∞ | source | Condition selecting the source endpoint-growth clause. |
| endpoint 0, finite / M : ℝ (existential) | source | A finite eventual upper bound. |
| endpoint 0, finite / t : ℝ (eventually, right of 0) | source | One-sided limit along the interpolation interval. |
| endpoint 0, finite / p : ℝ≥0∞ | source | The interpolated input exponent, locally universally quantified. |
| endpoint 0, finite / reciprocal equation for p | source | Ensures this is the same interpolated exponent as in the strong bound. |
| endpoint 0, infinite / pⱼ = ∞ | source | Condition selecting the source endpoint-growth clause. |
| endpoint 0, infinite / M : ℝ (existential) | source | A finite eventual upper bound. |
| endpoint 0, infinite / t : ℝ (eventually, right of 0) | source | One-sided limit along the interpolation interval. |
| endpoint 1, finite / pⱼ ≠ ∞ | source | Condition selecting the source endpoint-growth clause. |
| endpoint 1, finite / M : ℝ (existential) | source | A finite eventual upper bound. |
| endpoint 1, finite / t : ℝ (eventually, left of 1) | source | One-sided limit along the interpolation interval. |
| endpoint 1, finite / p : ℝ≥0∞ | source | The interpolated input exponent, locally universally quantified. |
| endpoint 1, finite / reciprocal equation for p | source | Ensures this is the same interpolated exponent as in the strong bound. |
| endpoint 1, infinite / pⱼ = ∞ | source | Condition selecting the source endpoint-growth clause. |
| endpoint 1, infinite / M : ℝ (existential) | source | A finite eventual upper bound. |
| endpoint 1, infinite / t : ℝ (eventually, left of 1) | source | One-sided limit along the interpolation interval. |

### marcinkiewicz_interpolation_bound

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| Universe levels of 𝕜, X, Y | typing | No cardinality restriction. |
| 𝕜 : Type* | standing | Scalar carrier. |
| [RCLike 𝕜] | standing | Real or complex scalar analysis; no arbitrary Banach-valued claim. |
| X : Type* | source | Input measure-space carrier. |
| Y : Type* | source | Output measure-space carrier. |
| [MeasurableSpace X] | source | Input σ-algebra M. |
| [MeasurableSpace Y] | source | Output σ-algebra N. |
| μ : Measure X | source | Arbitrary input measure. |
| ν : Measure Y | source | Arbitrary output measure. |
| p₀ : ℝ≥0∞ | source | Endpoint exponent; infinity is included. |
| p₁ : ℝ≥0∞ | source | Endpoint exponent; infinity is included. |
| q₀ : ℝ≥0∞ | source | Endpoint exponent; infinity is included. |
| q₁ : ℝ≥0∞ | source | Endpoint exponent; infinity is included. |
| hp₀ : 1 ≤ p₀ | source | Lower input range. |
| hpq₀ : p₀ ≤ q₀ | source | First exponent restriction. |
| hp₁ : 1 ≤ p₁ | source | Second input range. |
| hpq₁ : p₁ ≤ q₁ | source | Second exponent restriction. |
| hq₀₁ : q₀ ≠ q₁ | source | Distinct output endpoints. |
| C0 : ℝ≥0 | source | Finite endpoint constant C0. |
| hC0 : 0 < C0 | source | Positive weak/strong-type constant as on p. 202. |
| C1 : ℝ≥0 | source | Finite endpoint constant C1. |
| hC1 : 0 < C1 | source | Positive weak/strong-type constant as on p. 202. |
| t : ℝ | source | Interpolation parameter. |
| ht : t ∈ Ioo 0 1 | source | Strict interpolation interval. |
| p : ℝ≥0∞ | source | Interpolated input exponent. |
| q : ℝ≥0∞ | source | Interpolated output exponent. |
| hp : reciprocal equation for p | source | Source equation, with the infinite summand omitted in Case I. |
| hq : reciprocal equation for q | source | Source equation, with the infinite summand omitted in Case I. |
| T : (X → 𝕜) → (Y → 𝕜) | typing | Total extension of an operator on D; all assumptions and tested inputs are confined to D. |
| hq₀ : q₀ ≠ ∞ | source | Finite-output case of the printed constant. |
| hq₁ : q₁ ≠ ∞ | source | Finite-output case of the printed constant. |
| hT_meas | source | Measurable output for every member of D, using a.e. representatives. |
| hT_meas / f₀ : X → 𝕜 | source | Arbitrary domain summand. |
| hT_meas / MemLp f₀ p₀ μ | source | Summand belongs to the indicated endpoint space. |
| hT_meas / f₁ : X → 𝕜 | source | Arbitrary domain summand. |
| hT_meas / MemLp f₁ p₁ μ | source | Summand belongs to the indicated endpoint space. |
| hT_add | source | Source subadditivity on D, a.e. on Y. |
| hT_add / f₀ : X → 𝕜 | source | Arbitrary summand in one of the two domain inputs. |
| hT_add / MemLp f₀ p₀ μ | source | Endpoint membership for this summand. |
| hT_add / f₁ : X → 𝕜 | source | Arbitrary summand in one of the two domain inputs. |
| hT_add / MemLp f₁ p₁ μ | source | Endpoint membership for this summand. |
| hT_add / g₀ : X → 𝕜 | source | Arbitrary summand in one of the two domain inputs. |
| hT_add / MemLp g₀ p₀ μ | source | Endpoint membership for this summand. |
| hT_add / g₁ : X → 𝕜 | source | Arbitrary summand in one of the two domain inputs. |
| hT_add / MemLp g₁ p₁ μ | source | Endpoint membership for this summand. |
| hT_add / y : Y (a.e. ν) | source | Point at which the norm inequality is asserted. |
| hT_smul | source | Positive real homogeneity in norm, the second part of source sublinearity. |
| hT_smul / f₀ : X → 𝕜 | source | Arbitrary domain summand. |
| hT_smul / MemLp f₀ p₀ μ | source | Endpoint membership. |
| hT_smul / f₁ : X → 𝕜 | source | Arbitrary domain summand. |
| hT_smul / MemLp f₁ p₁ μ | source | Endpoint membership. |
| hT_smul / c : ℝ | source | Positive real scaling factor. |
| hT_smul / 0 < c | source | Source asks only for positive real scalars. |
| hT_smul / y : Y (a.e. ν) | source | Point at which norm homogeneity holds. |
| hT₀ | source | Endpoint weak-type estimate; at infinity this is strong type. |
| hT₀ / g : X → 𝕜 | source | Every endpoint input, not only simple or bounded functions. |
| hT₀ / MemLp g p₀ μ | source | Endpoint membership. |
| hT₀ / s : ℝ≥0∞ (supremum) | source | Source positive tail level; 0 and ∞ add zero terms. |
| hT₀ / y : Y (tail set) | source | Point with extended norm greater than s. |
| hT₁ | source | Endpoint weak-type estimate; at infinity this is strong type. |
| hT₁ / g : X → 𝕜 | source | Every endpoint input, not only simple or bounded functions. |
| hT₁ / MemLp g p₁ μ | source | Endpoint membership. |
| hT₁ / s : ℝ≥0∞ (supremum) | source | Source positive tail level; 0 and ∞ add zero terms. |
| hT₁ / y : Y (tail set) | source | Point with extended norm greater than s. |
| f : X → 𝕜 | source | Every interpolated input. |
| hf : MemLp f p μ | source | Membership in the interpolated space, not in both endpoints. |

### marcinkiewicz_interpolation_bound_top

| Binder or hypothesis | Classification | Explanation |
|---|---|---|
| Universe levels of 𝕜, X, Y | typing | No cardinality restriction. |
| 𝕜 : Type* | standing | Scalar carrier. |
| [RCLike 𝕜] | standing | Real or complex scalar analysis; no arbitrary Banach-valued claim. |
| X : Type* | source | Input measure-space carrier. |
| Y : Type* | source | Output measure-space carrier. |
| [MeasurableSpace X] | source | Input σ-algebra M. |
| [MeasurableSpace Y] | source | Output σ-algebra N. |
| μ : Measure X | source | Arbitrary input measure. |
| ν : Measure Y | source | Arbitrary output measure. |
| p₀ : ℝ≥0∞ | source | Endpoint exponent; infinity is included. |
| q₀ : ℝ≥0∞ | source | Endpoint exponent; infinity is included. |
| hp₀ : 1 ≤ p₀ | source | Lower input range. |
| hpq₀ : p₀ ≤ q₀ | source | First exponent restriction. |
| C0 : ℝ≥0 | source | Finite endpoint constant C0. |
| hC0 : 0 < C0 | source | Positive weak/strong-type constant as on p. 202. |
| C1 : ℝ≥0 | source | Finite endpoint constant C1. |
| hC1 : 0 < C1 | source | Positive weak/strong-type constant as on p. 202. |
| t : ℝ | source | Interpolation parameter. |
| ht : t ∈ Ioo 0 1 | source | Strict interpolation interval. |
| p : ℝ≥0∞ | source | Interpolated input exponent. |
| q : ℝ≥0∞ | source | Interpolated output exponent. |
| hp : reciprocal equation for p | source | Source equation, with the infinite summand omitted in Case I. |
| hq : reciprocal equation for q | source | Source equation, with the infinite summand omitted in Case I. |
| T : (X → 𝕜) → (Y → 𝕜) | typing | Total extension of an operator on D; all assumptions and tested inputs are confined to D. |
| hq₀ : q₀ ≠ ∞ | source | Case I has a finite first output endpoint; p₁=q₁=∞ is substituted. |
| hT_meas | source | Measurable output for every member of D, using a.e. representatives. |
| hT_meas / f₀ : X → 𝕜 | source | Arbitrary domain summand. |
| hT_meas / MemLp f₀ p₀ μ | source | Summand belongs to the indicated endpoint space. |
| hT_meas / f₁ : X → 𝕜 | source | Arbitrary domain summand. |
| hT_meas / MemLp f₁ ∞ μ | source | Summand belongs to the indicated endpoint space. |
| hT_add | source | Source subadditivity on D, a.e. on Y. |
| hT_add / f₀ : X → 𝕜 | source | Arbitrary summand in one of the two domain inputs. |
| hT_add / MemLp f₀ p₀ μ | source | Endpoint membership for this summand. |
| hT_add / f₁ : X → 𝕜 | source | Arbitrary summand in one of the two domain inputs. |
| hT_add / MemLp f₁ ∞ μ | source | Endpoint membership for this summand. |
| hT_add / g₀ : X → 𝕜 | source | Arbitrary summand in one of the two domain inputs. |
| hT_add / MemLp g₀ p₀ μ | source | Endpoint membership for this summand. |
| hT_add / g₁ : X → 𝕜 | source | Arbitrary summand in one of the two domain inputs. |
| hT_add / MemLp g₁ ∞ μ | source | Endpoint membership for this summand. |
| hT_add / y : Y (a.e. ν) | source | Point at which the norm inequality is asserted. |
| hT₀ | source | Endpoint weak-type estimate; at infinity this is strong type. |
| hT₀ / g : X → 𝕜 | source | Every endpoint input, not only simple or bounded functions. |
| hT₀ / MemLp g p₀ μ | source | Endpoint membership. |
| hT₀ / s : ℝ≥0∞ (supremum) | source | Source positive tail level; 0 and ∞ add zero terms. |
| hT₀ / y : Y (tail set) | source | Point with extended norm greater than s. |
| hT₁ | source | Endpoint weak-type estimate; at infinity this is strong type. |
| hT₁ / g : X → 𝕜 | source | Every endpoint input, not only simple or bounded functions. |
| hT₁ / MemLp g ∞ μ | source | Endpoint membership. |
| f : X → 𝕜 | source | Every interpolated input. |
| hf : MemLp f p μ | source | Membership in the interpolated space, not in both endpoints. |

## Independent mathematical checks of the formulations

**Domain and representatives.** For finite interpolated p, split an a.e.
measurable representative at norm 1. Its large part belongs to the smaller
input exponent and its bounded small part to the larger input exponent,
including ∞; when the endpoints coincide take f+0. These are pointwise
splittings even for representatives defined arbitrarily on a null set.
Consequently every tested f is in D and `hT_meas` really supplies output
measurability. All hypotheses on T are restricted to decompositions in D;
extending an operator arbitrarily outside D imposes no restriction on it.
Conversely no behavior outside D enters any conclusion.

The formulation does not assert that T itself descends as a scalar-valued map
on a.e. classes. This is not required for the norm conclusion. If n=0 a.e.,
then n lies in both endpoint spaces with zero norm; an endpoint weak bound
implies Tn=0 a.e. (use countably many positive rational levels). Subadditivity
applied to f+n and to (f+n)+(-n) then gives equality of the output norms a.e.
for representatives of the same input. Thus even the permitted
representative-dependent operators cannot defeat the norm claim. Each a.e.
exceptional set may depend on the tested inputs and scalar, as is appropriate
for Lp statements; no uncountable intersection of null sets is required.

**Finite output exponents.** For p₀<p₁, normalize a nonzero input to have
Lp norm 1 using positive real scaling. Use the clipped decomposition of
Proposition 6.25 and the level relation A=α^σ from (6.32). Subadditivity
bounds the tail at 2α by the sum of the two endpoint tails. Applying the
integral Minkowski inequality with exponents qⱼ/pⱼ≥1 and integrating in α
gives

    ||Tf||_q^q ≤ 2^q q Σⱼ Cⱼ^qⱼ (pⱼ/p)^(qⱼ/pⱼ) / abs(q−qⱼ).

This is precisely the challenge's constant to the q-th power. Relabeling
endpoints handles p₀>p₁ and either ordering of q endpoints. The formula is
symmetric, so neither relabeling changes the stated answer.

When p₀=p₁=p, both weak bounds apply directly to a normalized f. Write
q_low<q<q_high for the two distinct finite output exponents. Integrate the
low-exponent bound over 0<α≤1 and the high-exponent bound over α≥1:

    ||Tf||_q^q ≤ q (C_low^q_low/(q−q_low)
                         + C_high^q_high/(q_high−q)).

Here pⱼ/p=1. The advertised constant is larger by a factor 2, so it works
also in this case without any new hypothesis. Positive homogeneity restores
the input norm. For zero-norm input the endpoint-zero argument above handles
the case without division by the norm. This checks the note's extension of
the *printed formula* beyond the proof's initial p₀<p₁ convention.

**Case I without positive homogeneity.** Clip at A=α/C₁. The small part has
essential supremum at most A, so its image has essential supremum at most α.
Only the large part contributes to the output tail at 2α. With
r=q₀/p₀≥1, integral Minkowski and the elementary α integral yield

    ||Tf||_q^q ≤ 2^q q C₀^q₀ C₁^(q−q₀)/(q−q₀)
                    * (p₀/p)^(q₀/p₀) * ||f||_p^(p q₀/p₀).

The reciprocal relations imply p/p₀=q/q₀, so the last exponent is exactly
q. Taking q-th roots proves the third target without rescaling f at all.
Removing the homogeneity premise therefore strengthens the source result
legitimately; the note explains it rather than claiming the source printed
this weakened premise list. A merely nonnegative real constant cannot hide
a negative bound: all factors here are positive.

**Remaining infinite-output cases and endpoint behavior.** Assume p₀<p₁
by relabeling. For q₁=∞ and finite p₁, normalized f and the small-part
estimate give a cutoff A=(α/d)^σ with
σ=p₁/(p₁−p) and d=C₁(p₁/p)^(1/p₁). The surviving large-part calculation
gives the same expression as Case I with d in place of C₁. For q₀=∞,
use the large-part estimate instead, d=C₀(p₀/p)^(1/p₀),
σ=p₀/(p₀−p)<0, and the analogous expression with the finite endpoint 1.
These show why Cases II and III require no extra premise. If p₀=p₁ and
one q endpoint is ∞, the corresponding strong infinity bound truncates
the distribution integral at its finite bound, and the finite weak
endpoint controls the remainder.

For distinct finite q endpoints, near an endpoint the explicit constant
grows at worst as distance in t to that endpoint raised to −1/qⱼ. This
is at most reciprocal growth because qⱼ≥1. With distinct p endpoints,
abs(p−pⱼ) is comparable to that t-distance at a finite endpoint.
At an infinite q endpoint the expressions above stay bounded: q tends to
∞, d stays finite, d^((q−q_finite)/q) tends to d, and the other positive
factors to powers 1/q stay bounded. Case I has the same property when
p also tends to ∞. Relabeling gives both endpoint directions. With equal
input endpoints the finite-endpoint product is identically zero, exactly
as stated; the claim does not imply bounded B there. These estimates justify
a single B with the four claimed eventual bounds. The witnesses M may differ
for the four clauses and depend on endpoint data, but not on spaces or T.

**Arbitrary measures.** No finite-measure shortcut is needed. A finite-p
input has σ-finite support up to a null set: its positive level sets have
finite measure and their countable union covers its nonzero values. One can
perform the input integrals on that support. Output support can also be
localized before claiming Lq integrability: split f into endpoint pieces;
when both output endpoints are finite their weak bounds make each positive
output tail finite. With an infinite output endpoint choose the cutoff at
each positive output level so the infinity-controlled piece contributes no
tail; the remaining weak tail is finite. Hence the nonzero output also has
σ-finite support up to null sets. Standard scalar layer-cake arguments (or
monotone approximation) and integral Minkowski now give the estimates above.
There is no circular assumption that Tf already lies in Lq. General measures
serve the registered source directly, and also restricted Lebesgue and
periodic measures under plan.md section 14.

## Constants, endpoints, junk values, and non-vacuity

The first existential `B : ℝ → ℝ≥0` precedes the quantifiers for t, the
interpolated exponents, scalars, both spaces, both measures, T and f. Thus
it depends only on p₀,p₁,q₀,q₁,C₀,C₁. Its value at a particular t depends
on t as well. The four M witnesses occur outside all operator and
measure-space binders. There is no operator-dependent choice concealed in
an existential conclusion. B is a finite real function, not an extended-real
constant allowed to be ∞. The other two targets specify finite constants
explicitly and have no additional witnesses.

The reciprocal equations uniquely determine p and q in ℝ≥0∞. Because
0<t<1 and q₀≠q₁, at least one q endpoint is finite, making q finite;
the corresponding p endpoint is finite too, making p finite. Both are at
least 1. In the finite-output target all four endpoint exponents are finite
and positive. In Case I p₀ and q₀ are finite and positive and q>q₀.
Thus every `toReal` used in a constant denotes the intended finite positive
exponent. In the first target the finite weak-type formula is only active
under qⱼ≠∞; its otherwise meaningless `qⱼ.toReal` value at infinity
cannot impose or prove anything. The separate infinity branch uses an
essential supremum.

Since q lies strictly between distinct finite q endpoints,
abs(q.toReal−qⱼ.toReal)>0. In Case I q.toReal−q₀.toReal>0.
There is no zero denominator in either constant, and neither `ofReal`
truncation nor a real-power convention changes a negative expression into
a usable bound. The reciprocal notation at ∞ uses ∞⁻¹=0 deliberately.
The one-sided filters in the endpoint clauses are nontrivial filters on ℝ;
they eventually lie in (0,1), so no behavior of `ofReal (1−t)` outside that
interval can make the endpoint assertions vacuous. Values of B outside
(0,1) are irrelevant.

The weak quasi-norm's supremum includes s=0 and s=∞. At s=0 the product
is zero in ENNReal even when the set has infinite measure. At s=∞ the
strict tail is empty (scalar norms are finite), and its measure to a positive
power is zero, so again the product is zero. Positive finite s are in exact
bijection with the source's positive real levels. This use of 0·∞=0 adds
only harmless zero terms; it does not discard any positive-level tail.

No derivative or Bochner integral appears in these targets. Norms use
extended nonnegative integrals, whose divergent value is ∞ rather than a
spurious zero. I inspected the pinned Mathlib definitions:
`MeasureTheory/Function/LpSeminorm/Defs.lean` lines 69–100 and 154.
In this version `eLpNorm` is explicitly ∞ for a function that is not a.e.
strongly measurable, and `MemLp f p μ` is `eLpNorm f p μ < ∞`.
Consequently measurability is part of membership even though it is not a
conjunction in the current definition. The first and both explicit-bound
conclusions assert actual `MemLp (T f) q ν`, as well as a norm estimate.

Non-vacuity: take X=Y to be one point of mass 1, 𝕜=ℝ, and T the identity.
Every exponent norm and every finite weak quasi-norm is abs(f), so C₀=C₁=1
works. Choosing p₀=q₀=1, p₁=q₁=2 tests the finite targets, and p₀=q₀=1
with the second endpoint ∞ tests Case I. The same singleton example permits
off-diagonal exponents, equal input exponents, reversed endpoint order and
finite-input/infinite-output endpoints. These are nonzero examples with
nonzero input and output norms, not just the zero operator or zero measure.
For the note's non-atomic example, `(1+x)^(-1/2)` on (0,∞) has weak L²
quasi-norm 1 and weak L⁴ quasi-norm 1/√2≤1, and integration over (0,1)
has norm ≤1 on both L¹ and L², so the advertised constants 1 are valid.
No Lean witness was compiled; these are direct mathematical witnesses.

## Definition checks (separate aspects)

Although this is a theorem note, the inlined notions need independent checking.

- **Bodies — PASS.** The domain is exactly sums of endpoint members; the
  a.e. norm inequality and positive real norm homogeneity are sublinearity;
  positive-level distribution suprema are weak quasi-norms; infinity uses
  essential supremum. `MemLp`, `AEStronglyMeasurable` and `eLpNorm` have
  their standard scalar meanings. The pinned definition of the latter uses
  a nonnegative integral at finite positive exponents and essential supremum
  at infinity, as inspected above.
- **Carriers/types — PASS.** Functions are scalar-valued, with the same real
  or complex field on both sides and arbitrary measurable domain/codomain
  carriers. For these separable scalar fields, measurable representatives
  give strong measurability. No unexplained completeness or vector-valued
  assumption is missing. ENNReal records infinite exponents and potentially
  infinite tails; NNReal records finite nonnegative constants.
- **Independence of representatives — PASS.** Lp norms, tail measures and
  a.e. measurability are invariant under a.e. replacement. The additional
  argument above proves the output norm is independent of an input
  representative even though the scalar-valued T need not descend itself.
  This distinction is disclosed in the note and suffices for every conclusion.
- **Characterization — PASS.** The predicates characterize finite Lp norms
  and endpoint weak bounds, rather than merely being properties those objects
  might satisfy. Output measurability is supplied on the entire sum domain,
  not assumed only for a hand-picked subclass. Neither endpoint type is
  replaced by the desired intermediate strong type.
- **Arbitrary choices — PASS.** The inlined definitions contain no chosen
  inverse, chosen representative, `Classical.choose`, or zero fallback.
  `AEStronglyMeasurable` existentially asserts equality to a strongly
  measurable representative (`StronglyMeasurable/AEStronglyMeasurable.lean`,
  line 67); the value of the estimates is independent of which witness exists.
  Choosing a finite B satisfying the theorem is an ordinary existential
  conclusion, not an arbitrary value embedded in a definition.

## Readability, traps, and mechanical checks

The long first signature spells out the operator domain and uniform constant
dependence instead of concealing them in a bundle. Every premise has ordinary
mathematical content. The explicit norm constants match the PDF formulas
term by term (including the outer 2, the factor q, exponent ratios, absolute
values, and C₁^(q−q₀) in Case I). The note supplies readable equations and
explains the non-obvious representative and endpoint conventions.

This is the full off-diagonal strong-type conclusion, not a bound for only
simple functions, not merely an endpoint tail lemma, and not an assertion
conditional on the interpolated output already belonging to Lq. Weak
endpoint bounds do not in general give strong endpoint bounds, so exclusion
of t=0 and t=1 is necessary. Infinite endpoint hypotheses are nevertheless
included. There is no compact-support/density assertion, scalar duality
identification, weak compactness claim in L¹, or vector-valued integration
claim to which the other section 7 traps could apply.

`python3 tools/mfg.py coherence` completed with exit status 1 solely because
“the built book edition is out of date”. It printed no warning about this
note or any of these three declarations, and no argument-free Prop warning.
Its five named task-status warnings concerned FGU-Theorem-Congestion-Growth,
FGU-Theorem-Simple-Power-Growth, GPSM15-Lemma-Parameters,
GPSM15-Remark-Threshold and GPSM16-Lemma-Parameters, outside this audit.
It also reported a project-wide count of 421 upstream declarations without
notes. The target source imports Mathlib alone and defines no auxiliary Prop,
so there is no hidden project proposition to assume. The book was not rebuilt
or edited. No compilation, audit recording, approval, review, or git write
was performed; no other system's comparison or seeded fixture was read.

Form validation: the exact requested command
`python3 'tools/mfg.py' audit-form reviews/Marcinkiewicz-Interpolation-Theorem.codex.comparison.md`
was invoked with the tools path correctly shell-quoted. It returned exit status 0
and “the form is right (PASS)”. The command was rerun after this final record.
