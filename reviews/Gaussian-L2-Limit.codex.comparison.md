# Gaussian L2 limit: fidelity comparison

## Source reconstruction, written before opening the note or Lean

Source: `literature/books/foundations/Oksendal2003.pdf`, Appendix A,
Theorem A.7, printed p. 317 (PDF p. 345), together with the extended-normal
convention following Theorem A.4 on printed p. 316. The title page identifies
the sixth edition; the PDF includes the 2013 Springer reprint imprint.

The standing setting is a probability space `(Omega,F,P)`. For a fixed finite
dimension `n`, every member `X_k : Omega -> R^n` of a sequence is a measurable
normal random vector. The limit `X : Omega -> R^n` is a random vector, and
the assumption is `E[|X_k-X|^2] -> 0` as `k -> infinity` (L2 convergence).
The conclusion is that `X` is normal. No independence, common covariance,
centering, nondegeneracy, or positive variance is assumed. The extended
definition of normality permits every symmetric nonnegative covariance,
including zero; the preceding density-only definition has been superseded.
The proof also identifies the mean and covariance as limits of those of
`X_k`, but the named theorem's conclusion is normality. The asserted Gaussian
law may depend on the probability measure and the limiting random vector;
its mean and covariance are not required to be uniform in the sequence.

## Comparison and verdict

Verdict: PASS

The note reproduces Theorem A.7, including degenerate covariance. The Lean
statement reproduces that claim and explicitly requires the limiting random
vector to be almost everywhere measurable. It does not replace the target
by a scalar special case, a fixed Gaussian sequence, or a conditional claim
that already assumes Gaussianity of the limit.

The bibliography entry `MR2001996` in `bibliography/mfgv10_nn.bib:11622`
identifies the sixth edition and the DOI of the inspected PDF. The printed
page number and theorem number in the note are correct. Both the extracted
text and rendered PDF p. 345 were checked. The source reconstruction above
was saved before reading the note and challenge; no other comparison was read.

The declaration is at
`Challenges/AnalysisBase/Stochastic/GaussianLimit.lean:30`. Its compiled
export has the same signature. The solution module named by
`Challenges/AnalysisBase/Stochastic/GaussianLimit.json` is not present in this
tree; the challenge proof is `sorry`. This is a fidelity verdict on the stated
target, not a claim that the theorem has been implemented or challenge-checked.

## Binders and hypotheses

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| Universe parameter of `Omega` | typing | Allows any sample-space type. |
| `Omega : Type*` | standing | Sample space of Appendix A. |
| `mOmega : MeasurableSpace Omega` | standing | The source sigma-algebra F. |
| `P : Measure Omega` | standing | The source probability law. |
| `[IsProbabilityMeasure P]` | standing | P is the source probability measure. |
| `IsProbabilityMeasure.measure_univ` | standing | P has total mass one. |
| `n : Nat` | source | Fixed finite dimension of the random vectors; dimension zero is the harmless singleton case. |
| `X : Nat -> Omega -> EuclideanSpace Real (Fin n)` | source | The sequence of random vectors X_k. |
| `Xlim : Omega -> EuclideanSpace Real (Fin n)` | source | The proposed limit X. |
| `hX : forall k, HasGaussianLaw (X k) P` | source | Every term is normal in the extended sense. |
| `k : Nat` in `hX` | source | Every sequence index, with no tail-only restriction. |
| `HasGaussianLaw.aemeasurable` for every X_k | standing | Random vectors, regarded up to almost-everywhere equality in L2. |
| `HasGaussianLaw.isGaussian_map` for every X_k | source | Its law is a Gaussian measure. |
| `IsGaussian.map_eq_gaussianReal` inside that upstream field | source | Appendix A.5 characterizes finite-dimensional normality by all linear forms. |
| `L : StrongDual Real (EuclideanSpace Real (Fin n))` in that field | source | Every real linear form on the finite-dimensional vector space. |
| `hXlim : AEMeasurable Xlim P` | standing | The limit is a random vector modulo null changes, as L2 convergence presupposes. |
| `hlim` | source | The nonnegative second moments of X_k-X tend to zero. |
| `k : Nat` in the sequence in `hlim` | source | The same sequence index tending to infinity. |
| `omega : Omega` in the lower integral | typing | Bound variable of expectation, not an additional uniformity assumption. |

There are no project-defined structures or bundles in the statement's
closure. The Gaussian fields listed above are upstream Mathlib fields,
expanded here to make the nondegeneracy and measurability conventions explicit.
Euclidean/Borel/norm instances are fixed standard instances, not additional
mathematical hypotheses.

## Source against note, and note against Lean

The finite-dimensional carrier is genuinely Euclidean space and the error
uses its Euclidean norm. `atTop` is the sequence limit; `nhds 0` is the
neighborhood filter of zero in the extended nonnegative reals. Consequently
the hypothesis is convergence of actual second moments, not convergence of
the integral's real-valued fallback. A sequence of infinite error integrals
does not satisfy it.

The source's random-vector convention and the note's explicit almost-everywhere
measurability condition are compatible: one can replace every vector by a
measurable representative without changing its law or any displayed
nonnegative integral. The countable sequence permits simultaneous replacement
off one null set. All measurable source examples are included; null changes
do not alter the claim. No completeness of the original sigma-algebra is needed.

`HasGaussianLaw` requires almost-everywhere measurability and a Gaussian
pushforward law. In finite dimension, the upstream definition of `IsGaussian`
is equivalent to Appendix A.5 and therefore to the extended characteristic
function definition adopted after A.4. The variance zero case is a Dirac law,
not an excluded endpoint. The note correctly distinguishes this from the
earlier density definition requiring positive variance. The theorem does not
assert convergence of means/covariances separately, just as the named source
statement does not; those facts occur in its proof.

## Mathematical and definitional checks

An independent proof check gives the full conclusion. Gaussianity makes each
X_k square integrable. The lower-integral limit is eventually finite, so for
some k, X_k-X is square integrable, and hence X is square integrable. L2
convergence implies convergence of coordinate means and covariances by
Cauchy-Schwarz, with bounded L2 norms. For any linear form L, the scalar
characteristic functions converge, using the Lipschitz bound for the complex
exponential. Their Gaussian formulas converge with their means and variances.
Uniqueness of characteristic functions gives a Gaussian law for L(X), and
Appendix A.5 gives the vector result. This proof includes singular covariance
and dimension zero. No independence of the sequence is used.

The hypotheses are satisfiable: on any probability space, take X_k=X=0.
A nonconstant example is X_k=(1+1/(k+1))Y with a standard Gaussian vector Y
and X=Y; the second-moment error tends to zero. No Lean witness was added,
in accordance with the comparisons-only scope.

Definition checks for the upstream objects used here:

- Body: PASS. `HasGaussianLaw` specifies a Gaussian image measure and
  measurability, rather than a free assertion or a density with a missing
  positive-variance condition.
- Carrier/type: PASS. The probability space, finite Euclidean space, and
  extended nonnegative integral have their stated mathematical meanings.
- Representatives: PASS. Gaussian laws and second moments are unchanged by
  almost-everywhere changes; AEMeasurable supplies a measurable representative.
- Characterization: PASS. All linear functionals being Gaussian characterizes
  finite-dimensional Gaussianity; it is not merely one necessary condition.
- Choice/junk values: PASS. No arbitrary selected covariance or witness changes
  the conclusion. The limit's measurability prevents a spurious lower-integral
  limit from a nonmeasurable function. There are no derivatives, divisions,
  or potentially undefined Bochner integrals in the target.

The conclusion's law depends only on P and Xlim. Its means and covariance
may depend on those data; no uniform constant is asserted. Readability is
good: every binder is ordinary finite-dimensional probability terminology.
The known compact-support, L-infinity duality, vector-target, and L1 weak
compactness traps do not occur: the target is finite-dimensional, and the
convergence is strong L2 convergence, not a compactness inference from L1
boundedness.

## Mechanical checks and limitations

The read-only warning function `coherence.disguised_theorems`, applied to
this target's exported declaration, returned no warnings. Its local closure
contains only this theorem; it contains no project Prop-valued definition,
bundle, or hidden assumption. A plain `mfg.py coherence` may rebuild a stale
export, so this check used the existing exported signature and closure and
did not request a rebuild. No production proof was audited.

The source proof has typography that does not change the theorem: its
exponential Lipschitz estimate is printed with a strict inequality although
equality occurs at x=y, and its next display squares a complex difference
where the squared modulus is intended. The note's proof idea uses the correct
non-strict absolute-value estimate. These source-proof slips are recorded
here because this task authorizes edits only to comparisons.

Form validation: `mfg.py audit-form` was run on this comparison and passed.

