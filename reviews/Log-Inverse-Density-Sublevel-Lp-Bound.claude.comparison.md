# Fidelity audit (claude, claude-audit-2): Log-Inverse-Density-Sublevel-Lp-Bound

## Premises (from the source, before the Lean)

Gomes, Pimentel and Voskanyan 2016, Chapter 9, Lemmas 9.2-9.4 (printed pp. 84-85, text read). Setting: m positive on the torus T^d, integral of m equal to 1, p > 1. Lemma 9.3: (ln z)^p is concave for z at least 1/A, with A = e^{1-p} (second derivative p (ln z)^{p-2} (p-1-ln z) / z^2, nonpositive when ln z at least p-1). Lemma 9.4: for a solution (u,m) of (9.1)-(9.2), the integral over {m at most 1} of (ln(1/m))^p is at most C + C times the sup norm of Du to the power 2p(gamma-1). The proof splits at A, bounds the part A at most m at most 1 by a constant, extends Psi(z) = (ln z)^p concavely and increasingly below 1/A, applies Jensen to get a bound by (ln of the integral of 1/m)^p plus constants (the bound by the integral of 1/m over the torus), and then substitutes the bound on ln of the integral of 1/m from Lemma 9.1 (at most C + C times the sup of Du to the power 2(gamma-1)).

## Source against note

The note extracts the two analytic steps of that proof as abstract statements on an arbitrary probability space: (1) the Jensen estimate with constant depending only on p; (2) its polynomial corollary under the hypothesis ln of the integral of 1/m at most K + K D^{2(gamma-1)}, which abstracts the Lemma 9.1 bound with D = the sup of Du. Nothing is lost beyond the PDE (which only supplies the hypothesis of (2)); the Fidelity section says plainly that the book states Lemma 9.4 for MFG solutions and that the note states the abstract estimates. The note is therefore a generalization of the source's two analytic steps, not the printed Lemma 9.4 itself, and says so.

## Proof sketch (own, for the ruled rows)

Let A = e^{1-p}, Phi(z) = (ln z)^p. Phi is concave and increasing on [1/A, infinity) (1/A = e^{p-1} is larger than 1). Put w = max(1/m, 1/A), integrable since w is at most 1/m + 1/A. On {m at most 1}, 1/m is at least 1, ln(1/m) is nonnegative and (ln(1/m))^p is at most Phi(w), and Phi(w) is at most C w, so it is integrable. Jensen on the probability space: the integral of Phi(w) is at most Phi(the integral of w), which is at most Phi(1/A + I) where I is the integral of 1/m. By Cauchy-Schwarz with unit mass, I is at least 1, so ln(1/A + I) is at most ln I + ln(1/A + 1) and Phi(1/A + I) is at most 2^{p-1}((ln I)^p + c^p), c = ln(1/A+1). Taking C = 2^{p-1} max(1, c^p) gives (1). For (2), (ln I)^p is at most (K + K D^{2(gamma-1)})^p at most 2^{p-1} K^p (1 + D^{2p(gamma-1)}), giving C depending on p and K. Both claims are true as stated, uniformly over probability spaces.

## Binder table

| Binder or hypothesis | Classification | Why |
|---|---|---|
| alpha with MeasurableSpace, mu a probability measure | ruled | General probability space in place of T^d with unit measure; section 14 (general measures where no geometry enters, use: GPV Chapter 9 and later MFG regularity); the auditor's proof above works on any probability space |
| p real, 1 less than p | source | p greater than 1 in Lemma 9.2 and 9.4 |
| m : alpha to Real integrable | source | m is an integrable density |
| m positive almost everywhere | source | m greater than 0 |
| integral of m equals 1 | source | Unit mass |
| 1/m integrable | source | Needed for the quantity ln of the integral of 1/m of Lemma 9.1 to be finite; automatic for the classical positive solutions on the compact torus |
| K nonnegative | source | Constant in the Lemma 9.1 bound |
| D nonnegative, gamma greater than 1 | source | D stands for the sup of Du, gamma is the exponent of the Hamiltonian |
| ln of the integral of 1/m at most K + K D^{2(gamma-1)} | source | The bound of Lemma 9.1 (integrated in time) that the proof of Lemma 9.4 substitutes |
| the constant C depends only on p (resp. p and K) | standing | Uniformity of the constant in Lemma 9.4 is only in the parameters, as in the lemma |

## Vacuity and junk values

Satisfiable (m = 1 on any probability space). The integrals are Bochner integrals of integrable functions: m and 1/m are assumed integrable; integrability of (ln(1/m))^p on {m at most 1} is part of the conclusion (so no junk zero). ln of the integral of 1/m has argument at least 1 so no junk log. rpow base ln(1/m) is nonnegative on the set, no negative-base junk. D^{2(gamma-1)} with D = 0 gives 0, which is the genuine value for a positive exponent. No definitions, no argument-free Prop.

## Weak target

The statements are the full abstract Jensen estimate and its polynomial corollary, true as stated; the lemma 9.4 integrated form for solutions follows by substituting the Lemma 9.1 bound. The note does not claim to be the printed Lemma 9.4.

Verdict: PASS
