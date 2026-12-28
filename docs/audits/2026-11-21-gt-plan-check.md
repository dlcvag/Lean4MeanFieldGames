# Check of GT_PACKETS_PLAN.md against Gilbarg-Trudinger (2001 reprint)

Source: `literature/books/foundations/GilbargTrudinger2001.pdf`, read through its text layer
(poor but usable OCR) and, for the formulas the OCR lost, through page images (pages 41, 53,
155, 159, 162, 166, 173, 178, 185, 186, 190, 191 and a few more). Nothing in the repository was
edited; this report and `gt_plan_check.csv` are the only outputs.

## Counts by verdict (92 entries)

| Verdict | Count |
|---|---|
| matches | 72 |
| matches but incomplete | 17 |
| wrong | 3 |
| not found | 0 |

Basis: 83 entries `read`, 9 `partly read` (2.6, 3.10, 7.18, 8.7, 8.8, 8.17, 8.18, 8.23, 8.25:
some formula in the statement was lost in the OCR). Every one of the 92 labels exists in the
book with the number the inventory gives, and every plan kind (Theorem/Lemma/Corollary) is
right where the plan gave one. The 15 plan entries flagged M/U or O+M as unread `Result`s are
all real results, with kind and page now known (see the CSV; for example 7.1, 7.6, 7.18 and 7.23
are Lemmas, 7.4, 7.8, 7.21 and 8.13 are Theorems, 7.11 and 8.21 are Corollaries, 8.5 is a
Lemma, and 2.1, 8.15, 8.16, 8.25 are Theorems). The plan's guesses for those 15 statements were
correct in substance in every case; the corrections are about hypotheses, not identification.

## The three `wrong` entries

- **2.9 (Harnack convergence).** The plan gives a dichotomy (diverges to infinity everywhere, or
  converges locally uniformly). The book states only: a monotone increasing sequence of harmonic
  functions in a domain, bounded at one point, converges uniformly on every bounded subdomain
  compactly inside the domain, to a harmonic function. No divergence alternative. Packet L3:
  drop "add infinity alternative"; the TauCeti declaration H6 matches the book as it stands.
- **7.22 (Kondrachov compactness).** The plan says the supercritical case gives "lower Hölder
  exponents". The book states compactness into L^q for q<np/(n-p) when p<n, and into
  C0(closure) when p>n, for W_0^{1,p}. Compactness into C^{m,beta}, beta<alpha, appears only
  for W^{k,p} on Lipschitz domains in 7.26(ii). Packet S7 needs only Ascoli on the closure for
  7.22; the Hölder compactness belongs to S8 (7.26).
- **8.20 (Harnack, chapter 8).** The plan says the nonnegative weak solutions come "with the
  allowed lower-order coefficients and forcing error". The book's 8.20 is homogeneous: u>=0 and
  Lu=0, hypotheses (8.5), (8.6) only, conclusion sup_{B_R} u <= C inf_{B_R} u on balls with
  B_{4R} inside the domain, C(n, Lambda/lambda, nu R). The forcing term k(R) appears only in the
  sup bound 8.17 and weak Harnack 8.18. Packet R4: state 8.20 and 8.21 without forcing.

## The 17 `matches but incomplete` entries (what to add)

Chapter 3 (standing assumption (3.3), |b^i|/lambda bounded, is assumed throughout and is not
a uniform-ellipticity hypothesis):
- **3.1**: add (3.3); ellipticity is pointwise, not uniform; u in C2 intersect C0(closure).
- **3.2**: add the conclusion sup|u|=sup_boundary|u| when Lu=0, and (3.3); u^- is min(u,0).
- **3.4 (Hopf lemma)**: needs the strict inequality u(x0)>u(x) for all x in the domain, uniform
  ellipticity, c/lambda and |b|/lambda bounded, "normal derivative if it exists", and the three
  zeroth-order cases (c=0; c<=0 with u(x0)>=0; any sign of c with u(x0)=0).
- **3.6 (Neumann uniqueness)**: add uniform ellipticity, c/lambda bounded, bounded domain.

Chapter 7:
- **7.8**: the theorem is for piecewise smooth f (continuous, piecewise continuous f', f'
  bounded); the Lipschitz version is only a remark with the extra hypothesis h(u)Du in L^1_loc.
- **7.10**: has both clauses: W_0^{1,p} in L^{np/(n-p)} for p<n, and in C0(closure) for p>n with
  sup|u| <= C|Omega|^{1/n-1/p}||Du||_p. Page is 155, not 162.
- **7.12**: range is 0<=delta<mu strictly, mu in (0,1], finite-measure Omega, with explicit
  constant ((1-delta)/(mu-delta))^{1-delta} omega_n^{1-mu}|Omega|^{mu-delta}.
- **7.14**: the lemma is the exact representation formula for u in W_0^{1,1}; the inequality by
  V_{1/n}|Du| is the consequence (7.37).
- **7.21 (John-Nirenberg)**: needs Omega convex; conclusion normalised by K, by |Omega|/diam^n,
  and u_0 is the mean over Omega.
- **7.26**: stated for W^{k,p} (all k>=1), two cases only (kp<n; k-n/p non-integer with
  m<k-n/p<m+1), compactness into C^{m,beta} for beta<alpha; the plan said W^{1,p}.
- **7.27, 7.28**: general k and multi-index beta; the right side is eps times the full W^{k,p}
  norm plus C eps^{-|beta|/(k-|beta|)}||u||_p (not "eps times the top derivative"). 7.28 prints
  "C^{1,1}" for every k; the proof needs C^{k-1,1}, so this is probably a misprint (my
  inference, not verified).

Chapter 8:
- **8.6**: add the shift L_sigma=L-sigma, the adjoint problem, the solvability criterion (8.15) at
  exceptional sigma, and Sigma contained in (-infinity,0) under (8.8).
- **8.9**: the operator is the NONDIVERGENCE form (8.21); needs a^{ij} in C^{0,1}(closure),
  b^i, c bounded, c<=0, f in L^2, phi in W^{1,2}; solution in W^{1,2} intersect W^{2,2}_loc. The
  plan's low-confidence identification was in fact right.
- **8.14**: also nondivergence (8.21), needs c<=0, C-infinity coefficients up to the boundary.
- **8.15**: add u<=0 (>=0) on the boundary and q>n (f^i in L^q, g in L^{q/2}); (8.8) is not
  needed here, only in 8.16.
- **8.19**: Lu>=0 only; the (essential) maximum must be non-negative and attained on a ball;
  extra conclusion: equality holds in (8.8) when u is not zero.

## Smaller facts worth carrying into contracts (all `matches`)

- Standing hypotheses of chapter 8: (8.5) a^{ij}xi_i xi_j >= lambda|xi|^2; (8.6)
  sum|a^{ij}|^2<=Lambda^2 and lambda^{-2}sum(|b^i|^2+|c^i|^2)+lambda^{-1}|d|<=nu^2; the operator
  is Lu=D_i(a^{ij}D_ju+b^iu)+c^iD_iu+du; (8.8) is int(dv - b^iD_iv)dx<=0 for all v>=0 in C_0^1. So
  the divergence-form first-order vector is b (inside) and c (outside), as the plan says. The
  domain is bounded in practice (Problem 8.9 says finite measure suffices); boundedness is not
  repeated in each statement. "u<=0 on the boundary" means u^+ is in W_0^{1,2}.
- 2.7 is the SPHERICAL mean value property only. 2.10 has explicit constant (n|alpha|/d)^{|alpha|}.
  2.12 needs Omega bounded and phi bounded; 2.4 prints no boundedness (context only).
- 7.13 exponent is p'=p/(p-1); 7.20 exponent is the first power (|g|/(c1K)); 7.19 has a
  half-space boundary variant (Omega=D intersect {x_n>0}, balls taken in D).
- 7.17 gives an oscillation bound on balls, not a global Hölder norm.
- 7.9 does not print p<infinity but needs it.
- 8.37/8.38: the eigen-equation is Lu+sigma u=0, so the eigenvalues are those of -L; the
  minimum eigenvalue is the infimum of the Rayleigh quotient of the form. 8.38 needs Omega
  connected (Harnack).
- 8.35 uses (8.8) implicitly (via 8.16/8.34), though it says "hypotheses of 8.33".

## Page-offset facts

Printed page = PDF page - 12 throughout. Confirmed at PDF pages 30, 40, 50, 60, 70, 80 ... 120, 140, 150, 160, 170, 180, 190,
200, 210, 220, 230, 240 ... 520: every page that carries a printed number gave PDF = printed +
12; the offset did not change anywhere. Chapter 2 begins on printed page 13, chapter 3 on 31,
chapter 7 on 144, chapter 8 on 177. Every inventory page for the 92 entries matches the book except two:

- **7.10**: inventory/plan page 162 is wrong. Theorem 7.10 is on printed page 155 (PDF 167); the
  inventory snippet is from the sentence after Lemma 7.14/Theorem 7.15 on page 162.
- **8.1**: inventory/plan page 217 is wrong. Theorem 8.1 is on printed page 179 (PDF 191); the
  inventory snippet "and part (a) to obtain the result" is from Problem 8.5(b) on page 217.

The plan correctly suspected both extraction errors. The pages for the unread `Result` entries
are now known: 2.1 p14, 7.1 p147, 7.4 p150, 7.6 p152, 7.8 p153, 7.11 p158, 7.18 p165, 7.21
p166, 7.23 p168, 8.5 p182, 8.13 p187, 8.15 p189, 8.16 p191, 8.21 p199, 8.25 p202.

## What I could not fully verify

- OCR-lost formulas, so the CSV says `partly read`: the exact regularity class in 2.6 (reads
  C1; harmonic means C2); the exact form of (3.21) in 3.10 (the consequence (3.25) is legible);
  the constant in (7.47) for 7.18; the ||f|| term of (8.16) in 8.7; the printed form of (8.17) in
  8.8 (norm of u on the right: W^{1,2} per the proof, L^2 per Problem 8.2); the exact printed
  k(R) (8.45) in 8.17/8.18/8.25/8.26 (the form I quote agrees with the one in the proof of 8.22);
  the exact boundary-portion definition of M in 8.25; and the exact hypothesis on sigma in
  Lemma 8.23 (read per its proof).
- Whether 8.1's hypothesis (8.8), and boundedness of Omega, are meant in each chapter-8 statement:
  they are standing assumptions stated in the text before the theorem, not repeated.
- The suggestion that the printed "C^{1,1}" in 7.28 is a misprint is my inference from the proof
  structure, not from an erratum list.
- No entry was filled from memory without being flagged in the CSV.
