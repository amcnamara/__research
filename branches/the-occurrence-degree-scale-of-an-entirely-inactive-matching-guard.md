# The occurrence degree at an entirely inactive matching guard

Fix every variable guard and every clause guard of the weighted split-matching print to zero. The old signing and incidence topology are public. Let \(\beta\ge128\) be a fixed integer, \(d=2^{-\beta}\), and let \(\Delta\) count old clause occurrences at one name, including repetitions. At \(\Delta\le d^{-2}/128\) there is an exact expected-polynomial classical sampler of the complete conditional law. At \(\Delta<2^{35}d^{-2}\) there are explicit connected randomized reductions from SAT for which the same conditional law gives a passing original word with probability at least \(1-e^{-300m}\) on YES, where \(m\) counts the clauses of the original gap formula. A uniform polynomial-time quantum sampler within total variation \(1/3\), or a polynomial reverse-moment proposal, on every YES output would therefore place SAT in BQP. These bounds give the same order in \(d\), including at the registered \(\beta=256\). The constants between them leave room for a sharper transition. [Native sampler and writer](../experiments/inactive_matching_guard_degree_scale.py) · [Matching law and microscopic decoder](exact-weighted-matching-sampling-on-recovered-guard-cover-cells.md)

## Removing the one-site fields

After integrating the eight private binary copies and thirteen three-state choices in each clause, the remaining three-variable table on its literal truth values is \(I_x(d)\), in units of \(2^{28\beta}\). Here \(x=x_0+2x_1+4x_2\). Changing the printed signs translates \(x\) by the sign mask. The old occurrence rings, the gate factors and the constant pinned common ring retain their native weights. All coefficients of \(I_x\) are nonnegative integers, its degree is at most 28 and \(I_x(1)=P=2^8 3^{13}<2^{29}\). These follow either by summing the positive local configurations or from the explicit packet contraction. The first three coefficients, in increasing powers of \(d\), are as follows. [Independent clause contraction](../experiments/check_sampling_the_full_weighted_guard_cover.py)

| \(x\) | constant | linear | quadratic |
|---:|---:|---:|---:|
| 0 | 1 | 11 | 154 |
| 1 | 1 | 20 | 237 |
| 2 | 1 | 20 | 237 |
| 3 | 1 | 29 | 376 |
| 4 | 1 | 16 | 200 |
| 5 | 1 | 25 | 327 |
| 6 | 1 | 25 | 327 |
| 7 | 1 | 34 | 510 |

Put a one-site field \((I_0,I_{2^i})\) at occurrence \(i\), in its actual signed orientation. Apart from the common scalar \(I_0^{-2}\), the remaining factor is \(F_0=1\) and
\[
 F_x=\frac{I_x I_0^{\,|x|-1}}{\prod_{i:x_i=1}I_{2^i}} \quad (x\ne0).
\]
The constant and linear terms of numerator minus denominator vanish. Its quadratic terms in order are \(0,0,0,-25,0,-1,-1,-27\). Both polynomials have coefficient sum at most \(P^3<2^{87}\). The difference of the higher terms is at most \(2^{88}d^3\) in absolute value, and the denominator is at least one. This gives \(1-28d^2\le F_x\le1+d^2/100\) at every allowed temperature. After dividing by its minimum, the residual lies in \([1,1+\delta]\), \(\delta=32d^2\).

Absorb the three fields into their respective complete old rings. Each ring, including the original variable gate, has a two-state transfer and elimination width at most two. In a heat bath for one ring, propose its full word from this independent ring law. For each incident clause mark it independently with probability \(\theta=\delta/(1+\delta)\). A marked clause accepts with probability \((F_x/\min F-1)/\delta\); an unmarked clause always accepts. A candidate's acceptance is proportional to the product of its true residuals with the exterior fixed. The implementation uses exact integer draws, with a shared denominator for the eight acceptance thresholds of a table. Previously proposed candidates are retained through the first all-unmarked candidate. Only marked clauses can require old values on other rings.

With at most \(L=\Delta\) clauses at one ring, the expected total number of earlier ring values read by one such map, counted with multiplicity, is at most \(2L\theta/(1-L\theta)\le2/3\). Each attempt reads at most \(2L\theta\) in expectation and has unconditional termination probability at least \(1-L\theta\). The backward exploration of deterministic cyclic heat baths requests each earlier time only once. Starting from \(n\) demanded ring values it therefore uses at most \(3n\) fresh maps in expectation. Evaluating them in chronological order coalesces the final word from every sufficiently early state. Each heat bath preserves the desired joint law. Starting in equilibrium and sending the starting time to minus infinity proves exactness. The clause-private and ternary native conditionals then reconstruct the full indexed perfect matching. All integer bit lengths and the cost per candidate are polynomial in the printed size for fixed \(\beta\). The resulting full reverse second moment is one. [Complete history argument and restoration of registers](perfect-matching-completion-with-mostly-inactive-clause-guards.md#exact-factorization-at-a-supplied-guard-word)

## Making a signed two-site interaction with actual inactive rows

For a nonempty mask \(S\), put
\[
 R_S=\frac{\prod_{x:\langle S,x\rangle=1}I_x}
           {\prod_{x:\langle S,x\rangle=0}I_x}.
\]
The parities are over \(\mathbb F_2\). For \(S=1\) the first unequal coefficient of the two products is \(36d\); for \(S=3\) it is \(50d^2\). Their coefficient sums are \(P^4<2^{116}\). For leading order \(j\) the unused terms in the difference cost at most \(2^{117}d^{j+1}\), and the denominator is between \(1\) and \(1+2^{116}d\). In particular
\[
       35d < R_1-1 < 37d,\qquad 49d^2 < R_3-1 < 51d^2.
\]
Mask 1 uses the first named literal and mask 3 uses the first two. Complete the triple with distinct new filler names. Print all eight sign translates once, followed in multiplicity by \(K\) copies of the four sign translates with parity \(1-p\) on \(S\). When each occurrence ring takes a constant value, this packet has exactly two weights, independent of its fillers. The weight at selected parity \(p\) is \(R_S^K\) times the other. Every individual row is a signed proper three-variable clause. All multiplicities are positive integers. The two-site coupling avoids the \(d^3\) cost of the pure three-site contrast.

Take a connected proper bounded-degree gap input with \(m\) clauses, \(n\le3m\) used names and maximum old degree \(D_0=3{,}571{,}320\). The published randomized reduction has perfect satisfiability on YES and with probability at least \(3/4\) has loss strictly greater than \(3m/32\) on every word on NO. Old names may first be numbered consecutively. [Complete bounded-degree input and both promises](the-folded-sat-gap-with-a-public-fixed-width-pauli-realization.md)

In one original clause let \(a,b,c\) be its literal falsity bits. Give it one new logical bit \(z\). Its quadratic cost satisfies
\[
 E=ab-2az-2bz+3z+zc\ge abc,\qquad E(a,b,c,ab)=abc.
\]
For example at \(z=0\) the cost is \(ab\), and at \(z=1\) the four possibilities for \((a,b)\) cost \(3+c,1+c,1+c,c\). For old raw spins \(r_v=(-1)^{x_v}\) and polarity signs \(u,v,w\) equal to \(+1\) at a positive literal, the exact expansion on its three names \(A,B,C\) and its private \(Z\) is
\[
 4E=4-u r_A-v r_B+w r_C-3r_Z
       +uv r_A r_B+2u r_A r_Z+2v r_B r_Z-w r_Cr_Z.
\]
For each of the eight terms \(c_i\chi_i\), print a packet preferring odd parity when \(c_i>0\) and even otherwise. With \(\Lambda=1024\), take
\[
       H_i=2\Lambda|c_i|,\qquad
       K_i=\left\lceil H_i/(R_S-1)\right\rceil .
\]
Writing \(h=R_S-1\), the true log contrast is in \([K_i h/(1+h), K_i h]\) by the elementary logarithm bounds. Its distance from \(H_i\) is at most \(\max(h,H_i h)<1\). These estimates are in natural logarithms. They price differences between assignments, so the common scalar for each packet cancels.

Each of the \(n+m\) logical names also has its native gate fixed to guard value zero. In common units this gate weighs \(1+d+d^2\) at zero and \(2d+d^2\) at one. Its log odds for zero differ from \((\beta-1)\log2\) by at most \(2d\). For each logical name add a unary packet favoring one, with target \(H=(\beta-1)L_\beta\), where
\[
       L_\beta=2\sum_{j=0}^{\ell-1}\frac{1}{(2j+1)3^{2j+1}},
       \qquad \ell=\operatorname{bitlength}(\beta)+2 .
\]
The positive series for \(\log2=2\operatorname{atanh}(1/3)\) gives \(\beta(\log2-L_\beta)<1/16\) by geometric summation. Here too \(Hh<1\) uniformly for \(\beta\ge128\). With the same rational ceiling rule, the residual gate log odds have magnitude less than two. The gate of every filler favors zero and is left in its original form.

There are at most \(n+m+12m+2(n+m)\le24m\) names after including all fillers. A filler belongs to just one packet, including all its repetitions. Each old occurrence contributes to at most three packet families and each old logical name has one additional gate calibration. A private \(Z\) has at most five packet families. The bounds above give \(K\le256d^{-2}\) for every family, including the unary calibration since \(\beta d\le1\). Each family thus adds \(8+4K\le1032d^{-2}\) occurrences per participating name. The maximum degree is bounded by \((3D_0+1)1032d^{-2}<2^{35}d^{-2}\). Every degree is even and at least eight. The pair packets connect all four logical names of each clause and every printed row connects its fillers, so connectedness is preserved. The writer streams the complete ordinary signed list in \(O_\beta(m)\) rows; the native matching printer is polynomial in that explicit list. This is a fixed-temperature reduction. Even a one-clause fixture has a 522-bit row count at \(\beta=256\). [Literal row generator and positive integer multiplicities](../experiments/inactive_matching_guard_degree_scale.py)

## Integrating nonconstant copies and verifying the output

Read each old bit at its variable-gate copy. This bit is available by inverting the indexed matching readout and split encoding. A ring of even occurrence degree \(D\ge8\) has \(D+1\) bits. Its integrated wire at strength \(D/2\), in common units and with \(q=d^{D/2}\), is
\[
 W=\begin{pmatrix}1+q+q^2&1+2q\\2q+q^2&1+q+q^2\end{pmatrix}.
\]
Every nonconstant cyclic word contains a \(1\to0\) edge, costing at most \(3q\) relative to the common diagonal. Each of the other \(D\) edges costs a ratio at most two. With arbitrary exterior copies fixed, changing the whole ring from its constant word can change each of its \(D\) inactive clause factors by a ratio at most \(1+Pd<2\). The chosen readout fixes the variable-gate weight exactly. The sum over nonconstant words with this readout relative to its constant word is at most
\[
        2^{D+1}\cdot 3d^{D/2}\cdot 2^D\cdot 2^D
        \le 2^{3D+4}d^{D/2-1}\le 2^{-10D}.
\]
The last inequality holds even at \(D=8,\beta=128\). This is uniform under arbitrary boundary values on neighboring rings. Sum one ring at a time while retaining the readout bits of every ring. The mass of each projected word lies between its constant-ring weight and this weight multiplied by \(\prod_v(1+2^{-10D_v})\le2^{24m}\). This is where the true native equality strengths are used. [Directed wires in the actual print](../experiments/binary_guard_marginal_on_reordered_matching_covers.py)

On YES, take one satisfying old assignment, \(z=ab\) in every clause and all fillers zero. Its constant-ring weight lower bounds the entire partition. Compare any projected word failing the original strict cutoff to this single word. Its sum of quadratic costs is at least \(3m/32\). Across the \(8m\) clause packets the rounding error in log differences is at most \(8m\), and the \(n+m\) compensated logical gates add at most \(8m\). All filler changes cost nonpositive log differences. Thus the constant-ring log ratio is at most \(-4\Lambda(3m/32)+16m=-368m\). Count at most \(2^{24m}\) projected words, and include the nonconstant-ring factor above. The resulting YES failure probability is at most \(2^{48m}e^{-368m}<e^{-300m}\). All private choices have been integrated in the numerator and denominator.

A sampler within total variation \(1/3\) therefore returns a passing original word with constant probability on every YES print. More generally if \(C=\sum \pi^2/Q\), the chance under \(Q\) of an original pass is at least \((1-e^{-300m})^2/C\). This argument accepts arbitrary physical completions and tail behavior. Amplify independent trials within each print before applying the original one-sided randomized reduction. On each successful NO reduction every reported old word fails the original verifier. On YES the sampler premise gives high acceptance. Polynomial-time implementation on all inputs therefore decides SAT in BQP. The efficient exact sampler proved above supplies this premise through \(d^{-2}/128\); acquisition on every high-degree reduction output remains open. Under the additional premise \(P=\mathrm{BQP}\) a general positive acquisition theorem at the upper degree would imply \(P=NP\).

For any supplied gate-copy word, including the AND and filler names, the high-degree print now has exact full conditional sampling and deterministic relative single-word counts. A gate-word proposal pays exactly its marginal reverse moment when paired with this completion. [All-degree completion](full-matching-completion-from-one-gate-copy-per-old-name.md)

At each fixed original SAT assignment this compiler now admits exact sampling of every remaining physical register and deterministic relative approximation of its individual unnormalized weight. The original-input proposal determines the attainable full reverse moment. [Sampling after only the original SAT pins](full-inactive-matching-sampling-from-only-the-original-sat-pins.md)

## Checks at the actual temperature

The checker independently reconstructed all 29 coefficients of each of the eight positive clause tables by radix extraction, verified the coefficient sums and evaluated them with a separate literal contraction at five inverse temperatures. All seven parity products were tested at three temperatures. It checked 256 individual low-degree outer weights, four complete clamped partitions and 64 resolutions of forced positive-probability marked maps. Eight complete draws included cyclic occurrences and a three-row signed input.

Four finite signed packets exercised all eight grounded words at \(\beta=256\); their 32 exact microscopic weight ratios agreed with their prescribed parity contrasts. Four complete native matchings restored the chosen original gate word at the physical decoder. The checker summed 1,020 nonconstant lane assignments, including fixed nonconstant neighbors. For the full-temperature compiler it used the exact integer multiplicities and certified log intervals, scoring 4,112 logical assignments on the one-row, eight-row YES and eight-row NO fixtures. The optimizing old words lost respectively zero, zero and one of the original clauses. The astronomical repeated lists were checked in compressed form. Literal complete matchings were drawn on the finite packets. The earlier mostly-inactive sampler regression also passed. [Executable controls](../experiments/check_inactive_matching_guard_degree_scale.py)

In pinned Lean 4.19.0, the private minimization and expansion for every original signing are axiom-free. Four integer budget lemmas use only \(\mathtt{propext}\) and \(\mathtt{Quot.sound}\). The sampling and complexity theorems use the argument above. [Formal identities](../lean/InactiveGuardDegreeScale.lean)
