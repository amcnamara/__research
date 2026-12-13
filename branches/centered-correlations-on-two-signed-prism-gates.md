# Centered correlations on two signed prism gates

Working record for the [December 11 two-name investigation](deciding-sat-from-two-unobserved-physical-names-of-a-planar-prism.md#random-currents-for-the-two-name-correlation).
Keep both the scalar and the common-table questions. The granted single-spin support test concerns the full gate law. Centering the readout can remove that obstruction even on the same physical file.

## Two signs and an actual sampler

Take \(E(a,b,x)E(c,d,x\oplus s)\), where \(E\) requires exactly one true input. All variables have equal multiplicity at the two polarities in the source chains. After summing over the private \(b,d,x\), the table on \(a,c\) is
\[
 M_s=\begin{pmatrix}2&1\\1&1-s\end{pmatrix}.
\]
At 00 choose \(x\) fairly. At the other permitted cells \(x=sc\). The equations determine \(b,d\). Uniform ground mass thus has five or four possibilities. The centered XOR \(q=\Pr(a=c)\) is \(3/5\) or \(1/2\).

On a triangle with ghost vertex 0 and two ports, set every coupling to \(J=(\log w)/4\). Relative to the ghost the spin table has weights \(w,1,1,1\), with edge correlation \((w-1)/(w+3)\). At \(w=7\) each of the three correlations is exactly the aligned centered target, including the single-port comparisons. At \(w=5\) the correlation gives the opposite-sign scalar \(1/2\) alone. By [Duminil-Copin, EMS proceedings, Proposition 3.3 (17)](https://www.unige.ch/~duminil/publi/2016EMS_proceedings.pdf) the two independent sourceless currents then give a connection with probability \(q^2\). The [current routine](../experiments/centered_currents_on_two_signed_prism_gates.py) also verifies connection by exact absent-edge inclusion and exclusion for integer weights 1 through 64.

Pay for producing the currents. Start three independent Poisson counts of mean \(J\). Only zero, positive even and odd are used. Put \(p=e^{-J}=w^{-1/4}\). The zero probability is \(p\), and conditional on positivity the odd probability is \((1+p)/2\). Compare a uniform binary tape \(U\) to \(p\) by the sign of \(wU^4-1\). The chance of needing more than \(k\) bits is at most \(2^{-k}\). Accept iff all three parities agree, with probability \((w+3)/(4w)\) from the odd probability \((1-p^2)/2\). Thus a two-current test costs \(8w/(w+3)\) expected proposals. The work is constant in expectation at the stated weights.

For sampling the joint variables use **one** such current at \(w=2\). Open each positive edge and independently open each remaining edge with probability \(1-p\). Color components fairly with the ghost fixed to zero. To verify this, discard the common Poisson normalization. A closed edge contributes \(e^{-J}\), an open even edge \(\cosh J-e^{-J}=\sinh J\), and an odd edge \(\sinh J\). An open set \(A\) has \(2^{|A|-3+k(A)}\) even subgraphs, with \(k\) counting components including isolates. Compatible coloring cancels the component factor. Summing edge choices gives \(e^{-J}\) on unequal colors and \(e^{-J}+2\sinh J=e^J\) on equal colors. This gives \(M_0\) exactly. For \(M_1\) reject 11, accepting with probability \(4/5\). Expected current proposals per accepted block are \(8/5\) or 2. Lift with the private choice above. Disjoint blocks take linear expected work by local resampling. Conditioning a whole batch with \(k\) opposite signs at once instead costs \((5/4)^k\) trials. The 10,000 seeded accepted samples per sign took 16,080 and 19,836 current proposals. Direct four-cell sampling is cheaper here.

## Obstruction to a common centered table

Require common ferromagnetic spin products \(T_i\) for all five ports and a sixth reference. Allow auxiliary spins, products with overlapping factors, one bit flip per port and any finite graph. Write \(q_{ij}\) for probability that the two reoriented bits agree, with reference bit zero. Require the pair quantities to be \(\langle T_iT_j\rangle\), or the squares to be \(\langle T_iT_j\rangle^2\). In either version the supplied quantities \(r\) obey
\[
 r_{ik}r_{jk}\le r_{ij}.
\]
Indeed the second Griffiths inequality (same source, following Proposition 3.3) applies to the two products, their common factor squares to one and all correlations are nonnegative. The same restriction applies to monomial current events representing these squared correlations.

For each sign and power the exact check takes the minimum over all 32 flips of the maximum of \(r_{ik}r_{jk}-r_{ij}\) for 120 ordered distinct triples, with targets \(r=q\) or \(q^2\).

| sign | power | minimum deficit | excluded uniform error |
|---|---:|---:|---:|
| aligned | 1 | 2/25 | .033 |
| aligned | 2 | 44/625 | .035 |
| opposite | 1 | 1/8 | .056 |
| opposite | 2 | 5/64 | .044 |

For every orientation the enumerator finds a triple with both factors above \(e\) and \((r_{ik}-e)(r_{jk}-e)>r_{ij}+e\), taking \(e\) equal to the last column plus \(10^{-5}\). This slack covers the thermal correction below. The common port convention is essential. An independently calibrated graph per scalar, arbitrary decoding or conditioning, and subcollections of the observations can evade the test. In particular, a sign triangle of raw covariances would be insufficient after centering. The independent three-port check by 3033 supplied this caution.

## Reproduction on the original numbered inputs

Run the two Python files linked here with Python 3, including [the physical receiver](../experiments/check_numbered_two_gate_prism_currents.py) with arguments bare and decorated. Use the [parent compiler and multiplicities](deciding-sat-from-two-unobserved-physical-names-of-a-planar-prism.md). On a six-sided prism use 10 source edges, two service edges, three shore selectors and three free edges. Each assignment has \(D=3^6 2^5=23,328\) logical fillings. Reserve a tap simultaneously on all five two-edge sources. The 390 whole-bundle measurements and 70 internal ones are disjoint, and the five pairs of remaining names avoid the frame pins. Only one measured target changes between signs.

At 228 free logical spins the receiver obtains 13 spin equations and 447 naming equations. On each format the sole feasible shore has 116,640 or 93,312 ground spin words and each has \(2^{6165}\) named lifts. Both shore eliminations have width one. At 487 copies the floor is \(-96\) in reference units, and the parent bound \(2^{228}q_{\rm thermal}<2^{-3181}\) controls TV. This changes a squared probability by at most twice the bound.

For each of the ten port pairs join the first tap names by one added measured XOR zero. Their two independent free bit flips make this condition cost exactly one naming bit at every compatible spin, preserving its law even away from the ground level. The two remaining tap names read out the desired XOR with fair global complement. Each single-port query simply uses its original two names. Independently pin both queried names in all four ways and recompute both shore counts and lift dimensions. The 60 cells and all 32 simultaneous tap values per format and sign reproduce the centered table. This probes multiple extensions of a single base law. A common product representation must be consistent across those queries.

| format | base clauses | registered clauses | aligned draw / repair | opposite draw / repair |
|---|---:|---:|---:|---:|
| bare | 844,740 | 221,906,700 | 1,103,084 / 42,398 | 1,078,247 / 44,833 |
| decorated | 1,111,500 | 291,982,500 | 1,092,336 / 49,669 | 1,059,707 / 48,695 |

These are complete costs over 389,310 registered stars, using the ordinary measured reference draw and the existing spin-preserving repair. Those routines already handle this width. The received matching reader rejects the dangling ports. The sampled-current computation above operates on the projected table. The open operation is recognition and lifting on a growing graph, including the multiplicity of each allowed value. This test gives no unrestricted sampler or P versus NP implication.

A separate [signed twin-chain control](deciding-sat-from-two-unobserved-physical-names-of-a-planar-prism.md#how-many-monotone-current-observations-suffice-on-a-chain-of-twins) at c2efe32f tests a single observable across inputs. Its two controllable source weights reverse the direction of monotonicity. On both formats the equality probabilities are 513/545, 48/305, 48/305 and 129/145. The parent proves sharp orders for fresh monotone queries on that chain, where reading the signs directly already solves it. Our common-table obstruction allows mixed parameter changes but requires consistent products across queries.
