# Sixteen classical tag checks can beat every affine list

On a growing family of connected printed sources, \(b=k/4\) coherent indexed sign reads and sixteen classical candidate checks suffice for an exactly uniform witness with zero guide draws. Every reporter whose all-negative list lies in a four-dimensional binary affine flat needs \(2^{\Omega(k)}\) expected guide draws on some hidden signing at the same hard budgets. The lower bound allows the flat, measurement, check order and stopping rule to depend on the transcript. More generally it holds when every such list can be distinguished by some fixed set of five coordinates chosen for that transcript. A list of a center and fifteen single-bit neighbors gives the upper bound. The positive-check rule and the guide are the same on both sides. [Printed witness and guide model](one-hidden-witness-on-identical-nonaffine-scopes.md) · [Universal optimum with four checks](four-classical-checks-after-coherent-sign-interrogation.md)

At 700 printed signs and 175 coherent reads the expected face-list price exceeds \(2^{121}\) guide draws. At 2,756 signs and 689 reads it exceeds \(2^{508}\). Both sources use an explicit connected proper code, its actual integer dimension and the registered guide weight. The same finite floors hold for a single retained original report in the exactly calibrated microscopic target under the hard restrictions below.

## The hit probability available to affine lists

The hidden tag is \(J\in\{0,1\}^k\). Each checked classical candidate tests whether its one designated tag equals \(J\). Outputting the exceptional witness \(v_J\) requires a positive check or an actual arrival from the independent guide of weight \(e\). Other valid outputs are the public common code \(H\). Put \(M=|H|+1\) and \(p=1/M\).

Write \(V(n,b)=\sum_{i=0}^b\binom ni\), interpreting out-of-range coefficients as zero, and \(N=2^k\). In a transcript with every equality forced negative, suppose at most sixteen candidate tags can be separated by five coordinates. Pad a smaller separating set if necessary. A vector supported on these tags, after fixing the outside Walsh frequency, is supported on at most sixteen of the 32 five-bit values and keeps its original norm. Its degree-zero projection has squared norm fraction at most \(1/2\) by Cauchy–Schwarz. A positive-degree cutoff gives at most one. The partial Walsh identity on \(k-5\) outside coordinates and Pascal's identity yield the bound
\[
 h_F=2^{-(k-4)}V(k-4,b).
\]
The adjoint statement bounds the fraction of any degree-\(b\) transcript amplitude on the checked list. A four-dimensional affine flat has four pivot coordinates distinguishing every element. The bound therefore also applies to all its subsets. Ordinary four-coordinate faces attain it by interrogating the other \(k-4\) signs and testing every completion.

Force all guide requests to return common words until the first true arrival. These common draws carry no information about \(J\). Summing the projection bound on the forced-negative transcripts gives mean certification probability at most \(h_F\) before true arrivals, even with quantum memory between successive classical checks. The expected number of true arrivals is \(e\,\mathbb E T\), where \(T\) is the stopping time in guide draws. Consequently an exactly uniform reporter on every hidden signing has \(\max_J\mathbb E_J T\ge(p-h_F)_+/e\). For the face-list class the ordinary face and the stopped correction attain this value on each \(J\). [Forced transcripts and exact guide correction](four-classical-checks-after-coherent-sign-interrogation.md#the-four-point-projection-bound)

## An integer-amplitude star circuit

Use the fixed list \(S=\{0,e_1,\ldots,e_{15}\}\) and translate it by one measurement. For a frequency mask \(R\) of weight at most \(b\), set
\[
 a_R=\sum_{s\in S}(-1)^{R\cdot s}=16-2|R\cap[15]|.
\]
These signed integer amplitudes admit an exact preparation with Hadamard and reversible classical gates. First prepare a uniform mask in the degree ball in superposition by reversible binomial ranking and rejection of binary ranks above its volume. On a separate four-bit uniform register retain \(u<|a_R|\), insert the sign of \(a_R\), apply the four Hadamards, and retain zero. Uncompute the comparator scratch. The two tests together multiply the amplitude on \(R\) by \(a_R/16\). Repeat the whole preparation on a miss. Both tests precede the first oracle read. Their joint success probability, conditional on the uniform degree ball, is given explicitly below.

Use the \(b\) indexed phase slots to attach \((-1)^{R\cdot J}\), placing a no-phase answer in idle slots. Apply the full Walsh transform and measure \(y\). Test the sixteen words tagged by \(y\oplus S\) in a random cyclic order. The hard check budget is sixteen, and the mean conditional on running the routine is \(16-15h_S/2\) when its hit probability is \(h_S\).

Let \(K_d=\sum_{|R|\le b}(-1)^{R\cdot z}\) for any word \(z\) of weight \(d\), and write \(D=V(k,b)\), \(A=\binom{k-1}{b}\), \(B=A(k-1-2b)/(k-1)\). These are \(K_0,K_1,K_2\), since the generating polynomial for a nonzero distance, summed through \(b\), gives \(K_d=[x^b](1-x)^{d-1}(1+x)^{k-d}\). The unnormalized measured amplitude at error \(z=y\oplus J\) is \(\sum_{s\in S}K_{|z\oplus s|}\). It equals
\[
 c=D+15A\text{ at the center},\qquad l=D+A+14B\text{ at each leaf}.
\]
Summing the squared initial integer amplitudes gives \(W=\sum_R a_R^2=c+15l\) by expanding the pair sum over \(S\). Hence, exactly on each hidden tag,
\[
 h_S=\frac{c^2+15l^2}{NW},\qquad
 \Pr(\text{accept the frequency preparation})=\frac{W}{256 D}.
\]
The achieved hit is rational. The reporting coin on an instance with \(h_S\ge p\) runs the circuit with probability \(p/h_S\). On success emit the checked native word, and otherwise draw a fresh uniform common word. This yields mass \(p\) for every valid word with zero guide calls.

For the numerical controls the unqueried frequency amplitudes, every signed phase layer and the successive Walsh measurement weights are integers. Measuring each output bit uses the sums of squares after combining pairs of coefficients with plus and minus signs. The sparse state-vector reference takes \(O(kV(k,b))\) arithmetic operations up to polynomial indexing costs. The quantum circuit uses polynomial gate work per attempted preparation and \(b\) signed reads. The state-vector cost is relevant only to the classical reproduction. [Finite circuit, exact hit and dimension test](../experiments/sixteen_tag_stars_after_coherent_reads.py) · [Signed interrogation circuit](certifying-one-hidden-witness-after-coherent-sign-reads.md#the-best-checked-tag-and-its-circuit)

## An actual finite threshold crossing

Take the connected seven-cell XOR chain as the common base. Its 15 sites have dimension eight. Printing 22 tag cells gives 147 named raw bits and 527 proper clauses. At \(b=3\), \(D=1794,\ A=1330,\ B=950,\ c=21744,\ l=16424\). The following inequalities include the exact target denominator:
\[
       Nh_F=15808
       <\frac{4194304}{257}=Np
       <\frac{188292424}{11171}=Nh_S .
\]
The two preparation tests accept with probability \(11171/19136\). At the original \(e=9/257^2\) every face-list reporter pays at least \(528649/589824\) expected guide calls on some tag. The star reporter pays zero. Its checks use the candidate's actual full named word in the printed formula. A literal scan costs at most sixteen times the source row count per invocation. A private checker that caches the \(k\) tag-dependent literals can use at most \(k\) distinct literal reads while returning only classical equality bits. These literal costs are separate from the coherent cap.

## A bounded-gap sequence of growing prints

Set \(k=4t\), \(b=t\). For a uniform mask in the degree ball its weight divided by \(k\) tends in probability to \(1/4\). Indeed the ratio of two successive binomial levels going downward from \(t\) is at most \(t/(3t+1)<1/3\). At fixed distance from the top the limiting ratio is \(1/3\). Hypergeometric probabilities on any fixed number of coordinates then converge to independent Bernoulli \(1/4\) probabilities. This gives
\[
 \frac{A}{D}\longrightarrow\frac12,\qquad
 \frac B D\longrightarrow\frac14,\qquad
 \frac{Nh_F}{D}=16\,\Pr(R\text{ misses four fixed coordinates})
       \longrightarrow\frac{81}{16}.
\]
Thus \(c/D\to17/2,\ l/D\to5,\ W/D\to167/2\). In particular
\[
 \frac{h_S}{h_F}\longrightarrow\frac{14312}{13527}>2^{1/16},
 \qquad \frac{W}{256D}\longrightarrow\frac{167}{512}.
\]
The strict comparison follows by raising the rational to power 16. The native star uses bounded expected preparation attempts along this sequence.

The target mass must be \(1/(2^d+1)\) for an actual code dimension \(d\). Put \(r_t=-\log_2 h_F(4t,t)\) and \(d_t=\lfloor r_t\rfloor\). The ratio \(V(4t-4,t)/\binom{4t-4}{t}\) tends to \(3/2\) by the same downward-level argument, with a uniform geometric majorant for large \(t\). The exact consecutive top binomial ratio therefore gives
\[
 \frac{h_F(4t+4,t+1)}{h_F(4t,t)}
 \ \longrightarrow\
 \lim_{t\to\infty}
 \frac{(4t-3)(4t-2)(4t-1)(4t)}
 {16(t+1)(3t-3)(3t-2)(3t-1)}=\frac{16}{27}.
\]
In particular \(r_t/t\to\alpha=\log_2(27/16)\) and, for each fixed \(j\), \(r_{t+4j}-r_t-4j\alpha\to0\). The phase step of \(4\alpha\) modulo one is
\(\delta=\log_2(3^{12}/2^{19})\). Exact integer powers give \(1/64<\delta<1/32\). The points \(j\delta\bmod1,\ 0\le j\le64\), leave gaps at most \(\delta\), since the sequence already traverses one full turn before the last step. The finitely many errors in \(r_{t+4j}-r_t-4j\alpha\) are uniformly \(o(1)\). Aim at \(5/128\), the center of the interval \([1/64,1/16]\). The nearest unperturbed point is within \(\delta/2<1/64\), and the interval half-width is \(3/128\). Thus every sufficiently late block of 257 consecutive \(t\)'s contains one with
\[
                 1/64\le r_t-d_t\le1/16 .
\]
The test uses only rational powers of \(2^{-d_t}/h_F\), so a family generator can select these integers without approximating logarithms.

For every sufficiently large selected \(t\), take a connected \(d_t-1\)-cell XOR path. Its common dimension is \(d_t\), and it has \(2d_t-1\le k\) sites since \(d_t/t\to\log_2(27/16)<1\). Print its \(k\) tag cells as on the finite example. The number of raw rows is \(22k+6d_t-5\), linear in \(k\). At \(p_t=1/(2^{d_t}+1)\),
\[
 \frac{p_t}{h_F}=\frac{2^{r_t-d_t}}{1+2^{-d_t}}
 \ \in\ [2^{1/128},\,2^{1/16}]
\]
for all sufficiently large members. Both margins are uniform. The star gives exact zero-guide output, while the affine or five-coordinate-separable class needs at least
\[
  \frac{(1-2^{-1/128})p_t}{(d_t+1)p_t^2}
          =\Omega(2^{d_t}/d_t)=2^{\Omega(k)}
\]
expected guide calls on some hidden signing. This is an algorithmic separation at fixed list size. The optimum over unrestricted sixteen-element lists is open.

## The retained microscopic report

An exactly uniform witness source feeds the established full sampler at every fixed retained degree, with polynomial expected native work and a constant expected number of witness calls. The star supplies all such calls with zero guide draws. The hard quantum and classical check budgets apply to each raw witness call.

There is also a lower bound for a reporter constrained to one hard-budget list per complete output. Suppose reporting original word \(v_J\) still requires a positive classical check or a real guide arrival and downstream completion retains the reported originals. The calibrated physical mass of \(v_J\) is at least \(p/(e^\eta+\zeta)\), where \(\eta=o(1)\) bounds the log-weight variation over maximizing fibers of equal size and \(\zeta\le e^{-16m}\) accounts for the off-maximum mass at program length \(m\). The same forced-transcript proof gives mean guide price at least \([p/(e^\eta+\zeta)-h_F]_+/e\). This is exponential on the selected sequence. The guide lower bound here prices exact reporting of the named rare word. [Balanced conditional fibers and microscopic sampler](completing-uniform-witnesses-on-the-balanced-physical-template.md) · [Physical mass of the printed tag](certifying-one-hidden-witness-after-coherent-sign-reads.md#robustness-in-the-complete-physical-target)

| Signs | Common dimension | Original rows | Floor of binary log guide lower bound, witnesses | Floor for retained full output |
| ---: | ---: | ---: | ---: | ---: |
| 700 | 134 | 16,199 | 121 | 121 |
| 816 | 156 | 18,883 | 143 | 143 |
| 932 | 178 | 21,567 | 164 | 164 |
| 1,064 | 203 | 24,621 | 189 | 189 |
| 1,196 | 228 | 27,675 | 213 | 213 |
| 1,936 | 368 | 44,795 | 353 | 353 |
| 2,100 | 399 | 48,589 | 384 | 384 |
| 2,756 | 523 | 63,765 | 508 | 508 |

The reproducer reconstructs the actual common code, plants and verifies true and false named words, and evaluates the original calibration on these eight source sizes. For the complete-output column it uses \(\eta<2^{-16}\), \(\zeta\le2^{-16}\), and \(1/(e^\eta+\zeta)\ge1-2^{-15}\). The finite circuit checks actual addressed signs, every error-weight orbit, forced sixteen-check orders, and zero-guide corrected native witnesses. The project's conditional complexity implication remains open. [Native tests and rational certificates](../experiments/check_sixteen_tag_stars_after_coherent_reads.py)
