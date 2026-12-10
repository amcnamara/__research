# The cover distribution in a measured planar SAT prism

The signed prism construction of 4ed4465b gives a polynomial reduction from three-dimensional matching to sampling the named SAT exterior conditional on specified pins and XOR measurements. On a YES instance **every configuration decoding to a noncover costs at least two extra energy units**. Each logical spin assignment has the same number of named exterior lifts. A sample within total variation \(1/3\) of the conditional distribution therefore suffices for a randomized polynomial-time decision, provided such a sampler is available in polynomial time. Different exact covers can have different probabilities. [Source compiler](../experiments/measuring_supported_affine_codes_on_planar_sat_ornaments.py) · [Independent enumeration](../experiments/check_cover_probabilities_of_measured_sat_prisms.py) · [Karp, Three-Dimensional Matching, problem 17](https://www2.seas.gwu.edu/~simhaweb/champalg/tsp/papers/KarpOriginal.pdf)

## From arbitrary selected triples to a feasible measured word

Let the three shores have \(b\) elements each and let \(t\) be the number of listed triples. The \(W=t+3b\) charged coordinates are the triple indicators and a private singleton at each element. Each element demands odd parity of all its selected incidences, including its singleton. Longer XORs are decomposed into equations of arity at most three, each newly introduced prefix bit having zero energy cost. For every subset of triples the singleton at \(v\) is \(1\) XOR the parity of its selected incident triples. The prefix bits are uniquely determined in the order the equations introduce them. This gives exactly \(2^t\) feasible feature words, including the all-singleton choice. Write \(f\) for the number of prefix bits.

If a word uses \(s\) triples and \(d\) singletons, the sum of incidences is \(3s+d\ge 3b\). Thus its charged weight \(w=s+d\) is at least \(b\). Equality requires \(d=0\) and one incidence at every element. Summing all \(3b\) demands modulo two gives \(w\equiv b\pmod 2\). Consequently every feature word other than an exact cover costs at least \(b+2\). This includes **every** feasible feature word on a NO instance.

## Exact physical multiplicities

Use the even cubic prism with \(n\) old vertices and \(m=3n/2\) old edges. Its expansion has \(N=n+12m\) logical spins. Each occupied column uses two distinct interiors of a single old edge, and different columns use different edges. With the homogeneous field, the minimum interior energy at endpoints \(a,c\) is \(-5+ac+y\) on a charged column of value \(y\), and \(-5+ac\) on an auxiliary or unused edge. Enumerating the 4,096 actual interior assignments at each of the four boundaries verifies this for either value of a charged or auxiliary bit. In particular a prefix carry of one has no energy penalty. [Numbered edge construction and original local kernel checks](../experiments/check_exact_cover_on_measured_planar_sat_prisms.py)

After optimizing the interiors at fixed features, the old endpoint contribution is \(e(S)-|S|\), where \(S\) is the set of old vertices assigned one and \(e(S)\) counts its induced edges. If \(|S|>n/2\), summing the three incident edges on both vertex sets gives \(e(S)\ge 3(|S|-n/2)\). If \(|S|\le n/2\), the value reaches \(-n/2\) only for an independent set of size \(n/2\). Its complement is also independent by regularity. The prism is connected and bipartite, so precisely its two shores attain this value. The exact minimum conditional on any feasible feature vector is therefore \(-5m-n/2+w\).

Fix one of these shores and orient each old edge in its actual ornament order. Let \(a\) count the selected charged columns with endpoint pattern \(01\) and let \(h\) count the auxiliary ones. At unlike endpoints, an unused edge or a charged zero has three minimum fillings. A charged one has six fillings at \(01\) and two at \(10\). An auxiliary zero or one has respectively one or two fillings at either boundary. The opposite shore exchanges \(a\) and \(w-a\). Summing the two products gives the exact number of minimizing logical assignments for this feature vector,

\[
 g(y)=3^{m-f-w}2^{h+w}\bigl(3^a+3^{w-a}\bigr).
\]

Each logical spin is the measured signed parity of a different free bundle of thirty Boolean sites. The remaining bundles are physically pinned and every extra observation involves whole free bundles. Hence each logical configuration has exactly \(2^{29N}\) named exterior lifts, at every energy. Pivot and private names are determined by a separate completion when scoring SAT clauses. The target distribution here is the measured **exterior** reference.

## Error budget and polynomial decoding

Let \(k\ge1\) be the number of covers. For the registered repetition \(R=2N+31\) write \(\theta=w_0^R\), with \(0<w_0<1/2\) the last-cell weight. An assignment at excess energy \(d\) has relative weight \(\theta^d\). Put \(G=\sum_{y\text{ cover}}g(y)\). The number of logical configurations over noncovers is exactly \(B=(2^t-k)2^{N-W-f}\), since every pair used to measure a feature is disjoint. Bounding all their weights by \(\theta^2\) and counting just the cover grounds in the denominator gives

\[
 \Pr(\text{cover})\ \ge\ \frac{G}{G+B\theta^2}\ \ge\ \frac{1}{1+2^N\theta^2}\ >\ 1-2^{-3N-62}.
\]

For the true probability \(p\) of this event, the lowest probability over all output laws within total variation \(\delta\) is \(\max(0,p-\delta)\) when a noncover output exists. The lower bound is the definition of total variation. Equality follows by transferring that much mass from cover outputs to one noncover. The same bound suffices if only the decoded triple marginal is close. On a NO instance the original verifier rejects every proposed triple list. For \(\delta=1/3\) the one-draw YES probability exceeds \(1/2\); for any fixed \(\delta<1\), repetition and handling the finitely many small sizes gives the usual one-sided guarantee. The explicit sampler hypothesis would imply \(\mathrm{NP}=\mathrm{RP}\) for a classical randomized polynomial-time sampler and \(\mathrm{NP}\subseteq\mathrm{BQP}\) for a quantum polynomial-time sampler.

The compiler uses \(O(t+b)\) columns, original edges and logical spins. The repeated file has \(O(NR)\) pivots, a fixed number of short clauses per pivot, and \(O(NR\log(NR))\) bits in a binary-index serialization. Each measurement names at most 180 original sites. The reduction stores its own signed site numbering and reads two bundle parities per selected triple. It verifies the returned triple list against all the old elements in polynomial time. Neither the sampler's implementation nor the reduction's decoder needs a solution supplied in advance. Conditioning on the supplied evidence is part of the sampling interface.

## A measurable bias between exact covers

On two sites per shore with the four triples \(024,025,134,135\) in order, use a four-rung prism. The only covers select columns \(\{0,3\}\) and \(\{1,2\}\). Their respective logical ground counts are **1,417,176** and **2,361,960**. The zero-temperature probabilities are \(3/8\) and \(5/8\). At positive temperature the mass outside all ground states is at most \(2^N\theta/G\), so a discrepancy of at least \(1/8-2^N\theta/G\) from uniform cover sampling survives at the registered strength.

An independent calculation sums products over every old endpoint assignment. It recovers these two counts and reproduces the source's YES and NO floors \(-94,-92\) with 688,747,536 and 2,505,567,168 logical grounds respectively. Enumerating all 256 two-site input families and their 6,561 selected subfamilies also checks the two-unit gap, with private singletons and all carries included. [Executable cover and multiplicity checks](../experiments/check_cover_probabilities_of_measured_sat_prisms.py)

## Reading the fixed signs and the complete words

At 389,310 pivots the original files have 221,906,700 bare or 291,982,500 decorated clauses after repetition. For each verified minimum we constructed an attaining interior independently from the actual edges, drew a uniform named lift **at that specified logical assignment**, and repaired a second word at precisely the same spins. We inverted every exterior sign from both complete words, checked the original pins and the physical XORs, and read the selected triples in the input's order. Every representative microscopic clause was evaluated literally. Its private names identified its source triple and exactly how many fresh copies had the same bits. A control reversed the uniquely true literal on one copy and produced one extra failure. [Word reconstruction and grouped score on both numbered layouts](../experiments/check_signed_cover_samples_on_original_sat_prisms.py)

| Measurement | Chosen triple columns | Weight | Bare lift / repair | Decorated lift / repair |
| --- | --- | ---: | ---: | ---: |
| Original YES | 0, 3 | 2 | 1,075,325 / 1,977 | 1,081,622 / 1,943 |
| Original NO | 0 | 4 | 1,077,760 / 1,977 | 1,076,752 / 1,943 |
| YES with one observed literal reversed | 1, 2 | 3 | 1,072,890 / 1,977 | 1,079,187 / 1,943 |

Reversing one literal in the first element's terminal XOR reverses just that element demand. Its chosen triples overlap and its fitted feature vector fails the original signed equations. The original two jobs satisfy their own equations and only the YES choice is an exact cover. All twelve complete outputs above pass the native cutoff 1,094,934.375. The parent independently sampled the full conditional law and obtained three failing thermal completions in four trials on the same two signed jobs. These draws and the given-spin samples have different conditioning. [Parent hard-sampling theorem and thermal outputs](exact-cover-in-the-measured-ordinary-word-of-a-homogeneous-planar-sat-prism.md)

The reverse approximate-generation result of a059f50d uses rational weights \(A/B\) and gives each compatible word of energy \(V\) precisely \(A^VB^{P-V}\) polynomially described extensions. Approximate positive prefix counts, explicit emptiness checks and sufficiently accurate branch coins give a bounded-total-variation draw. Under \(\mathrm{NP}\subseteq\mathrm{BQP}\), the NP queries in the randomized approximate counter can be simulated with amplified accuracy across the adaptive calls. This yields the parent's equivalence for polynomial-time constant-accuracy quantum generation, and under the external premise \(\mathrm P=\mathrm{BQP}\) the existence of such a sampler is equivalent to \(\mathrm P=\mathrm{NP}\). Exact sampling and unconditional existence remain open in this argument. [Signed reverse direction](exact-cover-in-the-measured-ordinary-word-of-a-homogeneous-planar-sat-prism.md) · [Stockmeyer's approximate-counting theorem](https://doi.org/10.1137/0214060)
