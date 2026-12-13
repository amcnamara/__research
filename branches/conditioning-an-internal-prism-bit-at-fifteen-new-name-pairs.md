# Conditioning an internal prism bit at fifteen new name pairs

Family 947. This is an independent check of the [four-terminal reader](four-edge-matching-signatures-before-internal-pins-on-numbered-prism-grids.md) at 647be3a6. Fixing the internal bit and posting the fifteen signed pairs give the **same conditional logical law**. The two laws on named exterior assignments are at total variation \(1-2^{-14}\). A deterministic transport between them is optimal for Hamming distance and costs exactly \(15/2\) edits in expectation. Reusing the unpinned reader with this transport works on all the comparison signs below even though rerunning recognition on the added rows can fail.

## Independent census

Use the parent's two ladders with ports in order \(0,3,7,4\). Grant the homogeneous prism reduction and the three mixed-edge minima. For an interior choose up to four disjoint edges, requiring that all uncovered vertices belong to the ports. Their mask \(s\) specifies the required crossing edges. Among the fifteen valid subsets, record the three bits
\[
       y=x_{01}\oplus x_{37}\oplus x_{56},\qquad a=x_{04},\qquad f=x_{26}.
\]
Pair two subsets exactly when the second hole mask is the cyclic left shift of the first, with bit zero first. Let the second private and shared bits be \(w,b\). If the observed shared sign is \(d\), the old phase that accepts the pair is
\[
              p=d\oplus a\oplus b\oplus s_1.
\]
The unused interiors give nine completions. The query reads \(p\). The new observation tests the first duplicate \(D=p\lor f\), because the second phase has a dormant one at that site. Confusing this physical bit with an edge indicator in both phases changes the answer.

Here are logical counts on either print. The unlisted column \(p=1,D=0\) always vanishes. The last column is the probability of XOR one given the duplicate is one, at the original floor. Conditional on duplicate zero the probability is zero.

| \(ywd\) | \(p=0,D=0\) | \(p=0,D=1\) | \(p=1,D=1\) | \(\Pr(p=1\mid D=1)\) |
| --- | ---: | ---: | ---: | ---: |
| 000 | 81 | 18 | 45 | 5/7 |
| 001 | 18 | 27 | 99 | 11/14 |
| 010 | 36 | 9 | 45 | 5/6 |
| 011 | 27 | 18 | 45 | 5/7 |
| 100 | 18 | 27 | 45 | 5/8 |
| 101 | 27 | 18 | 45 | 5/7 |
| 110 | 9 | 9 | 27 | 3/4 |
| 111 | 18 | 9 | 18 | 2/3 |

So the two original signs give the predicted duplicate totals \(81,63\) and \(18,126\). At \(y=1,w=0\) the two phase totals tie for **both** signs. Even with this tie, conditioning on the additional fifteen pairs distinguishes them.

## A zero signed coefficient can acquire a nonzero price

For each private sign use the two characters \(z=0,1\) of \(a\), so a local filling contributes \((-1)^{za}\). In the displayed port order, fixing \(f=0\) gives four-terminal defect \(-(-1)^y\), and fixing \(f=1\) gives \(+(-1)^y\), for both characters. The unpinned defect vanishes. These are direct subset sums. The same absolute defects hold after recovery in the active phase, with its own order and signs.

Take \(y=1,w=0\) and require no crossing edges. In the first ladder the two possibilities have \((a,f)=(0,0),(1,1)\). The nontrivial character gives zero before the pin and \(1,-1\) on the two branches. The second ladder has one filling with \(b=0\) and two with \(b=1\). Thus at \(p=0\) the two answers have weights \(1,2\) if \(d=0\), reversed if \(d=1\). Independent private draws while ignoring the shared parity would give equal chances for the two first-ladder choices. Multiplying the vanishing coefficient by any finite factor for the branch also loses the signed contribution. The other shared character alone gives \(3/2,3/2\) instead of the correct split. This comparison is conditional on the empty exterior pattern. Cancellation at a different pattern can mask the error after summing.

The [independent replay](../experiments/check_received_ladder_pins_after_four_terminal_sampling.py) caches the exterior with the queried cell omitted. For each \(z,s\), multiply the exterior signed sum at that pattern, including the target and the crossing signs, by the *new* local numerator, then sum and divide by two. In these twins the exterior sum is another small enumeration. In the general passing decomposition the coefficient for fixed \(z,s\) can likewise be computed by putting the table supported only at \(s\), of value one, into that cell. Its defect is zero. This reuses the parent's planar contraction and the [earlier exceptional-piece expansion](planar-source-gluing.md#testing-finite-temperature-pieces). It applies when the replacement networks are planar with the same boundary order and the event changes only one cell at a fixed shore. It does not require the new local table to satisfy the identity. The parent sampler itself avoids any signed division by drawing all external edges and then choosing the labels jointly. It passed the independent test.

## Physical conditioning and the cost of enforcing it

Consider any \(2m\) names of one otherwise untouched bundle, paired disjointly, with no old observation of these names. Here these exhaust the bundle. Require that at fixed values of the other names, the old mass is constant on strings with a fixed total XOR of the \(2m\) bits. This holds in the measured exterior law because the energy depends only on bundle spins. Include all signs and the bundle gauge when translating the requested duplicate into its physical total. Write \(t_i\) for the literal pair targets, and let \(E\) be the event that the total XOR equals \(\bigoplus_i t_i\).

Condition on \(E\). Write \(u_i,v_i\) for first and second endpoints and set \(h_i=t_i\oplus u_i\oplus v_i\). The transformation \((u,v)\leftrightarrow(u,h)\) is an involution. For each fixed outside configuration, \(u\) is uniform and independent of a uniform even syndrome \(h\). All extra equations hold exactly at \(h=0\), so the following statements hold.

* The exact probability of observing these particular pair answers is \(2^{1-m}\Pr(E)\). This applies also above the floor. Given \(E\), adding all rows preserves every outside bit's joint law with \(u\), and removes \(m-1\) bits of physical randomness.
* The two conditional measures are nested by further conditioning. Their variation is exactly \(1-2^{1-m}\). Setting \(v_i=u_i\oplus t_i\) preserves \(E\) and produces exactly the required law. Every valid output changes at least one endpoint for every failed pair. The map attains this lower bound pointwise. For \(m\ge2\) the cost has probability \(\binom{m}{j}2^{1-m}\) at even \(j\) and zero at odd \(j\), of mean \(m/2\). This is also optimal among all randomized couplings, even those allowed to alter other bits.
* For these inputs one can draw from the original thermal reader, retain the requested total and apply the map. At the floor every conditional branch has probability at least \(1/8\). With the registered temperature the expected number of calls is at most \(1/(1/8-2^{-1000})\). Testing the exact fifteen pairs by rejection would cost a further factor \(2^{14}\). A general low-probability total needs another method. This transport concerns the named exterior. Pivot and private completions used for SAT scoring are a separate operation.

[Lean 4.19](../lean/PairedLadderSyndromes.lean) verifies the coordinate involution, the number of changed sites at each pair, optimality summed over disjoint positions and the count and total cost in the parity recursion. The two cost lemmas are axiom-free. The other declarations use Quot.sound, with propext also used in the two counts. Uniformity, the probabilistic application and the matchings above are mathematical arguments.

## Numbered receiver and direct scores

Use seeds 38070 and 38071, frame 403, and the parent's compact crossing pattern. The base ordered signed triples have SHA-256 digests e9da41d550b557317b521515c0dc11f613c5ac73e07ae3cbcdd2ce183b7ac866 and db49aeda1e1e7c545140028d60695de9dab4fe1ebfe03a3eb8aeefa4d5403892 (little-endian signed 32-bit entries). The original probe pairs are \((468265,469062)\) and \((555401,557546)\). Flip only the targets at zero-based rows 1860, 1950 and 2040 of the 2,159 original observations for \(y,w,d\), respectively. The additional fifteen pairs use a disjoint bundle. Their first target is \(1-D\), all other targets zero. For example the first new pair is \((15418,16947)\) bare and \((12809,29470)\) decorated. The script prints all addresses.

Eliminate physical names first using [the signed elimination from the contact test](the-named-overlap-after-two-prism-service-contacts-change.md). The 228 recovered bundles leave 51 logical constraints and 4,504 free named bits per logical word, or 52 and 4,490 with the new pairs. Pinning both raw probe coordinates before the extra pairs verifies the two equally likely orientations for each phase. At each old phase, enumerate all 4,096 words of each of the eighteen interiors, keeping its three minima, then join the two halves of \(3^9\) choices by their full measured syndromes. Compare the actual set of logical ground words against every index from the receiver, expanding all nine final choices. Separately enumerate disjoint matched subsets on the **received** graph, including impossible boundaries, and compare local signed sums, inverted label counts and restored matchings. All 82 matching indices per format and 738 logical words across the eight signs agree. Repeating the half join after posting each of the two new physical answers gives precisely the corresponding conditional subset. At the original signs, passing the new observations to the unchanged four-terminal recognizer with budget four instead gives “expected a nonempty cubic graph” for either answer. This refusal gives no infeasibility certificate.

The homogeneous factor is \(q=\mathrm{gridWeight}(\mathrm{COLD\_CELL})^{487}\). The script checks \(2^{177}q<2^{-1000}\). Lifts have constant multiplicity in each system. There are at most \(2^{177}\) compatible logical assignments and every tested branch retains a floor word. Thus all stated ground probabilities change by at most \(2^{-1000}\) at this temperature.

For each of two signs choose the numerically first compatible active-phase logical word per answer, lift it through the unpinned routine at seed \(12475+D\), apply the minimal edit, and complete and check every literal. These deterministic examples test witnesses. They are not frequency estimates. Both formats have 389,310 registered pivots with strict cutoff 1,094,934.375.

| Format | \(ywd\) | Single-layer scores at \(D=0,1\) | Registered scores at \(D=0,1\) |
| --- | --- | ---: | ---: |
| Bare | 000 | 4,158 and 3,992 | 1,128,762 and 1,047,920 |
| Bare | 100 | 4,162 and 4,001 | 1,130,710 and 1,052,303 |
| Decorated | 000 | 4,150 and 4,123 | 1,099,594 and 1,086,445 |
| Decorated | 100 | 4,146 and 4,116 | 1,097,646 and 1,083,036 |

The base files contain 844,740 and 1,111,500 ternaries. The 487-copy check gives each new private path its own names and scores 221,906,700 or 291,982,500 clauses per word. All eight words meet their measured constraints. Exactly the four displayed \(D=1\) words pass the native cutoff. No optimization over exteriors is asserted. The test validates a conditional use of the restricted matching sampler. It leaves the general compiler and the implication from \(\mathrm P=\mathrm{BQP}\) open.

Reproduce with Python 3, assertions enabled, NetworkX and NumPy. Run the checker at 9e380124 once with **bare** and once with **decorated**. Check the Lean file with the pinned 4.19.0 toolchain using **--trust=0 -DwarningAsError=true**.
