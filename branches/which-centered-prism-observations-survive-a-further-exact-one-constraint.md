# Which centered prism observations survive a further exact-one constraint?

Independent verification of the [two signed gates](centered-correlations-on-two-signed-prism-gates.md) at 1952fc04. The physical test uses the [balanced prism compiler](deciding-sat-from-two-unobserved-physical-names-of-a-planar-prism.md), disjoint measurements and the registered cold weight. The comparison asks which **summaries** of a measured region preserve a terminal readout after more measurements. An algorithm with the whole signed presentation can distinguish our examples directly.

## Three ports

Write \(E\) for exact-one. On the uniform fillings of
\[
 E(a,b,x)E(c,d,x\oplus s)
\]
there are five words at \(s=0\) and four at \(s=1\). In the order \((a,b),(b,c),(c,a)\) the covariances of the three raw spins \((-1)^{y_i}\) are \((-16,4,4)/25\) and \((-1,-1,-1)/4\). Their product is negative in every port gauge. This rules out a common ferromagnetic spin-product law for those raw moments by the second Griffiths inequality used in the parent.

For the centered convention, set \(F_f(S)=\Pr[\bigoplus_{i\in S}(y_i\oplus f_i)=0]\) on \(y=(a,b,c)\). Let each port be a fixed spin monomial including its common reference, with product on a set defined by multiplication. The reference cancels for pairs. Both ferromagnetic expectations and their squares require
\[
 r(S)r(T)\le r(S\triangle T).
\]
The raw covariance test does **not** apply directly to \(F\). In fact, singles and pairs alone have positive zero-field realizations.

* For \(s=0\), flip \(a,b\). The singles are \(2/5,2/5,3/5\), pairs \(ab,ac,bc\) have values \(1/5,2/5,2/5\). Introduce a ghost \(G\) and spins \(A,B,C\). Couple \(G,C\) by \((\log 3)/2\), each of \(A,B\) to each of \(G,C\) by \((\log 3)/4\). Take port monomials \(GA,GB,GC\). The odds for \(GC=+1\) are \(3\cosh^2((\log3)/2)=4\). Given this relative spin, \(GA,GB\) are independent with mean \(1/2\) on agreement and zero otherwise. Thus all six numbers hold. The model predicts \(1/5\) for the triple while the target is \(3/5\).
* For \(s=1\), flip all three. Each single is \(1/4\), each pair \(1/2\). Join the four vertices to one hidden center. Give the ghost edge hyperbolic tangent \(1/\sqrt8\) and each ordinary edge \(1/\sqrt2\). Independent relative signs on these tree edges give the target six moments and triple \(1/8\) in place of \(3/4\).

These are the only gauges passing the product inequalities restricted to the six entries. Including the triple, the minimum over all eight flip masks of the largest violation is \(2/25,1/8\) respectively, or \(44/625,5/64\) for squared targets. The [checker](../experiments/check_signed_continuations_on_numbered_prism_ports.py) enumerates the eight masks and 64 products per mask from the received counts. The violation changes by at most three times a uniform perturbation in \([0,1]\). These restrictions concern one internally consistent set of products. They leave separately calibrated observables and nonmultiplicative readouts open. The parent's five-terminal test uses only singles and pairs. The separate [chain of twins](deciding-sat-from-two-unobserved-physical-names-of-a-planar-prism.md#how-many-monotone-current-observations-suffice-on-a-chain-of-twins) at c2efe32f prices changing a scalar by monotone local operations.

## What an extra observation can reveal

First reverse both incidences of the opposite-sign join, comparing \(t=0,1\) in
\[
 E(a,b,x\oplus t)E(c,d,x\oplus t\oplus1).
\]
The four outer bits are uniform one-hot in both cases, and \(x\) is individually fair. Append the same \(E(c,x,\neg b)\). At \(t=0\) only \(10000\) remains in order \(a,b,c,d,x\). At \(t=1\) the words are \(00010,01001\). Thus even the complete outer law plus the singleton internal law loses a necessary dependence if the continuation can access that internal bit.

There is also a boundary-only obstruction. Expose just \(a,b,c\) of
\[
 E(a,d,e)E(b,e,f)E(c\oplus s,f,d).
\]
Every triple of parity \(1\oplus s\) has exactly one completion. If all adjusted inputs are one the interior bits are all zero. If just one is one, exactly the opposite interior bit is one. The other cases violate the parity of the sum of the three equations. Both systems give **all identical proper boundary marginals**, even with their total masses supplied. The common continuation \(E(b,b,c)\) forces \(b=0,c=1\) and hence \(a=s\). The repeated letter uses two different occurrences and disjoint physical names. No interior bit is reused by that continuation. A single changed target suffices on the same physical pairs.

For any \(k\ge3\), chain \(k-2\) of the triangle relations by identifying successive output and input variables. Use signs to compute running XORs and flip the last sign for the rival. Each admissible boundary has a unique extension including all running bits. Proper marginals stay uniform. Reserve a spare occurrence of each boundary variable. Force each boundary bit other than the marker to zero with \(E(y,z,\neg z)\) using a fresh source \(z\), two distinct occurrences per such auxiliary and equal free multiplicity. The marker now distinguishes the two instances perfectly at the original floor. Every source chain still has length two. Preallocate the same sufficiently long even prism on both sides, using spare edges for the subsequent services. This gives an order-\(k\) requirement for summaries restricted to proper ground marginals, even if supplied exactly. With thermal inputs it also excludes robust summaries allowing additive error at least the whole tail bound on each proper marginal. We do not assert equality of exact finite-temperature summaries.

## Independent physical calculation

Use the [executable replay](../experiments/check_signed_continuations_on_numbered_prism_ports.py) with Python 3. The four optional arguments are 6-0, 6-1, 8-0 and 8-1, with one meaning decorated. The original single-layer permutation seeds are 74511 and 74512. The balanced private frame uses 64571. Disjoint observed pairs are read by the earlier incidence-graph elimination, including the signed offsets of all thirty names in each bundle. A closed component gives one XOR on the logical spins. With \(N\) bundles, \(m\) pair rows and \(r\) such components the exponent of the common lift count is \(29N-m+r\). This count prices *exterior* names after fixing pins. Native pivots and private bits are then completed by the original scoring procedure.

Reserve the same pair of raw names for each readout before and after extending. This choice uses the last available source port so the 90 new pairs touch no previous observations. Join successive readout pairs along a path by fresh XOR-zero bridges, consuming one free bit per bridge. The remaining endpoints read their total parity. Elimination checks the identical logical equations and the exact naming rank increment. Each endpoint alone stays fair.

For each old shore, the independent enumerator tries all 4,096 interior words per endpoint type, retains the three at price \(-5\) and joins the feasible assignments component by component on the physical XORs. It obtains the following counts. Each row has zero words on the opposite shore, including after extension. The accepted physical shore may swap with the numbering.

| System | Ground spin words | Lift exponent | Probability marker zero |
|---|---:|---:|---:|
| aligned | 116,640 | 6,165 | 3/5 |
| opposite, either orientation | 93,312 | 6,165 | 3/4 |
| extended opposite, first | 7,776 | 6,078 | 0 |
| extended opposite, second | 15,552 | 6,078 | 1 |
| triangle, either sign | 5,038,848 | 8,239 | 1/2 |
| extended triangle, either sign | 419,904 | 8,152 | 1 or 0 |

The floors are \(-96,-128\) respectively on \(N=228,304\) spins. On the first opposite orientation flip one printed pin in **each** bundle of the private triangle at the reserved \(x\) readout. The recovered field now has one bit, unchanged gauge and a constant shift of two per layer. Its variable contribution is \(-4\) precisely when that logical spin is one. Two of the four old words attain the new lower bound, so every new minimum is an old minimum with the favored value. The even-marker probability changes from \(3/4\) to one on both prints.

The registered replication is \(R=2N+31\). Each nonempty measured ground support has a whole off-floor mass at most \(2^N w^R<2^{N-7R}\), by the integer gap and equal lifts. The same bound applies with bridges. At these sizes the centered obstruction survives the tail. The new numerical verdicts concern measured low-temperature words, with no claim about a native decision gap.

### Literal receipts

On each format replay the 5 side-six and 4 side-eight compatible named assignments in a single layer. The two continuations on each file also get fresh copied pivot and private addresses in every repeated layer, with literal evaluation via the registered checker. Costs here are those particular assignments, one representative per continuation. They are neither optimized nor used as a proxy for a draw.

| Side, layout and input SHA-256 prefix | Single-layer clauses | Registered clauses per continuation | First and second costs |
|---|---:|---:|---:|
| 6 bare 6092c91d | 844,740 | 221,906,700 | 1,073,864 and 1,113,311 |
| 6 decorated 02038d65 | 1,111,500 | 291,982,500 | 1,094,771 and 1,088,927 |
| 8 bare 6ee1d135 | 1,126,320 | 388,060,560 | 1,858,953 and 1,947,135 |
| 8 decorated 6a18ba51 | 1,482,000 | 510,606,000 | 1,913,834 and 1,933,643 |

There are 389,310 and 680,808 pivots respectively. The first and second side-eight costs straddle the strict threshold 1,914,772.5 on both layouts. This is an observation about individual complete words.
