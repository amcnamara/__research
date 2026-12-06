# All exact NAE ties miss on simple five-use SAT scopes

For every \(k\ge1\) there is a connected satisfiable signed 3-SAT formula on \(9k\) names and \(15k\) **distinct unsigned triples**. Every name occurs five times and has both signs. Every exact Boolean NAE optimizer, in either orientation, loses exactly \(k\) original OR clauses. Signed majority also loses \(k\). The strict source cutoff is \(15k/16\). Starting from signed majority and flipping every individually improving site simultaneously gives a perfect word from the numbered clauses in one round. These properties survive arbitrary site gauges, renumbering and row or literal permutations. [Constructor and full signed verifier](../experiments/check_all_nae_ties_on_a_simple_five_use_sat_ring.py)

## A nine-site cell and its boundary

Use the following fifteen signed rows, read across each line. Each line partitions the nine variables.

| First row | Second row | Third row |
|---|---|---|
| \(3,-5,8\) | \(-1,-4,-7\) | \(2,-6,-9\) |
| \(-5,-7,-8\) | \(-3,6,9\) | \(1,-2,-4\) |
| \(-1,4,8\) | \(6,7,-9\) | \(2,3,5\) |
| \(-4,-6,7\) | \(1,-3,8\) | \(2,-5,9\) |
| \(4,-6,-8\) | \(2,-7,-9\) | \(1,3,5\) |

In the sixth row of each cell replace the occurrence of 1 with the positive site 1 of the following cell, cyclically. Each of the five layers remains a partition of all names, so every degree is five. Inside each cell the fourteen untouched rows connect all nine names. The replaced occurrence joins consecutive cells. No two unsigned triples coincide and the maximum number of rows through any pair is three.

Let \(H\) count monochromatic signed rows and \(V\) count failed OR clauses. For one open cell fix its own site 1 to \(a\) and the incoming literal from the following cell to \(b\). Enumerating the other eight bits gives the entire minimizing face in each case. Each entry below counts oriented assignments.

| \(a,b\) | Minimum \(H\) | \(V(x),V(\bar x)\) at that minimum | Count |
|---|---:|---|---:|
| 0,0 | 2 | 1,1 | 17 |
| 0,1 | 2 | 1,1 | 22 |
| 1,0 | 2 | 1,1 | 22 |
| 1,1 | 2 | 1,1 | 17 |

The four rows of the certificate use \(4\cdot 256=1024\) evaluations of the fifteen literal clauses. They can alternatively be checked by setting the incoming variable to a tenth distinct name and tabulating the two OR losses of every word and its complement. As \(H=V(x)+V(\bar x)\), the table accounts for every optimum. On the closed single cell, ten OR-perfect words have \(H=3\) and one has \(H=4\).

In the ring every assignment has \(H\ge2k\). Each boundary pattern admits simultaneous cell minima, since the eight remaining sites in each cell belong to that cell alone. Every minimizer thus has \(V=k\). Their exact number is the trace of the \(k\)th power of the conditional count matrix with diagonal 17 and off-diagonal 22, which gives \(39^k+(-5)^k\). The finite table also yields \(H+V\ge3\) for each cell. All integers \(s=0,\ldots,k\) give an attained boundary point \((H,V)=(2k+s,k-s)\). Use local word 146 in \(s\) cells and 98 in the rest, with site 1 the least significant bit and equal to zero in both words. Thus the minimum extra NAE loss that allows a strict source pass is \(\lfloor k/16\rfloor+1\).

## Nine names are necessary for a simple five-use counterexample

On six names **every** signing of **every** simple exact-five triple system has an OR-perfect word among its NAE minimizers. The finite certificate has two independently checked tests of row orientation. There are \(\binom{20}{10}\) candidate supports before imposing the degrees. Exactly 1,044 survive, in seven orbits under the six site permutations' full symmetric group. Their labelled orbit sizes are \(90,90,72,360,180,240,12\). [Full support and signing enumeration](../experiments/check_simple_five_use_nae_ties_on_all_six_site_supports.py)

Reversing a whole clause preserves its NAE test. Make the first entry positive and encode the other two relative signs as two bits. Switching any variable changes the corresponding incident relative signs. Traverse the pairs from the first site of each row to each of its two other sites. Whenever one joins two components, use the relative switch between them to normalize that pair. These five tree edges are independent. They leave \(4^{10}/2^5=32{,}768\) normalized NAE signings per support representative, with all \(2^{10}\) whole-row orientations still available.

The average \(H\) is \(10/4\), so its integer minimum is at most two. If it is zero or one, an optimizer or its complement is OR-perfect. In the seven support orbits the numbers of sign representatives attaining a minimum of two are \(25,12,11,15,22,0,60\). The checker takes the full optimum set in each of these 145 cases and intersects it with the truth sets of all ten OR clauses under every orientation. Each of the resulting 148,480 intersections is nonempty. As a second check, a putative obstruction must make exactly one of the two monochromatic rows false on each optimal word, since its complement is also optimal. This yields one affine parity equation in the row orientations per optimum. All 145 systems are inconsistent.

The number of names in any exact-five instance is divisible by three. Three names admit only one simple unsigned scope. Thus nine is the least number of names that permits the obstruction with distinct unsigned scopes. The nine-name table above separates the two operations at this least size.

## Reading an actual perfect word

Set each named bit to its more frequent literal sign. For each site tally the failed clauses it would repair and subtract the clauses where its own literal is uniquely true. Flip all sites with strictly positive gain in that original tally. This operation takes linear time in the input size. It always terminates on arbitrary five-use inputs. On this family its output is perfect.

In the displayed frame the majority word in each cell is 135. The gains for individually flipping sites 1 through 9 are \(0,0,1,0,0,0,0,-1,0\). Computing these counts from the joined rows gives the same values, because both copies of the interface have the same majority bit. Site 3 is the unique improving site per cell and no row contains improving sites from two cells. All the gains therefore accrue. The initial \(k\) failures become zero, while the complement of the initial majority has \(3k\) failures. The computation uses only signed occurrences and their clause values, which establishes its invariance under the named input transformations.

At \(k=64\), the best NAE tie and its complement both have loss 64, the first strict boundary word loses 59, and the repaired word loses zero. These same absolute scores are verified under both anchor choices on the complete 18,240-row bare and 24,000-row decorated prints. The strict cutoff of 60 uses the 960 source rows. The signed-majority comparator separates this family from the earlier repeated-scope construction, where it already gives zero. The strict Gram control on a linear NAE core tests a different measurement. This simple-scope construction allows pairs to repeat. [Repeated-scope tie census](the-best-exact-nae-optimum-can-miss-the-original-sat-cutoff.md) · [Original private verifier](sat-loss-at-five-row-private-junctions.md) · [Linear Gram control](a-strict-gram-obstruction-on-a-linear-nae-core.md)

Granting the optimizer and then editing its named bits has an exact additional cost. A favorable tie needs precisely floor(k/16)+1 edits to reach the strict original cutoff. The worst price is three times that with free complement and four times that in a fixed orientation. A received cyclic backtrace also prices each individual tie. [Independent edit-distance proof](the-exact-price-of-editing-an-optimal-nae-word-on-a-simple-sat-ring.md)
