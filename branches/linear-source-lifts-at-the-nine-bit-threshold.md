# Linear source lifts at the nine-bit threshold

A bounded-time randomized reduction takes a satisfiable proper E3-CNF to a satisfiable connected **linear** E3-CNF on every random tape. On an input for which every assignment fails at least a \(7/64\) fraction, the output has minimum failure fraction at least \(3/32\) with probability greater than \(3/4\). Linear means that any two distinct clauses share at most one variable, including opposite-sign occurrences. The result permits unbounded occurrence at a variable. Applied to either signed five-row printer, the reduction retains the \(9s'\)-bit native log-partition decision, where \(s'\) counts *output source* clauses.

Håstad’s perfect-completeness Max-E3-SAT theorem at \(\epsilon=1/64\) supplies the original promise. Here E3-SAT uses three distinct variable names in a clause, with arbitrary signs. The universal-factor-graph proper ternary version can equally supply the starting instance. Håstad's gap and the five-row table are prior inputs. The contribution below is a quantitative linearization with its loss, connectivity cost and native threshold all charged. The earlier high-girth majority lift loses a factor of 1,024 in soundness. Kun's expander relations are a related deterministic way to control densities of boxes in clone coordinates. [Håstad, Theorem 6.5](https://johanhastad.se/optimalinap.pdf) · [Universal signed ternary scopes, Theorem 4.6](https://www.csc.kth.se/~johanh/abch2021.pdf) · [Earlier lift](source-incidence-powering.md) · [Kun, Definition 5 and Theorem 3](https://arxiv.org/abs/0706.1701)

## Random lift and fractional rounding

Let the input have \(s\ge1\) clauses and \(q\le 3s\) used variables. Write \(D=2^{21}\), \(B=Ds\), \(k=4096B\) and \(M=Bk\). Give every original variable its own set of \(k\) Boolean clones. For each clause and each of \(D\) rounds independently draw three uniform permutations of \([k]\), one for each literal. At position \(i\) install a clause on the three clones indexed by the three images of \(i\), with the original signs. The \(k\) rows of a round are vertex disjoint. A satisfying assignment pulled back to constant clone labels satisfies all \(M\) candidate clauses.

Fix one arbitrary assignment of all \(qk\) clone bits. For each old variable independently round to one with probability equal to its clone fraction of ones. In one old clause \(C\), let \(p_1,p_2,p_3\) be the three literal-false probabilities so obtained. Distinct variable names give failure probability \(p_1p_2p_3\). In any one new row projecting to \(C\), three independently chosen permutations give exactly the same product probability at the fixed clone labeling. Consequently the expected number \(X\) of failed lifted rows is \(Dk\) times the expected failure count of a genuine rounded **old assignment**. On NO this is at least \(7M/64\), uniformly over the fixed labeling. This argument retains fractional densities, even for clone sets with nearly tied votes.

Expose the permutations entry by entry. Given the exposed prefix, completions with two different possible next values are in bijection by transposing those two symbols. This changes at most two installed clauses of one round. The two conditional expectations of \(X\) differ by at most two. There are at most \(3M\) exposure steps. Azuma's inequality with increments bounded in absolute value by two gives
\[
 \Pr[X<\mathbb E X-M/128]\le \exp[-M/(24\cdot128^2)].
\]
The union bound for all \(2^{qk}\) clone labelings is at most \(\exp[(3\ln 2-D/(24\cdot128^2))sk]<1/16\), since \(D/(24\cdot128^2)=16/3\) and \(sk\ge4\). On the complementary event **every** clone assignment loses at least \(13M/128\) candidate clauses. The construction need not identify that event.

## Removing pair collisions and joining components

Between two different rounds, fix an unordered pair of old variable names common to their old clauses. Each round induces a uniform perfect matching between these two clone fibers. The matchings in distinct rounds are independent, even if the old clauses coincide. The expected number of edges in common is exactly one. There are at most three common old pairs per pair of rounds. The expected total number \(N\) of repeated clone-pair witnesses, counting each pair of colliding clauses once for each pair of clones they share, is therefore at most \(3\binom B2\). Within a round there are none.

Process rows in their printed order and keep a row only if none of its three clone pairs has occurred in an earlier kept row. Charge each erased row to one such collision. Its later-row index distinguishes it from the charge for any other erased row. The erased count is at most \(N\), and the retained hypergraph is linear by construction. Markov gives
\[
   \Pr[N>M/256]\le 256\cdot3\binom B2/(Bk)<3/32 .
\]
This controls the aggregate error without isolating a prescribed majority rectangle.

Discard unused clones. Order the nonempty connected components of the retained incidence graph, choose a variable representative \(a_j\) from each, and join consecutive components by clauses \((a_j,a_{j+1},z_j)\) with distinct fresh positive \(z_j\). Each new clause meets an old clause in at most one site. Consecutive new clauses share only their middle representative, and nonconsecutive ones are disjoint. Taking all \(z_j=1\) simultaneously shows that the bridges preserve the absolute optimum. There are at most \(qk\le3sk=3M/D\) bridges. The first candidate is always kept in the stated nonempty construction.

Under both good events the output count \(s'\) is at most \(M(1+3/D)\), and the minimum number of failed rows is at least
\[
 (7/64-1/128-1/256)M=25M/256>(3/32)(1+3/D)M\ge3s'/32.
\]
All outputs are connected, proper and linear. The YES assertion holds independently of the two events.

## Worst-case runtime and native inference

Use independent fixed-width binary keys and sort the \(k\) clone positions for each of the \(3B\) permutations. Take \(h=\lceil\log_2(48Bk^2)\rceil\) fair bits per key. If a key repeats within any permutation, output a single satisfiable clause. The probability of this fallback is at most \(3B\binom k2 2^{-h}<1/32\). Conditional on no ties, the permutations are independent and uniform. The total failure probability is less than \(1/32+1/16+3/32=3/16\). Printing, sorting \(3B\) lists, tracking three pairs per candidate and finding the components cost polynomial time on every random tape. There are \(M=4096D^2s^2\) candidate rows. The constants serve the asymptotic reduction. The finite controls exercise its local identities.

For the output source let \(Q\le3s'\) count the used variables. At \(t=2^{-256}\) the full native partition is \(Z=2^{s'+1}\sum_x\prod_C H_{k_C(x)}\). Here \(k_C\) is the number of true source literals, \(H_k\ge L\) for \(k>0\), and \(H_k<8L\,t^{[k=0]}\) for all \(k\), with \(L=18\) bare and \(L=36\) decorated. The scalar includes the orientation and all closing pads. Thus \(\log_2[Z/(2^{s'+1}L^{s'})]\) is at least zero on YES and strictly below \(Q+3s'-256(3s'/32)\le-18s'\) on good NO outputs. An additive \(9s'\)-bit estimator distinguishes these cases at normalized threshold \(-9s'\), with equality assigned to YES. For a rational implementation replace the known log scale by a lower dyadic bound within \(1/16\) bit, obtained from the bit length of \((2^{s'+1}L^{s'})^{16}\). This keeps every YES above or at threshold. The extra NO separation from \(25M/256-(3/32)(1+3/D)M\) exceeds one bit after multiplication by 256. [Original clauses, exact tables and calibration](sat-loss-at-five-row-private-junctions.md)

A uniform bounded-error quantum estimator on every such connected linear image for **either** printer would put SAT in BQP. Amplify the estimator's success on each valid output to at least \(15/16\), then compose with the bounded-time classical random reduction. Even adversarial behavior on bad NO outputs costs at most \(3/16+1/16\) total error. Since SAT is NP-complete, under the **external premise \(P=BQP\)** the *additional estimator assumption* would imply \(P=NP\). The lift supplies the reduction. Computing the cold score or finding a satisfying source assignment on arbitrary satisfiable connected linear sources remains open in polynomial time. Linearity applies to source triples. Every native encoding retains its internal gadgets. [High-girth lift by expander relations](high-girth-source-junctions-at-nine-bits.md)

## Reproduction

The finite checker enumerates clone labelings and permutation transpositions, the pair-overlap expectation for repeated and partially shared scopes, all old words before and after pruning and joining the small layouts, and both native table calibrations. It also runs the bounded-bit printer on small inputs. Run `python3 -B experiments/check_linear_source_lifts.py`. [Checker and bounded-time printer](../experiments/check_linear_source_lifts.py)
