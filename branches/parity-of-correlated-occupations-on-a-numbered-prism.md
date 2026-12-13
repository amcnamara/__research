# One XOR of dependent occupations on a measured prism

Family 947, working result. On a single surviving [absorbed unit graph](absorbing-incidence-weights-on-measured-prism-pairs.md) of maximum degree six, the [receiver](../experiments/parity_of_correlated_occupations_on_a_numbered_prism.py) gives a classical additive-quarter coin for the following signed parities. The marked set can be independent, a clique, an induced three-vertex path or any set containing 23 centers selected by the disjoint-neighborhood scan. **Every support of size at least 815 qualifies.** The first three tests and the scan can also be applied separately in each connected component of the full graph. Distinct marked components may interact through unmarked vertices, so splitting on the marked graph alone is invalid.

The remaining small sets can be tested by the same certified intervals, with an inconclusive return permitted. Multiple old shores require a common interval after reorientation, or a separate way to normalize their weights. These distinctions matter for transferring the earlier bounded majority result to one parity.

## Reading the signed support

Receive the numbered file, pins, measured pair equations and the requested list of exterior names, with repetitions. Retain the homogeneous conditions and cold weight of the [two-shore reader](recovering-mixed-gate-weights-on-the-numbered-prism.md). Residual indicator components and elimination with opposite missing bits recover the unit graph and all scalar factors on each feasible old shore. Skip preparing a full draw. Reject any unsupported shore, nonunit activity or degree above six. A proof of emptiness is required to discard a shore.

Append the requested XOR with right side zero to the measured Gaussian elimination. Repetitions cancel. Contradiction means a constant one, redundancy a constant zero. A new pivot among the free named bits halves every lift count, giving a fair bit even at the actual temperature. Otherwise the one new logical equation, including its right side, gives the requested bit as an affine function of logical spins. Substitute the old shore. At each original edge try all affine functions of its at most three residual indicators against **every** actual 12-bit filling in its table, including fixed-root substitutions. Add the recovered coefficients modulo two, rejecting unresolved private roots. Apply the recovered occupation gauges. This suffices on the exposed primary bundles, and the procedure checks its own identities. It need not recognize all globally affine functions.

With marked set \(S\), let \(p\) be the odd probability in a uniform independent set before the recovered constant. Reverse \([l,h]\) to \([1-h,1-l]\) when that constant is one. Enclose all surviving answers in their interval hull. The positive-gap probability is at most \(\tau=Aq\), where \(A\) counts feasible logical strings before restricting to minimum energy and \(q\) is the unit penalty. Every such string has the same number of physical lifts. Use the midpoint when the width plus \(2\tau\) is at most \(1/2\). Rational rejection gives that coin in expected polynomial time. The separate single-shore bounds below give width at most \(999/2000\), enough at \(\tau\le 1/4000\). The registered cold repetitions have substantially smaller tail. On an empty support take zero before the constant.

## Large or independent support

For selected marked centers at mutual distance at least three, reveal all other vertices. Each center without an occupied neighbor is an independent fair bit. Thus \(|1-2p|\) is at most the probability all selected centers have an occupied neighbor. Count independent sets while keeping the earlier blocking events. At a new center there are \(b\) blocked sets and twice \(a\) unblocked sets, where \(a\) counts sets occupying the center. Erase its occupied neighbors and occupy it. Earlier blocking is unchanged by disjointness of closed neighborhoods. Every image has at most \(2^6-1\) preimages among the blocked sets, since the erased subset was nonempty. Hence
\[
 b/(b+2a)\le 63/65,\qquad |1-2p|\le(63/65)^k
\]
for \(k\) centers, with zero prefixes harmless. At 23 the bound drops below \(999/2000\), while at 22 it still exceeds \(1/2\). A maximal greedy selection covers the marks by balls with at most \(1+6+30\) vertices. The 815 threshold is sufficient, with no claim of optimality.

If all marks are mutually nonadjacent, reveal the unmarked vertices. Odd probability is exactly half the probability that at least one mark is unblocked. For nonempty support the same erasure at one mark puts this in \([1/65,1/2]\). This allows arbitrary shared unmarked boundaries. Compare [Levit and Mandrescu, Theorem 2.2](https://arxiv.org/pdf/0905.3487), which bounds an alternating count by the decycling number when the entire graph is marked. Here the unmarked part keeps positive activities and the denominator matters.

## Short conflicting supports

Take the uniform independent set of the unmarked induced graph **before** adding any mark. Let \(x_v\) denote the probability that all external neighbors of mark \(v\) are vacant. This is the occupation odds after restoring just \(v\). Compute intervals by the ordered product of \(1/(1+R_j)\) for the neighbor odds in the graph with the parent and earlier neighbors removed. The identity follows by imposing those vacancies successively, so cycles and overlaps are allowed. At depth zero a node with \(d\) current children has odds between \(2^{-d}\) and one. All nonroot nodes have at most five children. Only use these trees at fixed depth 12 and at roots with at most five children. One tree can take \(1+5+\cdots+5^{12}\) nodes. The polynomial statement has this large fixed constant.

The [outward integer computation](../experiments/check_correlated_parity_intervals_on_degree_six_graphs.py) starts at \([1/32,1]\) and permits zero to five children at each step. On the grid \(D=4096\), current product endpoints \(a,b\) and child endpoints \(l,u\) give
\[
 \left(\lfloor aD/(D+u)\rfloor,\ \lceil bD/(D+l)\rceil\right).
\]
Keep only inclusion-maximal intervals after each multiplication. Replacing any argument by a containing interval can only enlarge the output. This proves the following bounds by finite induction, without assuming a limiting tree law.

* For the 784 maximal depth-12 root intervals \([L,U]\), \(U-5L\le909/2048<0.46\).
* At depth 11, \((1+U)/(1+L)\le7166/4345<5/3\).
* Restricting the last step to at most four children leaves 713 maximal intervals. The path expression below has maximum \(223578464/447684143<999/2000\).

For a marked clique, the only mark extensions are empty or singletons, so \(p=X/(1+X)\) for \(X=\sum x_v\). With two marks and summed lower bound \(s\), the upper bound is at most \(5s+0.92\). Width at most \(999/2000\) follows by clearing denominators and checking
\(124875s^2-27173s+1952\ge0\). With at least three marks each has at most four outside neighbors, so the upper to lower ratio of \(X\) is at most \((5/3)^4\). The fractional transform has width at most \((25-9)/(25+9)\), by maximizing at lower bound \(9/25\).

For the induced path let \(x\) be the center availability, \(s\) the sum of the two leaf availabilities and \(w\) the probability both leaves are available. Then
\[
 p=(x+s)/(1+x+s+w),\quad
 \max(s-1,s/64)\le w\le s/2,\quad s\ge1/16 .
\]
Indeed conditioning one leaf available deletes its external neighbors. The other has at most five remaining neighbors and availability at least \(1/32\). Taking the larger marginal gives \(s/64\). For a fixed center value the lower estimate increases with \(s\). The upper estimate first increases and then decreases, changing rule at \(64/63\). For center interval \([L,U]\), the resulting path interval is
\[
 [(L+1/16)/(L+35/32),\ (U+64/63)/(U+128/63)] .
\]
The third grid bound checks this width. No independence between the leaf events is required.

Across distinct ambient components multiply bias intervals. A sign-changing factor has its width increased by at most a factor one under multiplication by an interval of fixed sign inside \([-1,1]\). Two factors crossing zero have product width at most the product of widths. With only fixed signs the absolute upper endpoint is at most \(999/1000\) for every nonempty certified component here, directly from the displayed bounds and the degree limit. Empty factors are one. This gives the stated product guarantee.

## Evidence and scope

[Lean 4.19.0](../lean/PrismParityWindow.lean) checks the erasure recurrence arithmetic, its iteration, the 23 and 815 cutoffs and the two-mark quadratic after clearing denominators. With trust zero, cutoff takes no axioms and the other four declarations use propext and Quot.sound. The injections and interval enumeration remain separate arguments. All 11,290 marked cases on the nonempty graph atlas through six vertices were enclosed, with 7,688 meeting the width test. On marks 0,1,3 of the path 0–1–2–3 the packing alone returns \([128/4225,4097/4225]\). The graph itself is easy. This failure leaves the general small-support problem open.

The [signed print replay](../experiments/check_parity_of_correlated_occupations_on_a_numbered_prism.py) uses the two files with hashes beginning 2dd1f523 and f8a48dbe from the parent. The first graph is a four-clique, the second has edges 01,02,12,03,13,45. The first exposed pair has reversed sign in each case. Directly contracting every tap assignment gives 320 and 1,152 minimum logical words. On both layouts the clique query 0123 returns probability \(1/5\) at the floor and the three-site path 023 on the second graph gives \(1/2\) with prediction \(5685/10846\). The nonadjacent shared-boundary query 23 has probability \(1/3\). Duplicate marks cancel. The earlier full sampler already works on these particular graphs. Its two restored words scored 1,922,678 and 1,879,865 on 388,060,560 bare clauses, 1,957,162 and 1,757,155 on 510,606,000 decorated clauses. Only the second word on each layout passes the strict 1,914,772.5 cutoff.

Finally the [old endpoint comparison](bipartite-counts-from-two-occupied-shores-of-a-measured-sat-prism.md) at aa4689b9 gives empty marked sets and opposite constants. With \(K_{2,5}\) it fits these same files at powers 1 and 7. Ground probabilities are \(35/37\) and \(35/163\). The scalar reader declines both. The larger \(K_{2,6}\) logical check at powers 1 and 8 gives \(67/69\) and \(67/323\). A within-shore estimate alone cannot choose a common forecast across those measurements. This observation supplies no lower bound for a reader which prices both sectors.
