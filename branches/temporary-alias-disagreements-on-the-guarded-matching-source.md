# Temporary disagreements on the guarded matching source

On the published guarded SAT compiler, **every satisfying assignment gives an explicit path from the fallback to its active word with at most 19 temporary alias disagreements**. Each move flips one alternating cycle of length four or six. For \(n\) original variables and \(m\) clauses the path uses at most \(16n+48m\) moves and can be constructed in polynomial bit time. Finding any successful path from the formula alone would return an original SAT witness. [Guarded source](dense-physical-gibbs-checks-on-signed-matching-sources.md) · [Previous glued-word obstruction](alternating-cycle-distance-to-a-dense-gibbs-residue.md)

A linear-size signed equality construction preserves all glued words and their two measurement replies, yet forces a linear number of temporary disagreements on every path between the same two sectors. This holds even for moves changing half the added vertex components at once. From the actual fallback, invariant local kernels have exponentially small first-passage probability at a fixed positive disagreement penalty. A second bound applies to unrestricted raw words at the ordinary clause activity \(2^{-256}\). The two final side-thirteen printers enter through their established numerical decision theorem. [Construction and path algorithm](../experiments/temporary_disagreements_on_guarded_matching_sources.py) · [Literal checks](../experiments/check_temporary_disagreements_on_guarded_matching_sources.py)

## A verified path on the ungrafted compiler

Use the original guard \(h\), the variable checks \(E(x_i,\neg h,d_i)\), and the five exact-one checks per clause. Here \(E\) means exactly one of its three signed inputs. There are two selection checks and three implications from selected positions to their literal values. Each implication has a private slack equal to the literal truth minus its selection bit. The logical occurrences of a variable are connected in order by \(E(a,\neg b,z)\) on consecutive copies with private \(z\). The guard copies for the \(n\) variable checks come first, followed by one copy per clause. The subsequent incidence reprint separates each exact-one packet into a \(K_4\) and each repeated site into a binary cycle. Write \(J\) for the Hamming weight of the actual master-versus-alias disagreement vector on the split matching.

Start at the known inactive word. Given a satisfying assignment \(x\), choose a true position in each clause. One may also prescribe the positions for a particular active endpoint. Keep every inner cycle helper \(z\) zero and visit the following parent words.

1. In variable order, raise the local variable-check guard copy and its private \(d_i\) to one. Each variable bit stays zero.
2. For each \(x_i=1\), flip its occurrence copies in order around its wire. At the variable check also flip \(d_i\) to zero. At each clause occurrence flip the corresponding implication slack. Every clause selection still has value zero.
3. In clause order, raise its guard copy and set its private selections, partial sum and slacks to their final values. The prespecified true literal makes all five logical checks hold.

All original logical checks hold at these waypoints. Only two boundaries of the guard wire and, during step 2, two boundaries of one variable wire can fail. A boundary has signed truth count zero or two. To represent a waypoint in the split graph, use its specified raw values on the variable cycles. In each packet keep one true literal if possible, otherwise select the first position. Every failed boundary requires one changed packet bit. Thus \(J\le 4\) at the waypoints, and \(J\le2\) throughout the sequence of clause waypoints.

For consecutive waypoints take the symmetric difference of their two representatives and flip its disjoint cycles one by one. A disagreement row which holds at both endpoints can fail along this interpolation only if its master and its packet bit both change. Each newly changed repeated parent site has three such rows at most. The other potentially failing rows are in the union of the endpoint disagreement sets. In the first two stages only one repeated parent site changes per transition, so the peak is at most \(4+4+3=11\). In the last stage the changed repeated sites are the guard copy, the two copies of the selected bit and at most two copies of the partial sum. The one changed private slack is a singleton. This gives \(2+2+3\cdot5=19\).

Only packets incident to a changed parent bit can change their selected position. Each changed bit affects at most one variable cycle and three packet components. In stage 1 there are \(2n\) parent bit changes. Stage 2 costs at most \(2(n+3m)\), and stage 3 costs at most \(6m\). Multiplying by four gives the claimed length. Each returned intermediate edge set is an actual perfect matching. The terminal zero-disagreement word decodes through both occurrence maps to \(x\), whose signed SAT clauses can be checked directly.

The path also gives an explicit invariant sampler for *hitting the supplied endpoint*. At fixed \(0<u\le1\) give each split matching weight \(u^J\). Erase loops from the verified path, number the remaining states \(0,\ldots,\ell\), propose either neighbor with probability \(1/2\) and hold for a missing neighbor. Use Metropolis acceptance and hold off this path. This kernel preserves the full split law. Its edge conductance in unnormalized units is \(c_i=\min(w_i,w_{i+1})/2\), where \(u^{19}\le w_i\le1\). The one-dimensional hitting equations telescope to \(\mathbb E_0\tau_\ell=\sum_{i<\ell}(\sum_{j\le i}w_j)/c_i\le \ell(\ell+1)u^{-19}\). Every move is local and the work is polynomial at fixed \(u\). The path-specific inputs are the original satisfying word and the publicly selectable literal positions.

A prescribed schedule of full conditional heat baths on any blocks of split components has exponentially small *exact active-word* passage even on the plain compiler. Every active glued word has one at all \(n+m\) guard-copy master bits. Each is initially zero. Flipping one such bit changes \(J\) by at most three, even at fixed values of every other local choice, so its conditional probability of one is at most \(1/(1+u^3)\). At a fixed terminal time, any untouched guard excludes success. For the others, group the guards by their last update times. Conditional on the earlier history, the last heat bath sets all \(k\) named guards of its group to one with probability at most \((1+u^3)^{-k}\), by sequential conditioning within its block. Multiplying these bounds chronologically gives a hit probability at most \((T+1)(1+u^3)^{-(n+m)}\) through \(T\). This includes randomly chosen schedules independent of the chain's random states, by conditioning on the schedule. A state-dependent choice among restricted pairs, such as the path Metropolis kernel, has a different transition law.

Deciding whether this known fallback has a path of the displayed length and peak to *any active glued endpoint* is NP-complete on the registered guarded inputs. The moves give a polynomial certificate. The construction proves existence on every YES input and an active endpoint is impossible on NO. In particular polynomial-time quantum acquisition with inverse-polynomial verified success on every YES input would give \(\mathrm{NP}\subseteq\mathrm{BQP}\), hence \(P=NP\) under the external premise \(P=\mathrm{BQP}\). The existence of a short low-peak path supplies no acquisition algorithm.

## Exact cost between two given matchings

For two supplied glued matchings, decompose their difference into disjoint alternating cycles. On the cube spanned by these cycles each defect compares two binary edge readouts. Since both opposite corners of the cube agree at every alias, a nonconstant defect is the XOR of two distinct cycle bits. Form the multigraph \(H\) of these pairs, keeping multiplicities. Flipping the subset \(S\) gives the identity \(J=|\partial_H S|\). The program recovers \(H\) from the actual signed graph and endpoints. If the allowed matching graph has degree at most two, its components give a single cube covering every matching. A defect joining a changed and an unchanged component would disagree at one endpoint. Changes outside the endpoint cube can therefore be deleted from any path without increasing the cost. On general matching graphs the identity prices paths within the supplied cube. [Input recognition of a single cube](alternating-cycle-distance-to-a-dense-gibbs-residue.md#obtaining-the-cycles-from-the-input)

The minimum possible peak is the cutwidth of \(H\), even allowing backtracking. Here is a direct proof of the monotonicity step. Write \(c(S)=|\partial_H S|\), a submodular function. Along a path of peak \(k\), maintain a superset \(U\) of the current set \(T\) with \(c(U)\le c(T)\), reached by a monotone path of peak at most \(k\). Initially both are empty. If the next move adds a vertex outside \(U\), add it to \(U\). Submodularity bounds its cost increase by that of the move at \(T\). Otherwise the new set \(T'\) lies inside \(U\). Choose \(B\) minimizing \(c\) on \([T',U]\). Intersect the previous monotone path with \(B\). Every prefix \(A\subseteq U\) satisfies \(c(A\cap B)\le c(A)+c(B)-c(A\cup B)\le c(A)\), so this path reaches \(B\) within budget and \(c(B)\le c(T')\). At the terminal set this gives a monotone path to all vertices. The minimum over monotone paths is precisely cutwidth. The implemented subset recursion returns an optimal order in \(O((|E|+|V|)2^{|V|})\) arithmetic operations. Monotone optimal paths for ferromagnetic cuts also appear in the local-interaction literature. [Montanari and Saberi, proof of Theorem 4.1](https://web.stanford.edu/~montanar/RESEARCH/FILEPAP/coord27.pdf)

This cost can already encode NP-complete cutwidth when both endpoints and a full covering cube are known. For a graph \(G\) create one variable cycle of equal occurrences for each vertex and one binary equality cell for each edge. The cell on two fresh occurrence ports is \(E(p,\neg q,z_e)\), with \(z_e\) forced to zero. A connected read-two tree distributes all required zeros. Its internal checks are \(E(\neg p,l,r)\), and its three root checks force the root and four auxiliaries to zero. For a new vertex with one contact, put a second port on its variable cycle. Number the cycle-equality zero leaves first, followed by the binary-cell zero leaves and then all occurrence ports. Thus the canonical two-contact split assigns a port's two cycle occurrences to its master and its logical contact to its alias. Every output scope is a proper signed triple encoded by its five forbidden Boolean clauses.

The vertex cycle has two choices \(x_v\). The edge cell has two choices \(y_e\), so its two alias disagreements are exactly \([x_u\ne y_e]+[x_v\ne y_e]\). Their minimum over \(y_e\) is \([x_u\ne x_v]\). Conversely any single-vertex path in \(G\) can be lifted at its same peak. Before flipping a vertex, set every currently crossing incident proxy to the value it will need if its edge becomes monochromatic. These proxy moves cost one on that edge in either position. Edges that become crossing can keep their old proxy. This maintains minimal cost on every edge and ends with all proxies correct. The peak on the printed cube is exactly the cutwidth of \(G\). A path has peak one. Cubic inputs use only length-four and length-six alternating moves. The cutwidth threshold on subcubic graphs gives NP-hardness, while a monotone order of the recovered components certifies the threshold in NP on the recognized full-cube class. Isolated input vertices may simply be deleted. The common zero tree connects the printed instance even for disconnected cutwidth inputs. [Monien and Sudborough, *Min cut is NP-complete for edge weighted trees*](https://www.sciencedirect.com/science/article/pii/030439758890028X)

## Preserving the source while forcing a large barrier

Attach a connected \(G\) as above by one additional binary equality from an existing repeated guard site to vertex 0. The original guarded source has \(W\) sites and \(s\) ternary packets before incidence reprinting. On each glued word every graph bit equals the old guard, and every added zero and port has a unique value. This gives a bijection of satisfying words on each promise. Translate an old affine row by reading one occurrence per old bit, retaining its affine constant and including the fixed zeros to give the dense marking. Each residue and both least-residue decisions survive. All data ports still meet at most three signed scopes.

Write \(g\) for the value on the old guard cycle and \(y_*\) for the new connecting cell. Projecting a split word onto the old local choices gives precisely
\[
 J=J_{\rm old}+[g\ne y_*]+[x_0\ne y_*]
        +\sum_{e=uv}\big([x_u\ne y_e]+[x_v\ne y_e]\big).
\tag{1}
\]
The old guard cycle is longer by one occurrence and still has precisely its two old choices. Each ternary packet is a \(K_4\). Each binary packet has one required vertex, two optional vertices and a parity vertex. Of its five edges, the edge joining the two optional vertices is unused in both perfect matchings. Switching the cell flips one four-cycle. Other repeated variables give their full occurrence cycles. These facts give a bijection on all split states, including those with defects.

For one-component moves and any fixed active target, let \(B\) be the old minimum peak. The attached minimum lies between \(\max(B,\operatorname{cw}G)\) and \(\max(B,\operatorname{cw}G)+1\). Projection proves the lower bound. For the upper bound, complete an optimal old path while the graph stays at zero, then lift an optimal graph order with the old endpoint held fixed. Keep the connecting proxy at the graph root's value until it needs to follow a flip. When the root and old guard differ, either proxy position costs one. If they are about to become equal, set the proxy to that value first. Thus the connecting term costs at most one throughout. In particular the plain witness-guided bound also gives a constant-peak path after attaching an arbitrarily long path graph.

For the opposite behavior use the Margulis–Gabber–Galil square on \(N=q^2\) points. Retain the four forward generators with multiplicities and discard loops. Set \(q=\lceil\sqrt{\max(128,16(W+s+1))}\rceil\). The graph has at most \(4N\) edges, degree at most eight, and each vertex has at least two nonloop contacts because the two distinct horizontal and two distinct vertical forward offsets cannot both vanish in either direction. The guard link gives maximum variable-cycle length 18. With \(\lambda=8-5\sqrt2>37/40\), the centered indicator and the unnormalized adjacency estimate give
\[
 |\partial S|\ge\lambda |S|(N-|S|)/N.
\]
The factor counts undirected edge multiplicities. Discarded loops cross no cut. [Karayel, *Expander Graphs*, §8, numerical-radius bound](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/document.pdf)

If one step changes at most \(b\le N\) graph vertex bits, some visited cardinality lies within \(b/2\) of \(N/2\). Choose the closer of the two cardinalities on a passage across the midpoint. From (1) every path between the two glued sectors has
\[
                 \max J\ \ge\ \lambda(N^2-b^2)/(4N).
\tag{2}
\]
This permits arbitrary packet and proxy states, detours, and nonmonotone moves. The entire attachment is linear in \(m+n\). Publicly appending the graph and propagating a *supplied* satisfying word across it both take polynomial time.

## First passage at positive disagreement penalty

Give each split matching weight \(u^J\), \(0<u\le1\). Summing one proxy gives \(1+u^2\) on equal endpoints and \(2u\) on unequal endpoints. With \(v=2u/(1+u^2)\) and \(E=|E(G)|\), the exact multiplier on every old split atom after summing the attachment is
\[
 (1+u^2)^E\frac{(1+u)^2}{2}\sum_{S\subseteq V(G)}v^{|\partial S|}.
\tag{3}
\]
Complementing \(S\) pairs the two root values. Thus the **entire normalized old split marginal is unchanged**. Flipping every graph spin and every internal edge proxy while holding the connecting proxy fixed changes only one disagreement indicator. This explicit global Metropolis proposal accepts with probability at least \(u\).

From the single known fallback consider any prescribed sequence of kernels preserving the split law at \(u=2^{-64}\), with at most \(N/2\) changed graph vertex bits per move. Define the shell \(N/4\le |S|\le3N/4\). A hit on the all-one side must visit it. Its unnormalized mass is at most \(2^{1+6N}u^{3\lambda N/16}\): there are at most \(3^s2^W\le 2^N\) old local states, \(2^N\) graph words, \(2^{4N}\) internal proxy choices and two link choices. The fallback has unnormalized weight one. At any fixed time its propagated point mass is dominated by the stationary law divided by the initial stationary atom, since each kernel preserves that law. A union bound through time \(T\) gives
\[
             \Pr(\text{visit the active glued sector by }T)
                         \le (T+1)\,2^{1-5N}.
\tag{4}
\]
The same bound applies to visiting graph majority one beyond the shell. The invariant kernels may be nonreversible and time-dependent. Selection of a kernel by past history requires invariance of the resulting evolution for this argument. Under the uniform *glued* target, a YES input has active mass at least \(1/2\). For a proposal reporting any visited state, Cauchy–Schwarz on this event gives reverse second moment at least \(2^{5N-3}/(T+1)\).

## All raw words at the ordinary clause activity

Now let \(F(w)\) count failed proper clauses on the **unrestricted grafted raw source before the numerical writer**. Each unsatisfied exact-one table fails exactly one of its five rows. Read \(x_v\) by the majority of the corresponding occurrence ports, using zero on ties. A mixed group contains a \(1\)-to-\(0\) descent at a structural check \(E(a,\neg b,z)\), which fails at either value of \(z\). At most four ports disagree with their majority because the group has at most nine members. Each edge with opposite majority endpoints therefore either uses a dissenting port, fails its own binary check, or uses a nonzero zero-tree leaf. In the last case \(E(p,\neg q,0)\) could not have accepted unequal ports. The total number of nonzero leaves is bounded by the root bit plus twice the number of failed internal tree checks, by summing \(l+r=p\) at good nodes and \(l+r\le p+2\) at the others. A nonzero root costs at least one of its three forcing packets. The four classes of charged packets are disjoint. Consequently
\[
                         |\partial\{v:x_v=1\}|\le4F(w)
\tag{5}
\]
for every Boolean word. This statement includes damage anywhere in the zero tree, the old clauses and the new wire checks.

Set \(t=2^{-256}\) and give raw words their literal weight \(t^F\). Write \(L\) for the number of zero leaves and \(P\) for the number of signed packets. There are \(L\le3s+3(E+1)\le13N\) leaves and \(P=s+2L+2\le27N\) packets. To bound entropy, record \(f\) failed packet addresses and at most \(2f\) nonzero leaves. Save one starting port bit per old or graph variable, the four root auxiliaries, and at most one extra bit per failed packet. These data reconstruct every word. Up the tree, a good parent is the sum of the two children. Around each variable cycle, a good next port is the preceding port plus its zero leaf. A failed update uses one recorded bit. The last cycle edge closes a known start. All singleton and extra degree-one ports are covered.

With \(a=2^{-10}\), summing this encoding gives
\[
 \sum_w t^{F(w)/2}
 \le 16\,2^{W+N}(1+a)^L(1+2\sqrt t/a^2)^P
 \le 2^{9N/8}.
\tag{6}
\]
Indeed \(\sum_{j\le2f}\binom Lj\le a^{-2f}(1+a)^L\). For the last inequality use \(\log_2(1+d)\le2d\), \(W\le N/16\), and \(N\ge128\). The resulting exponent divided by \(N\) is at most \(4/128+1+1/16+26/1024+54\cdot2^{-107}<9/8\).

On the same shell, (5) gives \(F\ge3\lambda N/64\). The remaining factor \(t^{F/2}\) in (6) therefore makes its unnormalized mass at most \(2^{-4N}\). Starting at the actual weight-one fallback, for any prescribed sequence of kernels invariant for this raw law that change at most \(N/2\) graph majorities per step,
\[
            \Pr(\text{visit an active glued word by }T)\le (T+1)2^{-4N}.
\tag{7}
\]
For the uniform legal target on YES this gives reverse second moment at least \(2^{4N-2}/(T+1)\) for reports selected among visited raw words. No initial equilibrium sample or restriction to split matchings is needed. Equations (4) and (7) price two specified dynamics on the source. A dynamics acting on the final side-thirteen microscopic variables would need its own invariant law and a comparison of its projected moves.

A subsequent rounding theorem handles a single received imperfect matching without a supplied satisfying assignment. Its old loss is bounded by the inactive clause guards plus a weighted count of alias disagreements. On the plain compiler, a single trit on two affine rows tests the common dense pair $(1,0)$ down to the exact minimum disagreement $\min(\operatorname{OPT}(F),2)$. [Rounding and fixed-temperature comparison](rounding-imperfect-guards-and-reading-one-common-matching-word.md)

## Checks on the numbered inputs

On the ungrafted compiler, 114 chosen active witnesses gave 15,545 one-cycle moves. Each path reached its specified word, with observed peak 15 on these fixtures. An additional 1,632,675 literal split-clause evaluations checked complete intermediate assignments. The 28-edge path at \(u=3/4\) has mean first passage 5,904.67 steps rounded to two decimals. Its literal Metropolis run used 12,327 steps. Three fixed heat-bath schedules passed 576 exact checks on four genuine guard bits and one coupled packet.

The checker compares unrestricted minimax paths with subset orders on all 74 labeled graphs on two to four vertices, including 11,892 subdivided states. It reconstructs optimal orders from the *printed* matchings for a six-vertex path, a five-cycle, \(K_4\), and a triple edge. It prices all 2,304 split states on a signed attachment, checks (3) at each of 18 distinguished old atoms, and reconstructs 1,500 damaged raw words from the addresses used in (6). The calibrated 144-vertex control has 528 internal edges, 4,245 raw variables and 15,910 proper clauses.

On the equal-size eight-clause YES and NO controls, the graft leaves respectively 73 and one glued words including the fallback. The two specified dense queries still give least residues \((1,0)\) and \((1,1)\). All eight indexed records on the two complete side-thirteen printers read the public query choice at its original endpoint marker and satisfy the registered \(2^{-26}\) accuracy. The control uses a known finite source and the two exact nested truth values to instantiate its physical categories. The general decision transfer uses the published polynomial gap writer. There were 672,660 literal raw and 1,927,552 nested-clause checks on the grafted inputs. [Numerical category construction](dense-physical-gibbs-checks-on-signed-matching-sources.md#reading-the-complete-physical-records)

Run `python3.13 -B experiments/check_temporary_disagreements_on_guarded_matching_sources.py` and `python3.13 -B experiments/check_alternating_cycle_distance_for_dense_gibbs_checks.py` from the project root.
