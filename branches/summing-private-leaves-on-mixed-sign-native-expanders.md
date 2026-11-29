# Sampling a mixed-sign native source after summing its private leaves

At the original penalty \(t=2^{-256}\), put one signed source clause on the two ends of each edge of a connected loopless core graph and one free raw bit used only by that clause. The bare five-row printer has an exact expected-polynomial-time microscopic sampler and a deterministic relative partition FPTAS through maximum core degree **9**. The decorated printer has both algorithms through degree **13**. These bounds allow every sign at either endpoint, parallel edges with distinct leaves, and any pins on core bits. The input consists of the signed source triples, the printer choice and the pins. Choosing any unpinned occurrence-one site in each row recovers a valid set of leaves.

Degrees **10** and **14**, respectively, already permit a boundary at arbitrarily large distance to change one physical core marginal by more than \(0.377543561305\) and \(0.327431149072\). On connected examples the full importance cost of committing several roots before reading distant pins has an exact reduction to independent noisy bits. Both the root reports and their later microscopic completion are priced below.

## The two-spin weights

Write \(H_j\) for the native path sum when exactly \(j\) of its three ordered source literals are true. If \(s\) is the number of source clauses, the shared fair anchor and the independent pads give the factor \(2^{s+1}\) in the raw mass. The ordered factors for paths, helpers and decorations have been verified against literal native clauses. [Local path sum](sat-loss-at-five-row-private-junctions.md) · [Ordered private reconstruction](../experiments/winding_at_signed_five_row_junctions.py)

Sum the two possible values of the private raw leaf, including its literal sign. With \(j\) true literals among the core ends, the exact bond is \(G_j=H_j+H_{j+1}\), \(0\le j\le2\). Thus the full weight with core \(x\) fixed is
\[
 W(x)=2^{s+1}\prod_{e=uv}G_{\ell_{eu}(x_u)+\ell_{ev}(x_v)}.                  \tag{1}
\]
The source leaves given \(x\) are independent. The probability that the leaf literal of \(e\) is true is \(H_{j+1}/G_j\). Undo its sign to write its named value. Conditional on this completed source word, draw the anchor, ordered paths, helpers, decorations and pads by their native factors. This gives the full microscopic target and reverse second moment \(C=1\) whenever the core is sampled exactly.

Let \(R=G_0G_2/G_1^2\) and \(\theta=(1-\sqrt R)/(1+\sqrt R)\). Exact rational evaluation at the registered positive \(t\) gives the following outward checks. The displayed limiting tables only identify the nearby simple fractions.

| Printer | \(H\) at \(t=0\) | \(\lvert R-R(0)\rvert\) at \(2^{-256}\) | \(\theta\) at \(2^{-256}\) | Branch comparison |
|---|---|---|---|---|
| Bare | \(0,18,48,104\) | \(\lvert R-76/121\rvert<2^{-240}\) | \(0.11574325520\ldots\) | \(8\theta<1<9\theta\) |
| Decorated | \(0,36,96,256\) | \(\lvert R-8/11\rvert<2^{-240}\) | \(0.07944565356\ldots\) | \(12\theta<1<13\theta\) |

For an integer \(b\ge1\), the strict comparison \(b\theta<1\) is the rational test \((b-1)^2G_1^2<(b+1)^2G_0G_2\). Flipping either endpoint exchanges rows or columns of the bond and preserves the absolute influence.

## Deterministic counts and exact draws

For a positive matrix \(K\), summing a neighbor of cavity odds \(r\) gives the odds multiplier
\[
 M_K(r)=\frac{K_{10}+K_{11}r}{K_{00}+K_{01}r}.
\]
The maximum absolute derivative of \(\log M_K\) in \(\log r\) is \(\lvert\sqrt{K_{00}K_{11}}-\sqrt{K_{01}K_{10}}\rvert/(\sqrt{K_{00}K_{11}}+\sqrt{K_{01}K_{10}})\), by differentiation. It equals \(\theta\) for a single signed leaf bond. For \(a\) parallel bonds multiply their tables entrywise. The log cross ratios add with signs, so the derivative bound is at most \(\tanh(a\,\operatorname{atanh}\theta)\le a\theta\).

Delete the root \(v\). In the partition ratio for \(x_v=1\) versus \(x_v=0\), change its incident tables one distinct neighbor at a time. For neighbor \(w\), earlier neighbors receive the row for \(x_v=1\), later neighbors receive the row for \(x_v=0\), and \(w\) receives neither row of its removed table. The corresponding factor in the telescoping ratio is \(M_{K_{vw}}(r_w)\), with \(r_w\) the true odds in this reduced host. Recurse on \(w\). Pins contribute unary factors throughout. A nonroot of this deletion tree has lost at least the incoming occurrence. Its sum of absolute derivatives is at most \(c=(\Delta-1)\theta\), while the root's sum is at most \(\Delta\theta\).

At a truncated leaf use odds one. Every surviving, pinned or telescoped occurrence bounds its contribution to the true odds by the largest original single-edge raw odds or its reciprocal. Thus the leaf log error is at most \(B=\Delta\lceil\log_2\max_{j=0,1}\{G_{j+1}/G_j,G_j/G_{j+1}\}\rceil\). A fixed bit's log probability is 1-Lipschitz in its log odds. For \(\Delta\ge2\) the sequential log error over \(n\) free core writes cut at depth \(L\) is at most \(2nB c^L\). At depth \(n\) all calls are exact. For degrees zero and one the same estimate works with \(c=\theta\). Use a rational upper bound on \(c\) from a dyadic lower square root of \(R\). Depth \(O(\log(n/\varepsilon))\) and bounded branching give polynomial work in the input and \(1/\varepsilon\) at either registered maximum degree. Rational bit lengths grow polynomially in the number of tree nodes. In particular each odds update is a fractional linear expression in a child's numerator and denominator.

This calculation reuses the existing signed port deletion and rejection code. Let \(q\) be its exactly scored normalized sequential proposal, with \(\lvert\log(q(x)/\pi(x))\rvert\le\delta\) for every free word. For a reference word \(z\) respecting all pins, return \(W(z)/q(z)\) with \(\delta=\varepsilon/2\), \(0<\varepsilon\le1\). This estimates the full pinned native partition to relative error \(\varepsilon\). For an exact draw use \(\delta=1/8\), sample \(x\) from \(q\), and accept with probability \(W(x)q(z)/(2W(z)q(x))\). This rational is at most \(e^{1/4}/2\), and mean acceptance is at least \(e^{-1/8}/2\). Equation (1) then restores every microscopic bit. [Scored deletion and its rejection proof](eliminating-exteriors-on-dispersed-cubic-fano-ports.md)

For degrees through 8 and 12 there is a faster implementation for the draw. At a core vertex with \(a\) positive and \(b\) negative incident literals, the conditional odds are
\[
 (G_2/G_1)^a(G_0/G_1)^b R^{-j},
\]
where \(j\) counts neighbors in their favorable raw state separately per occurrence. The favorable raw bit is the XOR of the two endpoint sign bits. Use one uniform random rank among the increasing Bernoulli thresholds to update every possible input state with the same heat-bath map. The largest successive probability difference is at most \(\theta\), the maximum logistic difference for an odds step \(R^{-1}\). Unknown neighbors therefore leave a site undetermined with probability at most \(\theta\) times the number of unknown incident occurrences. This remains valid if parallel occurrences favor different values of one unknown bit.

Use deterministic sweeps and replay successively doubled past intervals with their old maps intact. If all site uncertainty probabilities start a sweep at most \(u\), they all finish at most \(\Delta\theta u\). After \(h\) sweeps the probability of any uncertainty is at most \(n(\Delta\theta)^h\). Coupling to a stationary past proves exactness, and doubling takes \(O(n(1+\log(n+1))/(1-\Delta\theta))\) expected elementary updates. Drawing the uniform rank by refining dyadic bits against the rational thresholds has bounded expected cost at fixed degree.

## Mixed signs on a growing expander

Orient each forward permutation edge of the square Margulis–Gabber–Galil graph from tail to head. Drop loops and retain parallel edges with distinct leaves. Give its core literals signs \(+,-\). Deleting each fixed point preserves equal indegree and outdegree at every site; the minority fraction among its core occurrences is exactly \(1/2\). Two further directed cycles can raise the maximum degree to 12 in the decorated example. The loop-deleted graphs keep the original edge boundary of every shore. Bounded degree and uniform edge expansion force linear treewidth by the balanced-separator bound, and the source incidence graph contains a subdivision of the core. Every source clause can be satisfied by setting its private leaf literal true. [Formalized expander estimate](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html)

The previous unsummed single-site proposal reads its entire remaining neighborhood on an ambiguous update. On the side-three, five and eight inputs its computed maximum mean read count exceeds 11 on both printers. Its uniform minority-polarity guarantee permits fractions \(1/237\) and \(1/187\), respectively. Exact elimination moves this balanced family into the contractive range. [Earlier proposal and its sharp local test](exact-native-draws-and-counts-at-unbounded-unate-degree.md)

## A persistent boundary at the first excluded degree

Take \(d=10\) or \(14\) as appropriate. Make \(k\) depth-\(L\) regular tree balls on each of two shores, each root with \(d\) children and each internal nonroot with \(d-1\). Use opposite bipartite colors for the two shores' roots. List each shore's \(M\) leaves and join opposite-shore indices \(i\) and \(i+j\bmod M\) for \(0\le j<d-1\). This is a connected simple \(d\)-regular bipartite graph for \(L,k\ge1\). The leaf connector includes shifts zero and one, and every core ball retains its whole tree interior. Alternate \(++\) and \(--\) edge types along an even Euler circuit. Each vertex then has half of each type.

In spins \(\sigma=\pm1\), a positive-literal table has coupling \(J=\tfrac14\log R<0\) and an equal field \(\tfrac14\log(G_2/G_0)\) on its two ends. The \(--\) table reverses both fields. The fields cancel exactly, including at the shell; switching the spins of one bipartition yields the zero-field ferromagnet with \(\tanh\lvert J\rvert=\theta\). Pin all leaves of a tested ball to one value in these ferromagnetic coordinates. Connector factors between pinned leaves become constants. If \(m_L\) is the root magnetization for the positive shell, the negative shell reverses it. Put
\[
 F_b(z)=\tanh(b\,\operatorname{atanh}(\theta z)),\qquad
 m_L=F_d(F_{d-1}^{\,L-1}(1)).
\]
The lower rational values \(0.1157\) and \(0.0794\) of \(\theta\) already give \(F_{d-1}(1/4)>1/4\), by raising \((1+\theta/4)/(1-\theta/4)\) to \(d-1\). Hence arbitrarily distant shells change the one-probability by \(m_L>1/4\).

The decreasing iterates from 1 converge to the unique positive solution \(z_*\) of \(F_{d-1}(z)=z\). Indeed \(\operatorname{atanh}(\theta z)/\operatorname{atanh}(z)\) is a weighted mean of \(\theta^{2j+1}\) with weights proportional to \(z^{2j+1}/(2j+1)\). Increasing \(z\) strictly shifts this mean toward the smaller terms. At zero the limiting ratio is \(\theta>1/(d-1)\), and at one it is zero. Bisection with outward rational bounds on \(\theta\) gives
\[
 \lfloor10^{12}F_d(z_*)\rfloor=
 \begin{cases}377543561305 &\text{bare},\\327431149072 &\text{decorated}.\end{cases}
\]
Thus the next integer degree genuinely loses uniform spatial mixing over all pins. Given the pins, the remaining free core is a forest; direct two-state messages give its exact partition and permit exact native draws at either degree.

## Full microscopic cost when reporting roots before reading shells

Let one hidden switch \(h_i\) set the pinned shell of each of the \(k\) first-shore balls. The other shore's pins and all signed clauses are public. A procedure may adaptively read up to \(b\) individual switches, with shared random coins, before committing the \(k\) physical root bits. After that it may read all pins and complete the word. A root-only radius below \(L\) gives the special case with no switch information. Under each fixed input, the true root errors relative to the \(k\) preferred orientations are independent Bernoulli variables of parameter \(p=(1-m_L)/2\). All exterior interactions among pinned shells have canceled from these normalized probabilities. The field cancellation makes \(p\) common even when different balls have different placements of their \(++\) edges.

For every proposed root law, data processing bounds the full reverse moment below by its root moment. To attain equality, retain all reported roots as additional pins, compute each free tree's upward messages, draw every remaining core from its exact conditional, and apply the raw-leaf and ordered microscopic reconstruction. This takes polynomial bit time in the printed input. The same equality holds for the maximum pointwise density ratio.

In particular the exact minimax no-read moment is \((1+m_L^2)^k\). For uniform switches and a fixed root report \(x\), the mean of \(P_h(x)^2\) is \([(1+m_L^2)/4]^k\); a common root law \(Q\) has \(\sum_x 1/Q(x)\ge4^k\). Fair independent reports followed by the conditional completion attain equality for every switch. This lower bound permits arbitrary shared randomness and correlations among the reports.

More generally the full minimax value is exactly the thermal path's binomial layer optimization. With \(u=k-b\), the possible symmetrized error-count laws are \(\operatorname{Bin}(u,1/2)*\nu\), where \(\nu\) is any law on \(0,\ldots,b\). Uniformly masking and permuting the switches can only reduce the worst cost. In a padded adaptive transcript the unread switches are still independent fair bits. Conversely read a uniform \(b\)-subset, deliberately reverse a uniform subset of the \(\nu\)-chosen size and fill the unread reports fairly. These arguments use only the noisy root law, and the conditional forest draw transfers each achievable value to the full printer. [Finite minimax formula, scored proposal and sharp estimates](thermal-query-threshold-on-a-signed-equality-path.md)

For fixed \(d,L\), put \(\delta=(m_Lk-b)_+\). The sharp path bounds give \(c_p\exp(c_p\delta^2/k)\le C^*\le A_p\exp(A_p\delta^2/k)\). Thus \(b=m_Lk+O(1)\) suffices for bounded full moment, and a fixed fractional deficit forces exponential cost. For the maximum likelihood ratio the exact comparison within factor 2048 is \(\max\{1,2^{k-b}(1-p)^k\}\). An exact draw for every switch requires all \(k\) reads before reporting. For \(u>0\) the attainable count generating function vanishes at \(-1\), whereas the true one equals \(m_L^k>0\). These are bounds on the stated order of reading and reporting; with all pins available at the outset forest sampling is exact. [Pointwise count rule and bounds](pointwise-sign-reads-on-the-thermal-path.md)

## Reproduction

    python3 -B experiments/check_native_sampling_after_summing_private_leaves.py

The checker sums every literal native assignment of one signed clause in both printers, compares signed parallel bonds with raw-leaf enumeration, checks the common random maps under partial information and verifies full microscopic atoms. It checks genuinely truncated cold odds on cycles, draws complete mixed-sign expander words, compares the unpinned side-three partitions with direct summation and scores pinned traces at larger sides. Independently summing the signed tree edges checks the boundary gaps at depths one and two before taking the infinite-radius limit. The staged controls compare full native root probabilities and layer prices under each switch and draw a microscopic completion with a committed root. [Sampler and exact forest conditional](../experiments/native_sampling_after_summing_private_leaves.py) · [Reproducible controls](../experiments/check_native_sampling_after_summing_private_leaves.py)
