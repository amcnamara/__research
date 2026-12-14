# A locally feasible NAE prefix that excludes every passing word

There is a connected satisfiable proper signed 3-NAE formula on $17L-2$ sites for which uniform opposed-pair selection with incidence radius $2L+3$ always reaches a consistent prefix. The minimum number of false ordinary clauses over all words satisfying that prefix is exactly
```math
  0\quad\text{with probability }(2/3)^L,\qquad
  4L\quad\text{with probability }1-(2/3)^L.
```
The formula has $m=42L-8$ ordinary clauses. At the largest possible proper NAE gap the physical passing threshold is $(21L-4)/8$. Thus even a search over **every** repair preserving the prefix has exponentially small passing probability at a radius linear in the source size. A second construction below gives a logarithmic radius with components of size at most five in the selected prefix and tolerates erasing a positive fraction of its equations.

Use the public row order specified for each family. A pair is eligible if a single word makes its evaluated literals opposite, satisfies all previously committed pairs, and satisfies all unprocessed native NAE clauses within $r$ incidence edges of the current clause. Choose uniformly among eligible pairs. An exact completion returns a word satisfying all its chosen pairs. A dead end may return an independent fair raw word. The source and its signs are visible. Fixed literal switches at arbitrary sites preserve the assertions by a bijection on words. One failed native row loses exactly one of its two complementary ordinary OR clauses. For a proper NAE NO gap $`g>0`$, a uniformly random word fails each native row with probability $1/4$, so $`g\le1/4`$ and the ordinary gap $`\gamma=g/2\le1/8`$. The passing event is $`A=\{f<\gamma m/2\}`$. [Selection rule and the long-wire control](incidence-lookahead-on-wired-nae-clauses.md) · [Physical passing event](completing-raw-words-on-the-full-spin-reduction.md#a-low-loss-word-from-a-sampler-on-the-complete-image)

## Two paths with distant equality checks

Use two rail sites $`b_i,c_i`$ in each column $`1\le i\le3L`$. To print one equality link $u=v$, use a fresh helper $h$ and the consecutive rows
```math
       \mathop{\mathrm{NAE}}\nolimits(u,\neg v,h),\qquad
       \mathop{\mathrm{NAE}}\nolimits(u,\neg v,\neg h).
```
For either helper value the ordinary loss on this link equals $`[u\ne v]`$. Print the rows in this order.

1. Link consecutive columns on each rail by equality, completing each link's two rows before starting the next link. There are $6L-2$ links.
2. For $`i=1,\ldots,L`$, print $`\mathop{\mathrm{NAE}}\nolimits(\neg a_i,b_i,c_i)`$ with its own private anchor $`a_i`$.
3. For $`i=2L+1,\ldots,3L`$, print four equality links between $`b_i,c_i`$, each with a separate helper. There are $4L$ links.

Each native triple has three different sites, every scope of a two-row link has a private helper, and the source has connected incidence. A rail site occurs in at most twelve native rows. There are $21L-4$ native rows in all. The normalized all-zero word is a witness.

For the first row of a link each of its three pairs can be opposed with equal endpoints, by choosing the helper if needed. After a feasible pair has been selected in both rows, the rows themselves hold, forcing equal endpoints. The local solutions for any such pair of choices contain both equal endpoint orientations by complementation. The helper has no other occurrences. During the rail stage every feasible second choice consequently extends to an actual witness with all rails equal, regardless of the value of $r$. Previously processed helpers can independently be set for that orientation. The two-row steps all finish. At the end, their selected equations allow every combination of the two constant rail bits. This last statement concerns the prefix alone, which contains no cross-rail equations.

From the decision row in column $i$ the closest final link row is at incidence distance
```math
                  d_i=2(2L+1-i)+2.
```
Traversing one rail link moves one column in two incidence steps. All cross-rail rows are confined to their own column, and all helpers are private. A shortest path goes directly along one rail, with one incidence step at each end. The two rows of any final link have the same variable neighborhood and the same distance from a decision row.

When $`r\lt d_i`$, every future clause in the ball at this stage is a decision row with a free private anchor. Choose any port orientation still permitted by previous pairs. Decisions involving their own anchor never restrict the relative rail orientation, since each such anchor can be set separately. A choice of $`b_i,c_i`$ requires opposite rails. Before any such choice both orientations relative to one another are possible. Afterwards opposite rails remain possible, and all three candidate pairs in a fresh row still have an extension. This proves that every invisible decision has three eligible choices, even following an earlier cross-rail opposition. When $`r\ge d_i`$ the ball enforces both rows of at least one final link. On a history with no cross-rail opposition exactly the two anchor pairs are eligible, both extending to a full witness. On a history with a cross-rail opposition the check has no solution. The visible decisions form a suffix in the public order.

After a safe decision history the final link choices preserve full satisfiability by the same private-helper extension used on the rails. A history requiring opposite rails cannot complete all the links. It follows that the exact probability of completing at **any** nonnegative integer radius is
```math
     s_L(r)=(2/3)^{\,|\{1\le i\le L:r\lt d_i\}|}.
```
All radii $`r\le2L+3`$ leave all $L$ decisions invisible. The whole decision prefix is then always jointly feasible. On a safe prefix a true witness gives minimum loss zero. Otherwise the two rails must be opposite, so every one of the $4L$ final links pays exactly one failure. All prior rows hold under their chosen equations and the final helpers may be arbitrary. This proves the stated two-point minimum. At $`r\ge4L+2`$ a witness is returned with certainty.

## Physical cost and two ways to repair the paths

Under the independent fair fallback, the $6L-2$ rail disagreement bits are independent fair bits. On each rail the first bit and its successive differences form bijective coordinates. The rail loss alone has mean $3L-1$. For $`L\ge4`$ this exceeds the largest passing threshold by at least $L/4$, so $`P_{\rm fair}(A)\le \exp(-L/48)`$ by the binomial tail bound. For exact completion with fair fallback the passing probability is $`s_L(r)+(1-s_L(r))P_{\rm fair}(A)`$. For $`r\le2L+3`$, any procedure which takes a word obeying the full decision prefix or an independent fair fallback also has passing probability at most $`(2/3)^L+e^{-L/48}`$. A union bound for $T$ fresh attempted outputs allows arbitrary scoring and selection between them. At the original physical strengths on this YES source, $`\pi_X(A)\ge1-0.55^N`$, where $`N=\lceil\sqrt{59L-10}\rceil^2`$ for the standard padding. Cauchy–Schwarz on the same raw event gives every physical completion the bound
```math
       C(\pi,Q_T)\ \ge\space
       \frac{(1-0.55^N)^2}{T[(2/3)^L+e^{-L/48}]} .
```
This applies on the displayed proper signed NAE inputs to the physical compiler. The construction has a short publicly recoverable witness and places no hardness assumption on these particular inputs.

The extent of prefix preservation matters. In the earlier long-wire example every early equation can be kept while repairing isolated leaves at constant cost per block. Here the cost with all prefix equations fixed is extensive. If up to two committed pairs may be erased on the rails, take opposite rails throughout the decision region, then flip one rail across one corridor link so that the final endpoints agree. For the unchanged rail relations orient the private helpers to keep all selected pairs. The fresh decision anchors extend each earlier pair since the decision ports are opposite. The single cut link pays one ordinary loss and hosts at most two selected pairs. This is a passing repair at every fixed positive $`\gamma`$ for large $L$. A zero-loss reconstruction without prefix restrictions traverses the signed equality relations in the printed links, then sets each decision anchor to oppose one of its ports. This uses linear time and works under all literal switches. The original three-row obstruction also had a typical positive prefix-loss density, but its constant-size local block was visible at bounded radius. [Original prefix law](greedy-opposed-pairs-on-a-connected-nae-source.md#a-consistent-prefix-and-the-exact-fallback-law)

## Bounded prefix components with a linear erasure allowance

For all sufficiently large even $n=2q$, use $q$ disjoint groups. Group $i$ has ports $`b_i,c_i`$ and three private anchors. Print all the $3q$ rows $`\mathop{\mathrm{NAE}}\nolimits(\neg a_{ij},b_i,c_i)`$ first. Then join ports by the same paired equality links as above using one helper per edge, with the graph constructed below. In the prefix every equation component has at most five sites. The signed equality relations on their own are consistent. Traversal assigns the ports, and one choice of each anchor opposite to its first evaluated port produces a witness without the prefix restrictions.

Take $d=648$ independent uniform perfect matchings of the $n$ ports. For a fixed subset of size $`\alpha n`$, the expected total number of crossing edges is $`d\alpha(1-\alpha)n^2/(n-1)`$. This is at least $2dn/9$ for $`1/3\le\alpha\le2/3`$. Generate each matching by pairing consecutive entries of a random permutation. Interchanging two entries changes at most two crossing indicators. Exposing the $dn$ entries one at a time, the conditional mean values for two possible next entries differ by at most two, by transposing those entries in the remaining permutations of that matching. The successive centered martingale differences therefore have conditional ranges of length at most two. The conditional Hoeffding exponential bound gives
```math
      \Pr(\text{crossings}\lt dn/6)
      \le \exp\big[-2(dn/18)^2/(4dn)\big]=e^{-n}.
```
A union bound over at most $2^n$ subsets gives the lower bound $dn/6$ simultaneously on every balanced cut with probability tending to one.

Contract the two ports of each group to a vertex **for the purpose of measuring cycles**. Count loops, parallel edge pairs and simple cycles in this coarse multigraph. For length $`\ell`$, choose an ordered tuple of group vertices, the two port ends used at each group, and matching colors for the prescribed edges in at most $`q^\ell 4^\ell d^\ell`$ ways. Count only descriptions with distinct edge occurrences, including for $`\ell=2`$. In one matching, $t$ distinct prescribed disjoint edges have probability $`\prod_{j=1}^t(n-2j+1)^{-1}`$; incompatible endpoints give probability zero. Independence of matching colors bounds the probability of a prescribed cycle by $`(n-2\ell)^{-\ell}`$. For $`\ell\le n/4`$ the expected count is at most $`(4d)^\ell`$. Put
```math
    g_0=\left\lfloor\frac{\log n}{4\log(4d)}\right\rfloor,\qquad
    r_0=\lfloor g_0/4\rfloor .
```
The expected total count through $`g_0`$ is $`O(n^{1/4})`$, hence at most $`\sqrt n`$ such cycles occur with probability tending to one. Fix a realization with both properties. Delete an edge from each remaining short cycle. Join the resulting coarse components in a path by at most $q-1$ new equality links, giving one chosen port per component at most two extra incidences. Bridges preserve the girth. For every balanced port word the number of crossed equality links is now at least $`dn/6-\sqrt n`$. The total native row count $`m_0`$ is at most $3q+dn+2q=(d+5/2)n$. Each port occurs in at most $3+2(d+2)$ native rows. In particular for the maximal gap,
```math
     dn/6-\sqrt n > (d+5/2)n/8\ \ge\ \gamma m_0 .
```
The existence proof is probabilistic. Sampling the matchings and deleting short cycles suffices with probability tending to one. The girth is asserted for the coarse graph only.

For $`r\le r_0`$, all equality links touched by a decision's literal incidence ball have both group endpoints in the coarse ball of radius $r+1$. A step in the incidence graph can reach at most one new neighboring group. The induced coarse ball is a tree for large $n$, since a non-tree edge would give a cycle of length at most $`2(r+1)+1\le g_0`$. Inside every group, earlier anchor-pair choices allow both port parities, unless a port-port choice forces inequality. Every still untouched decision row can be completed with its own anchor. After any candidate choice take any satisfying group word and its complement as the group's two orientations. On the coarse tree choose orientations recursively to make every touched link equal, satisfying both of its rows regardless of its helper. All earlier equations outside the tree lie within independent groups. This constructs the one common word required by the literal lookahead rule. Every decision, under every history, therefore has all three eligible pairs.

The number $H$ of groups with at least one chosen port-port opposition is exactly $`\mathop{\mathrm{Bin}}\nolimits(q,19/27)`$. Each such group contributes one port of each color to every prefix-consistent word in normalized coordinates. With probability at least $`1-e^{-2q/729}`$, $`H\ge2q/3`$, making the port word balanced in the sense used above. Its equality failures alone exceed the actual passing threshold $`\gamma m_0`$. More strongly, with probability at least $`1-e^{-q/1458}`$, $`H\ge37q/54`$. Even an adaptive erasure of up to $`\lfloor q/54\rfloor`$ selected equations leaves at least $2q/3$ forced groups. The same loss bound holds for **every** repair of the remaining equations. Under the fair fallback a port word is balanced except with probability at most $`2e^{-n/18}`$. Thus, allowing the stated erasures and $T$ attempted words, the full physical cost is at least
```math
     \frac{(1-0.55^N)^2}{T[e^{-q/1458}+2e^{-n/18}]} .
```
Here $N$ is the original compiler's selector count for this second family. Both the ordinary clause count and the raw site count are linear in $n$. This gives exponential cost at a logarithmic incidence radius even though none of the earlier equations reaches outside a five-site group.

## Finite controls

The checker verifies 72 signed link projections and 216 rail radius and sign-switch combinations, using the literal incidence distances and propagating all possible pairs of rail orientations. At $`\gamma=1/8`$ the exact fair passing probabilities for $L=1,2$ are $1/4$ and $279/4096$. Bit tables for all $`2^{18}`$ complete Boolean words on a three-group cycle, including helpers and anchors, compare each prefix's exact ordinary minimum with a separate port-cut enumeration. At radius four all 19,683 decision histories survive for both tested switches. Full visibility excludes every history with three forced groups. On a four-group complete coupling, every prefix forcing at least three groups has minimum ordinary loss twelve against a threshold of $60/8$. A twelve-port matching fixture checks all 3,498 balanced cuts before pruning, with minimum 1,810 against a required 1,296. A separate coarse multigraph checks removal of short cycles and reconnection by bridges. [Executable checks](../experiments/gap_robust_nae_neighborhoods.py)

    python3 -B experiments/gap_robust_nae_neighborhoods.py
