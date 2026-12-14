# Named incidence queries for decision and verified words on guarded covers

On the independently relabelled signed covers below, **$`\Theta(\sqrt{s})`$ adaptive classical incidence reads distinguish the promises, and $`\Theta(s)`$ reads produce an original word below the strict $3m/32$ cutoff**. The lower bounds allow unlimited computation and free public role tables. The upper decision bound is distributional on the same two ensembles as the lower bound. A second test uses $`\widetilde O(\sqrt{s})`$ reads on every opposition-consistent YES and every strict-far cover, including the high-girth repaired covers. The tests act on the original signed occurrences or the sorted positive guard packets. A faithful fixed-activity mean estimator would distinguish the promises by the established energy gap. Numerical estimation of that mean on each instance is a stronger acquisition question. [Weighted source and anonymous-neighborhood result](local-gibbs-means-on-signed-covers-of-the-guarded-matching-source.md)

## Named inputs

Fix $D=65536$, $B=8D$, even $s$, and $m=Bs$. The three shores of $s$ variables and $B$ batches of $s$ proper clauses are publicly named. The sign of position $i$ in batch $j$ is its bit $`b_{ji}`$, with one denoting negation. A read specifies $j,i$, a direction and a named sheet. It returns the image under $`\pi_{ji}`$ or its inverse. The original source sizes, signs, tuple order, register domains, weights and guard order are identical and free.

On NO take independent uniform permutations. On YES take independent uniform balanced binary labels in every clause and variable fiber. Conditional on these labels, each permutation independently maps a clause label to the variable label obtained by adding the indicated entry of
```math
       d_j=(b_{j0},\,1\oplus b_{j1},\,{\bf1}_{j=0})
```
over $`\mathbb F_2`$, with independent uniform bijections in its two pools. This is precisely the unmodified planted lift followed by independent uniform renaming within every fiber. The variable labels form a perfect word with opposite first and second literals in every clause.

Restrict the NO law to connected graphs of minimum loss at least $7m/64$, and the YES law to connected graphs. These restrictions have probability $1-o(1)$. The lower-tail estimate $`2^{3s}\exp(-m/98304)`$ bounds failure of the NO loss condition. For connectedness, a uniform lift of a connected base with cycle rank $h$ reduces, after relabelling along a spanning tree, to $h$ independent uniform permutations on one fiber of size $u$. Disconnection requires a common invariant subset of size at most $u/2$. Its probability is at most $`\sum_{i=1}^{\lfloor u/2\rfloor}\binom ui^{1-h}=O(u^{2-h})`$. Use the unsigned incidence base with $u=s$ on NO and the connected two-sheet base with $u=s/2$ on YES. Both have $`h>3`$. The distributional calculations use the original uniform lifts before the adaptive girth repair. [Original loss concentration and connected planted base](local-gibbs-means-on-signed-covers-of-the-guarded-matching-source.md#constructing-the-two-old-promises)

## The first detectable collisions

Consider a deterministic adaptive algorithm making at most $`q\le s/8`$ reads and condition on its private coins. Suppress already determined forward or inverse entries. A feasible transcript specifies $`t\le q`$ distinct edges between named clause and variable vertices, with $`t_{ji}`$ per permutation. Its unconditioned NO probability is $`\prod_{ji}1/(s)_{t_{ji}}`$, where $`(a)_k`$ denotes a falling factorial. On YES, average over the balanced labels. Incompatible edge labels give zero. A compatible labelling contributes $`\prod_{ji,b}1/(s/2)_{t_{ji,b}}`$, with $b$ the clause-side label.

On an acyclic transcript the YES/NO likelihood ratio lies in $`\exp[\pm15q^2/s]`$. To verify the bound, for a prescribed pattern on $`u=u_0+u_1\le 2q`$ names of one fiber, the ratio of its balanced-label probability to its fair iid probability is
```math
           \frac{2^u(s/2)_{u_0}(s/2)_{u_1}}{(s)_u}.
```
The absolute log is at most $3u^2/s$, by $`|\log(1-x)|\le2x`$ for $`x\le1/2`$. At most $2q$ names occur in total. Similarly the ratio of the compatible permutation likelihood to $`2^t\prod_{ji}1/(s)_{t_{ji}}`$ has absolute log at most $3q^2/s$. With iid labels, the signed edge conditions in a forest have probability exactly $`2^{-t}`$, one independent equation per edge. These estimates apply to every adaptive history because its sequence of addresses is determined by its preceding answers.

Under NO a fresh image that closes a cycle must hit an already exposed vertex. Its probability is at most $2q/(s-q)$ at each reveal. Consequently total variation of the complete transcript laws is bounded above by
```math
  1-e^{-15q^2/s}\bigl(1-2q^2/(s-q)\bigr)
          \ \le\ 18q^2/s .
```
If the parenthesis is negative the trivial bound one suffices. The promise restrictions add $o(1)$ to total variation. Any constant distinguishing advantage therefore needs $`\Omega(\sqrt{s})`$ reads, including access to arbitrary named remote incidences.

For the matching upper define $`\sigma_j=\pi_{j1}\pi_{j0}^{-1}`$, a map from shore A to B. On the planting the label changes by $`f_j=1\oplus b_{j0}\oplus b_{j1}`$. Define $`P=\sigma_3^{-1}\sigma_0`$ and $`Q=\sigma_4^{-1}\sigma_1`$. Each evaluation needs four named reads. $P$ preserves the hidden bit and $Q$ flips it. Starting at any fixed A site, collect $d$ successive distinct sites of its $P$-orbit, starting with that site. Report no contradiction if the orbit closes early. Otherwise check whether a $Q$-image of these sites is in the collected set. A hit returns the two old rows of that step and the old rows along the connecting orbit segment. Their first/second equations sum to $0=1$.

There is no hit on any planting. On the unconditioned NO law $P,Q$ are independent uniform permutations. The length of a named site's cycle is uniform on $`1,\dots,s`$, and the image of the collected set is a uniform $d$-subset. Thus the exact rejection probability, using at most $8d-4$ reads, is
```math
       \frac{s-d+1}{s}
         \left(1-\frac{\binom{s-d}{d}}{\binom{s}{d}}\right).
```
At $`d=\lceil2\sqrt{s}\rceil`$ this tends to $`1-e^{-4}`$, also after the promise restriction. The returned equations certify inconsistent first/second oppositions. The implication to the SAT promise uses the specified YES class.

## A strict original word needs linear acquisition

On the planted distribution let an algorithm see the labels of both endpoints of each read as an additional privilege. Suppose $`q\le s/8192`$. For any list of $K$ proposed old words, even allowing an input-informed change of at most $`\lfloor s/128\rfloor`$ variable bits in each, its passing probability before the connectedness restriction is at most
```math
             K\left(12e^{-s/2^{21}}+e^{-m/393216}\right).
```
In particular polynomial lists have exponentially small success as $s$ grows. Conditioning on connectedness divides the bound by $1-o(1)$.

To prove it, fix the coins and the augmented transcript. In each fiber unseen labels remain uniform among the balanced completions. For each compatible specified label pattern the partial-permutation likelihood depends only on the already known endpoints and their labels. Given all labels, each remaining bijection is uniform subject to its own prescribed entries.

Fix a reported word. On shore $i$ let $`p_i`$ be its fraction of ones and $`p_{ib}`$ that fraction among sites with hidden bit $b$. If $`a\le2q`$ sites on the shore have been exposed, the average over free sites differs from $`p_i`$ by at most $a/s$. The conditional expectation of each $`p_{ib}`$ differs from the free average by at most $2a/s$, as the other members of that pool are a uniform subset of the free sites. Exposing its sampled membership by a random permutation has at most $s$ unit bounded-difference steps for the pool's count of ones. A deviation of $1/512$ in $`p_{ib}`$ requires a count deviation of $s/1024$. Except with probability $`12e^{-s/2^{21}}`$, all six pool fractions differ from their shore fractions by at most $`6q/s+1/512<1/256`$.

With these labels fixed, first draw the typed permutations without the prescribed entries. Each clause's failure probability is a product of three pool fractions or their complements. Replacing each by its shore counterpart changes the product by at most $3/256$. The shore products sum to $m/8$ across all eight repeated corners. Next force the prescribed entries by at most $q$ transpositions of images within pools. Forcing one entry this way produces a uniform conditional bijection and preserves earlier prescribed entries. A transposition changes at most two clauses. Hence the conditional mean original loss is at least $`(1/8-3/256)m-2q\ge28m/256`$. Exposing the remaining entries has at most $3m$ steps of size two. A change to $s/128$ old bits can rescue at most $Bs/128=m/128$ clauses. For the repaired word to pass, the earlier loss must be below $26m/256$, at least $m/128$ below its conditional mean. The bounded-difference bound gives $`e^{-m/393216}`$. Union bounding the reported words proves the estimate, including word selection based on the observed labels.

Conversely, two forward reads per old row give both endpoints of all $m$ opposition equations. Binary propagation returns an original perfect word on every opposition-consistent YES. All third-shore bits may be zero. Reading the third endpoints as well makes the original verification and the construction of its zero-energy guarded word explicit. Since $B$ is fixed, the actual strict-word query cost is $`\Theta(s)`$.

## Which numbered information the tests use

The claimed budgets charge the addresses in the actual occurrence compiler. Write $n=3s$ and $h=js+t$ for a clause index. The $n+5m$ logical packets get three fresh positions apiece in order. Their signed raw positions are public. In particular the old occurrence in the implication at port $i$ of clause $h$ is the fresh name $3n+15h+8+3i$. The hidden old variable index does not appear in that logical packet. In its variable wire, an old variable $v=is+u$, numbered from zero, has initial gate position $3v+1$. Its next $B$ copies are precisely those occurrence names at $`h=js+\pi_{ji}^{-1}(u)`$, in increasing $j$. The packet from slot $p$ of this ring to its successor has a fresh helper at $3(n+5m)+1+v(B+1)+p$. All other emitted packets are input independent. Thus each numbered guarded CNF row is supplied by at most two inverse reads.

In the lexicographically sorted ternary table, an interior forward wire starting at the occurrence of $(j,t,i)$, $`j\lt B-1`$, has that occurrence as its smaller copy. This anchors its sorted position independently of the value of $`\pi_{ji}(t)`$. The first forward wire and the last return wire of a variable have the same gate minimum. Their other copy is from type zero and type $B-1$, respectively, in fixed relative order and after the gate's logical packet. The private wires do not depend on the input. A public identity-permutation template therefore locates each actual ordinal. For an interior wire, read the variable sheet at its anchored occurrence and retrieve its two incident copies. This simulates the full sorted packet, including signed raw names and its known weight, in at most three named reads. The construction uses only data-independent preprocessing and polynomial total work.

Conversely the helper of that sorted interior packet discloses the named **forward** image. For an **inverse** image in batch $j$, start at the gate's publicly indexed first packet, follow its negated successor copy, and advance through the $j$ preceding types by the corresponding anchored ordinals. The four tested types cost at most five sorted reads each per incidence. Reading all sorted packets also recovers all variable occurrences, including the returns from the terminal batch. This establishes the same sharp distributional decision and word bounds for sorted, signed packet access. Numbered emitted CNF row access inherits the lower bounds by simulation.

## All far covers and an independently checkable obstruction

For any word on the first two shores with $t$ failed opposition equations, there is a complete old word of loss at most $t/4$. Apply a common fair complement to both shores and take fair third bits. Each failed opposition has both first literals false with probability $1/2$ and its third literal false independently with probability $1/2$. Other rows always pass. Try both common complements and optimally complete each independent third site to attain the bound deterministically. Hence on every $3m/32$-far source, every first/second assignment has at least $3m/8$ failed oppositions.

Omit the terminal type, costing at most $s$ equations. For each remaining original row connect its A and B endpoints by a private path of length two for an equality and length three for an inequality. Allocate two private vertices per retained row, with the spare vertex isolated for a length-two path. This is a simple graph with exactly $2m$ vertices and maximum degree $B-1$. A supplied adjacency slot requires at most one named incidence read, also when the slot is empty. Its bipartite edge-deletion distance equals the minimum number of failed retained oppositions. Every inconsistent endpoint pair costs at least one monochromatic edge. All private paths can achieve their endpoint minima simultaneously. The NO distance is at least $3m/8-s$, or a fraction at least $`1/[8(B-1)]`$ of the vertex count times the degree bound. On any opposition-consistent YES the graph is bipartite.

Goldreich and Ron's bounded-degree bipartiteness tester therefore distinguishes **every** such YES and **every** far cover with $`\widetilde O_B(\sqrt{s})`$ classical named reads, including the deterministically repaired inputs. Its odd cycle can be checked as a signed contradiction on the original row indices. All retained types also support the sorted-packet interface, at most $B$ calls per named read. The transfer uses their published tester with the public graph size, bounded degree, adjacency simulator and explicit deletion fraction above. [Goldreich and Ron, Combinatorica 19 (1999), authors' paper page](https://www.wisdom.weizmann.ac.il/~oded/p_testBIP.html)

The four-type detector itself can miss a true far input on every start. Install opposition-consistent permutations on its four types in an otherwise unrestricted NO draw. At most $4s$ old clauses change, leaving the original minimum above $3m/32$ at the fixed large $B$. The remaining random incidence types alone are connected with probability tending to one. Every tested $P$-orbit and $Q$-image still has disjoint colors. In the four-sheet, 1,024-clause control the resulting connected NO has minimum 103, with 479 unavoidable retained oppositions. The full graph returned an odd five-cycle.

The reversible incidence oracle now has a $`\widetilde O_B(s^{1/3})`$ quantum decision upper. A strict original word still requires $`\Theta(s)`$ calls on the planting. Public binary gates also give an exponential reverse moment for the complete positive split law at small linear budgets. [Coherent access and the verified word](coherent-incidence-access-and-verified-passage-on-guarded-covers.md)

## Reproduction

The four-sheet independent-permutation calculation gives 360 hits in 576 cases at $d=2$. Across 688 distinct adaptive histories the exact transcript formula agreed with 663,584 literal generating tables. A connected matched pair at 1,024 old clauses has minima zero and 102, with 514 and zero strictly passing words among 4,096. The returned YES word satisfied every one of the 87,220 guarded printed clauses and every one of its 36,936 weighted contacts. The suite compared all 174,440 numbered rows and 34,888 sorted packets across the pair. The second control checked 24,480 named adjacency slots and 768 original two-shore roundings. These experiments verify the native interface and exact finite probabilities. The increasing-size complexities follow from the proofs.

Run `python3.13 -B experiments/check_named_incidence_queries_on_guarded_covers.py` and `python3.13 -B experiments/check_testing_opposition_paths_on_guarded_covers.py` from the repository root. [Indexed packet and transcript code](../experiments/named_incidence_queries_on_guarded_covers.py) · [Adjacency adapter and original-word rounding](../experiments/testing_opposition_paths_on_guarded_covers.py)
