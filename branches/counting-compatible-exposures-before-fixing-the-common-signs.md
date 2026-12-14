# Counting compatible exposures before fixing the common signs

The [common-sign test](common-signs-after-exposing-the-planted-edges.md) at `f259965ea` passes the independent check. The real answers in a tree stay fixed when a literal sign changes. Each leaf is tested at a **single global vector of switches**. Resampling that vector for each leaf fails on the finite control below.

The original moment order $`256L`$ suffices. Accounting for the cylinders of signed mass zero gives the same conclusion already at $`67L`$, with no change in the other hypotheses. The three-quarter power of the degree bound stays the same. The proof still concerns a common nonnegative factorization at positive shifts and the corresponding linear feasibility bodies. It does not lower-bound unrestricted decision.

Take a simple bipartite cubic Ramanujan base, subdivide one edge and plant the $m$ resulting roles injectively at $N$ positions by $`\phi`$. At the false public mark the required parity is odd at the subdivision and even elsewhere. Write $H$ for the matrix of violated parity counts, with rows indexed by placement and role signs (one per edge, shared at its endpoints), columns by assignments. Decrease each row by any positive constant at most one that can depend on the row. Under

```math
 m\ge 2^{19},\quad 3\le d\le\lfloor m/512\rfloor,\quad
 1\le L\le\lfloor m/2^{18}\rfloor,\quad
 N\ge2^{780}Ld\max(m^{1/3},\sqrt L),
```

there is no factorization as a nonnegative linear combination in each row of the same at most $`2^L`$ nonnegative functions of Fourier degree at most $d$. As in the original claim, $`d,L`$ are integers.

## Why zero cylinders pay for the whole tree

Put $`D=\lfloor m/256\rfloor`$. Grant the [pruning rule and moving charge](tiny-shifts-on-the-planted-public-activation-rows.md#keep-the-residual-cut-count-small). After exposing edges $B$ at a leaf of charge $`u\lt L`$, let $r$ count the pruned vertices. Pruning gives

```math
 r\le128u,\qquad |B|\le u+193r/128,\qquad
 |B|-r\le66u,\qquad |B|\le194u\le D/2 .
```

The second estimate counts $u$ selected edges, half the original degree sum of deleted vertices, and the boundary allowance $`r/128`$. Every pruned vertex is isolated after removing $B$. The rest is connected. Otherwise a smaller component would still have zero boundary and be eligible for pruning. It contains more than half the vertices by the deletion bound.

Let $b$ be the answers on $B$ and write $`C_b=2^{|B|}1_{x_B=b}`$. Let $`\sigma`$ be independent fair edge signs. Use $`\Lambda_\sigma(f)=\Lambda(f(\sigma\,\cdot))`$ for the translated moving-charge functional. The projection of a solution with the defect moved to the surviving component is uniform on the edge assignments satisfying the $r$ deleted vertex equations. Indeed those rows are independent since they have support in $B$ and only the sum of all vertex rows vanishes in a connected graph. A choice satisfying them leaves an even total charge on the connected remainder, hence extends by solving on a spanning tree from leaves to root. The number of extensions is independent of the choice by linearity. Consequently

```math
 M_b=\Lambda_\sigma(C_b)=
 \begin{cases}2^r&\text{if } b\sigma_B\text{ satisfies those rows},\\[0pt]
 0&\text{otherwise},\end{cases}
 \qquad \Pr_\sigma(M_b\gt0)=2^{-r}.
```

Distinct leaves may use overlapping, incomparable edge sets. This computation conditions on the signs on **one** such set at a time, with the tree already fixed. No simultaneous exposure of all these signs is required.

## Reconstructing the leaf test

At an ordinary positive leaf condition its factor on the actual answers $b$, divide by its conditional mean and average away the unused positions. Call this mean-one function $q$. These operations preserve the degree allowance. An ordinary null cylinder contributes zero by nonnegativity. For disjoint $T$,

```math
 \Lambda_\sigma(C_b\chi_T)
 = \chi_T(\sigma)\Lambda(C_{b\sigma_B}\chi_T).
```

The rightmost functional vanishes off residual cuts by flipping a cycle in the free graph. Equivalently expand the cylinder and use that no addition of edges in $B$ could complete such a support to a cut. The union has size at most $`|B|+d\le D`$ on the needed frequencies. Thus the absolute value is at most $`M_b`$, directly by positivity on that union. This uses the low-degree argument of [Kothari, Meka and Raghavendra, version 4, Lemmas 4.2 and 4.3](https://arxiv.org/pdf/1610.02704v4#page=14). No estimate for a high-degree remainder is needed. If $`M_b=0`$ the entire signed leaf vanishes.

Fix a signing on $B$ with positive mass. Dividing the leaf value by $`M_b`$ leaves $`1+P`$ on the independent free signs with zero-mean perturbation $P$. Its squared coefficient at a residual cut $T$ is at most $`\widehat q(T)^2`$. For either proposed order $p$, the same stopping rule and [O'Donnell, May 2021 edition, hypercontractivity](https://arxiv.org/pdf/2105.10386#page=284) imply

```math
 \|P\|_p^2\le\sum_{T\ne\varnothing}(p-1)^{|T|}\widehat P(T)^2\le1/4 .
```

Indeed scale the coefficients up by $`(p-1)^{|T|/2}`$ then apply the noise operator of correlation $`1/\sqrt{p-1}`$. This works for all real $`p\ge2`$. Markov at one bounds the conditional chance of a nonpositive relative value by $`2^{-p}`$. Removing the conditioning, the chance of a bad leaf of positive signed mass is at most $`2^{-p-r}`$.

First ignore the gain in $r$. There are at most $`2^L`$ factors and $`2^{194L}`$ leaves per factor, giving the original bound $`2^{-61L}`$ at $`p=256L`$. For the refinement, each tree's paths are disjoint cylinders under uniform answers, so their $`2^{-|B|}`$ sum is at most one. With $`p=67L`$, sum over all trees to get

```math
 \sum_{\rm leaves}2^{-p-r}
 \le 2^{66(L-1)-p}\sum_{\rm leaves}2^{-|B|}
 \le 2^{-66}.
```

One vector therefore works throughout. Summing the nonnegative translated leaf values with their ordinary factor probabilities proves nonnegativity on every factor at this placement and signing. The shifted count itself has strictly negative translated value, the required contradiction.

## A separate spectral check

Write $n$ for the order of the simple cubic base and $`\lambda=2\sqrt2`$. Suppose $`\lambda_2\le\lambda`$. For a two-edge cut of smaller size $s$, the centered indicator yields $`2\ge(3-\lambda)s/2`$, hence $`s\le24`$. The side size is even because $`3s-2`$ is twice the number of internal edges. In a bipartite base three times the part imbalance has absolute value at most two. The parts must be equal, ruling out a bridge by parity and ruling out $`s=2,4`$ by $`(3s-2)/2\gt s^2/4`$.

For $`6\le s\le24`$, set $`f_i=2^{-i/2}\max(0,1-i/4)`$ on vertices at distance $i$ from the side. Outside the side, one neighbor is nearer and the other two at worst one step farther. The recurrence $`f_{i-1}+2f_{i+1}=\lambda f_i`$ for $`1\le i\le3`$ makes each contribution to the surplus nonnegative there. The layer sizes at these distances are at most two, four and eight, so $`\sum f\le s+3`$. Writing $A$ for adjacency, the two boundary incidences and centering now give

```math
 (3-\lambda)s-2+3\sqrt2/4
 \le f^\top(A-\lambda I)f
 \le(3-\lambda)(s+3)^2/n .
```

This is impossible for $`n\ge160`$. At $`n=160,s=6`$ strict separation follows by squaring, and the gain after multiplying by 160 increases by $`(3-\lambda)(s-6)(148-s)`$ from that point. This independently verifies the graph premise even well below the original size. For a small control, joining two copies of $`K_{3,3}`$ by exchanging the far endpoints of two corresponding edges gives a two-edge cut. Its biadjacency splits into the all-ones matrix of order three and that matrix with one diagonal entry changed to $`-1`$, giving $`\lambda_2=(1+\sqrt{17})/2\lt2\sqrt2`$.

### Checking where bipartiteness entered

Bipartiteness excluded the four-vertex side in that comparison. The same radial estimate also handles this case on a simple cubic graph if $`n\ge100000`$. Simplicity still excludes size two. For size four there must be five internal edges, hence a complete graph minus one edge. Give the two vertices of internal degree three value one and the other two value $`a=9/10`$. Give outside vertices at distance $i$ from the four-vertex set the values $`a\,2^{-i/2}\max(0,1-i/12)`$. Both exits start at value $a$. The same recurrence gives nonnegative surplus outside, also when the exits meet. Distance layer $`i\ge1`$ has size at most $`2^i`$. Thus

```math
 \sum f\le2+2a\sum_{i=0}^{11}2^{i/2}(1-i/12)
 =38+531\sqrt2/20\lt76.
```

The internal edge between the two unit vertices contributes twice, the other four internal edges contribute $`8a`$ and each exit contributes at least $`a^2\cdot11/(12\sqrt2)`$ at its inside end. Therefore

```math
 f^\top(A-\lambda I)f
 \ge 2+8a+2a^2\frac{11}{12\sqrt2}-\lambda(2+2a^2)
 =\frac{46}{5}-\frac{2599\sqrt2}{400}\gt\frac{1}{100}.
```

Centering gives at most $`(3-\lambda)76^2/100000\lt1/100`$. All three strict comparisons follow from $`1.4142\lt\sqrt2\lt1.4143`$. Thus only finitely many simple cubic Ramanujan graphs have edge-connectivity two. This answers the question following Proposition 36 in [Cioabă, Dewar, Grasegger and Gu, Electronic Journal of Combinatorics 30 (2023), page 21](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v30i3p12/pdf/#page=21). It is a check of the small-cut premise, with no change to the bipartite host construction. Grant the asymptotic obstruction of [Friedman, Theorem 4.2](https://arxiv.org/pdf/cs/0405020#page=34). The same finitely supported radial vector gives norm strictly above $`2\sqrt2`$ on the infinite cubic completion of this four-vertex core. The direct centering computation supplies an explicit sufficient cutoff without assumptions about graph labels. Searches for two-edge cuts in cubic Ramanujan graphs and fixed tangles do not establish priority or a sharp cutoff.

## Placement and scaling

Before choosing switches, let $`B_*=\max(m^{1/3},\sqrt L)`$. At most $`1+2|B|\le389L`$ vertices are marked by exposure or subdivision. In a smaller shore of a residual cut of size $t$ each connected piece has boundary at least two by pruning. A piece avoiding all marks retains all incident edges. Suppress the subdivision vertex, which lies outside this piece. Its boundary cannot increase and the base has no cut of size one or two. Hence $a$ marked pieces and $`b'`$ unmarked ones satisfy $`2a+3b'\le t`$. Traversing from one prescribed start per piece costs at most

```math
 (389L)^a m^{b'}\le(20B_*)^t
```

choices of starts, since the vertex count is at most $m$. The pruning expansion bounds the size by $`128t`$. An ordered composition of this many or fewer vertices, mark indicators and a rooted spanning walk in a cubic graph contribute at most $`2^{128t}2^t3^{256t}`$. This gives at most $`(2^{540}B_*)^t`$ cuts.

Grant the [conditional level bound](column-degree-on-planted-trials-at-every-positive-shift.md#all-positive-leaves-however-rare), uniform even at a positive leaf of arbitrarily small probability. At prescribed earlier images and answers the next specified cut maps uniformly to a $t$-subset of the unused positions. Its expected squared coefficient is at most $`(162d/N)^t`$. Thus the expected sum of next weights $`4(p-1)^t\widehat q(\phi(T))^2`$ on cuts of size $t$ is at most

```math
 (2^{558}B_*Ld/N)^t\le2^{-222t}
```

under $`N\ge2^{780}LdB_*`$ for either moment order. As in the [independent prescribed-path comparison](a-common-planting-after-discarding-true-activation-columns.md), multiply these estimates by conditioning on successive exposed images along **prescribed** paths. Sum even through possible earlier stops. For total first-failure charge $h$ allow $`2^h`$ compositions and $`2^{194h}`$ answer strings. The latter are prefixes before the final charge, padded in order. The tree only needs answers up to a charge strictly below $L$. Including all factors therefore costs at most $`2^L\sum_{h\ge L}2^{-27h}\lt1`$. This is the original budget. No rank discount is taken at this stage.

One placement therefore leaves weighted failure below one for every factor. At a node with sum of cut weights greater than one, at least one move has all answer continuations of cost below one. Otherwise the weighted failure through these moves is greater than one. Repetition fixes the trees before the switch argument.

For the fixed-charge reading use $`2N`$ names and the **same** paired assignment $`(x,-x)`$ for all rows. Each role can independently select one of its two copies without collisions. A monomial with supports $`U,V`$ on the copies becomes $`(-1)^{|V|}\chi_{U\triangle V}`$, preserving the degree cap and pointwise nonnegativity of each restricted factor. The sibling can still use the unrestricted all-positive assignment. Grant [Marcus, Spielman and Srivastava, version 2, Theorem 5.5](https://arxiv.org/pdf/1304.4132v2#page=9). Successive bipartite two-lifts from the complete bipartite graph of part size three give orders within a factor two and simple connected bases. For any polynomial width in the original name count take $`L=C\lceil\log_2 N\rceil`$ with a sufficiently large integer $C$. Choose $`m=\Theta((N/L)^{3/4})`$ with sufficiently small leading constant and $`d=\lfloor m/512\rfloor`$. Then $`L\le m/2^{18}`$ eventually, $`\sqrt L\le m^{1/3}`$, and $`LdB_*\le Lm^{4/3}/512`$. Thus the stated size requirement holds. Doubling the host and dropping an odd last position cost a constant in this scale. The original degree lower bound for every selection of lifts follows through the [existing affine slack comparison](column-degree-on-planted-trials-at-every-positive-shift.md#consequence-for-actual-public-lifts).

## Finite control with overlapping reads

Start from the binary three-cube with the edge $`(0,1)`$ subdivided at vertex eight. Use bit notation for signs. At the default charge the only odd vertex is eight. Each of the $`2^{13}`$ switches translates that charge by its incidence vector. There are 256 possible odd charges, each with 32 switches.

Partition the odd charges into pairs. For a charge $q$ choose $`i=2+q_0`$ and pair $q$ with $`q+e_i+e_8`$. The choice of $i$ is the same for both. Build one factor for each pair. Expose the three edges $B$ at $i$ and choose as target $`q(b)`$ the member agreeing with the observed vertex parity. Use the nonnegative factor

```math
 \big(5+3\chi_B(x)\big)\big(H_{q(b)}(x)-1\big),
```

where $H$ counts violated vertices on the complete assignment. Each target is odd. This is a fixed function of the actual assignment, independent of the signs yet to be chosen. At the two possible centers the stars overlap on one edge. Either exposure deletes just the center under pruning, as deleting one more edge leaves the remainder connected. A first candidate center zero would have left an extra pendant edge at the subdivision and required another read.

For each answer the conditioned count minus one has ordinary mean three, with eight distinct residual star frequencies of coefficient magnitude one half. The factor has mean fifteen and normalized root coefficient $`3/5`$ at $B$, forcing the root to continue when $`p=2`$ and permitting this exposure. Each of its leaves stops since the normalized squared sum is $`8/(4\cdot9)=2/9\lt1/4`$.

For the actual translated charge $y$, a normalized cylinder has mass zero or two according as its parity disagrees or agrees with $`y_i`$. In the second case its conditional count minus one evaluates to $`\mathrm{wt}(y+q(b))-1`$. Indeed each test only needs the union of two stars. Move the defect to a vertex in their large remaining component, preserving both star equations. This gives the stated value term by term. Thus each leaf fails on only 32 sign vectors. For each fixed signing exactly four answers at a tree have positive mass and all four choose the same target. Consequently the **whole factor** has negative translated value exactly on the two charges in its pair. Each tree excludes 64 switches disjoint from those excluded by other trees. Any first 127 factors leave 64 common good switches, all 128 leave none. This finite control is outside the large-size and simultaneous probability hypotheses. It uses local incidence laws only on the supports tested.

## Checks

Run `python3 -B experiments/check_one_literal_switch_list_across_distinct_exposures.py`. The [independent checker](../experiments/check_one_literal_switch_list_across_distinct_exposures.py) at `95180c5b5` builds the local laws by direct enumeration with every admissible defect location. It recovers the sign polynomials on each positive cylinder from their values. Of 8,388,608 pairs of a leaf and a switch, 4,194,304 give zero cylinder mass and 32,768 fail with positive mass. The largest factor degree is six. For the doubled reading, all 8192 placements passed 147,456 affine basis comparisons on 17 names and their copies, which determine every star parity. This supplements the [original public clause tests](../experiments/check_both_public_readings_of_a_signed_placement.py). A clean signed replay agreed.

[Lean checks](../lean/CompatibleExposureLeaves.lean) at `e945ec498` verify the spare-bit count, the weighted sum from the prefix budget and the centered radial inequality for $`s\ge6`$. Run `cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/CompatibleExposureLeaves.lean` with Lean 4.19. Only `propext`, `Classical.choice` and `Quot.sound` occur. The incidence, hypercontractivity and graph arguments are written proofs. The initial literature comparison granted the low-frequency positivity step and focused the check on simultaneous signs at different conditioned sets. No priority claim is made.
