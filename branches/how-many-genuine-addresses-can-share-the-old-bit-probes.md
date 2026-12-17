# How many genuine addresses can share the old bit probes?

December 17, 2026. BIAS, family 947, r1875.

For the [ordinary dense law](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator) a larger separation guarantee requires substantially more reads per reported bit than obtaining some inverse-polynomial signed gap. With $n$ old bits and a shared store of at most $`n+O(k)`$ bits prepared before the measurements, even $`c n/k^2`$ reads **per bit** for a sufficiently small constant $c$ cannot achieve the sufficient absolute advantage. At $`\Theta(n/k^3)`$ reads per bit, with an adequate constant, the largest averaged signed gap has order
```math
                         k\log k\,2^{-26k}.
```
This improves the [single-change construction](reading-the-old-store-separately-at-each-changed-position.md#making-one-measurement-at-the-indicated-positions) by a logarithmically enhanced linear factor in $k$ and gives the matching upper bound. The lower example spreads one parity across sets of physical positions, each set giving the same bit on many addresses. The cost of acquiring the old word remains separate.

## Statement and data

Keep the [same model and scores](reading-the-old-store-separately-at-each-changed-position.md#the-resource-and-the-comparison), including fixed correction size $h$, $S$ stored bits and common report randomness. The address parameter is one. Write $`n=m_0=\lfloor 2^k/k^3\rfloor`$ for the old length, $`m=2^k`$, $`q=26k`$ for the measured length, $`d\in[k^2,2k^2)`$ for the number of latent sites and $`r=2k`$ for the walk length. All the old clauses can be used in preprocessing. The bound is uniform in the old proper unique formula **before** the random old literal flips. It concerns the mean over flips, hence applies to the requirement of succeeding on every sufficiently large member.

Use a store $`Y(x)\in\{0,1\}^S`$, an arbitrary function of the uniform old word $x$ induced by the flips. This representation is only for analysis. Giving completely arbitrary functions here already allows the processor enough time to find $x$. The fresh measurements are independent of this function. Giving their entire specification and the remaining independent data to the separate reporting algorithms is harmless. Their only access to the old flips is through $Y$. There is one binary decision tree of depth at most $t$ for each reported bit after fixing the exterior and coins, including each bit of the correction support and table. It suffices to charge $`O_h(k)`$ such header bits. There is no shared access to another output's probe replies. Every position of the print can participate.

Let $`G(x)`$ be the mean actual score minus the mean substituted score at that old word. The score is the sign of the cut difference, multiplied by the indicator of distinct hits. We keep all failed calls and make no promise conditioning. For any fixed $`a\ge0`$, there are constants $c$ and $C$ depending only on $a$, $h$ and the header bound such that
```math
      S\le n+ak,\qquad t\le c n/k^2
      \quad\Longrightarrow\quad
      \mathbb E_x|G(x)|\le C(1+k^4t/n)\log k\,2^{-q}.                 \qquad (1)
```
The right hand side is much smaller than $`m^{-1}`$. The [actual-pair transfer](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) would require a gap at least that large for the stated sufficient constant. One can drop the absolute value inside the expectation if testing only a single oriented guarantee.

## Two facts about the printed law

Fix the input order and physical polarities independently of the old flips. Freeze all report and preprocessing coins. Work with $`S=n+\lceil ak\rceil`$ by padding. Write the measured address as $`Qx+e`$ in physical old coordinates. The binary matrix $Q$ has $q$ independent uniform rows. The original raw measurement rows are retained, including every prefix of every summand.

For each possible correction support $J$, a proposed address $w$ determines the correction readings from known data and at most $h$ additional affine bits of $x$, written $`L_J x`$ with constants absorbed separately. Indeed for each measured bit reserve one raw summand avoiding all private prefix, copy and answer sites in $J$. A partial aggregate containing that summand can use the proposed aggregate plus its remaining terms. An inspected source position before the nonlinear part needs at most one such bit. Later gates are evaluated from the proposal and known data. This is the [same reserved-row convention](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) for both scores. Thus for fixed support, fixed nonzero $`\alpha\in\mathbb F_2^q`$ and fixed $`\beta\in\mathbb F_2^h`$, the row
```math
                            P=\alpha Q+\beta L_J
```
is uniform, by retaining at least one unused raw row in a bit selected by $`\alpha`$. The collection of these rows can be indexed in advance and uses only the early data. The terms need not be jointly independent. The choice among them can depend on the late data.

On a full-weight proposal write $`\delta`$ for the vector of toggled sites and $v$ for the initial latent word. The change on the upper triangle of the physical array, in canonical coordinates before the known relabeling, is
```math
                  D_\delta(v)_{ij}=\delta_i\delta_j+
                         \delta_i v_j+\delta_j v_i,\qquad i\le j.
```
Only $`rd\le4k^3`$ positions can occur, namely diagonal or edge positions meeting the support of $`\delta`$. The constant uses at most $`3k^2`$ positions. Each column multiplying a latent bit uses at most $`2k`$. Polarity disappears on taking differences. All other positions of the parity cancel. Conditional on the walk data, the $v$ values across the $`2^q`$ distinct addresses are uniform independent through $`2k^5`$ by the original random polynomial evaluations. We will need this last fact **simultaneously** for choices made after inspecting those polynomials.

## Restricting an arbitrary stored word

Choose a large fixed integer $B$ in terms of the header bound, $a$ and $h$. Take it at least $`2^{20}`$, increasing it as necessary below. Let $`H=B^2 k`$. Sample a uniform set $I$ of $H$ store indices independently of everything. This is an analysis variable. Restrict the store outside $I$ to its actual values. Nothing requires the store itself to be uniform, injective or linear.

For comparison, [Rossman, Lemma 3.1](https://www.math.toronto.edu/rossman/criticality-circuits.pdf#page=3) bounds the syntactic depth of a restricted decision tree using the binomial law of a random path under a random restriction. Here the outside values can be a fixed, adverse string. We need one restriction for the many bits in a selected set of array positions, and only a small exceptional fraction along the actual assignments. The following counting argument uses pairs of queries.

Fix one address $w$ and the whole exterior. Its change determines a set of at most $`4k^3`$ potentially relevant mask bits. Partition by the following procedure on store assignments.

1. Follow the header trees and fix all newly read sample cells to their answers. Stop as bad if this fixes more than $`2k`$ cells. On a fixed word the header reads at most $`O_h(kt)`$ distinct cells. The hypergeometric union bound gives failure at most
```math
               \binom{O_h(kt)}{2k}(H/S)^{2k}\le 2^{-100k}
```
for large $k$. If the top entry is too small the probability is zero.

2. If a remaining relevant tree, restricted by all values fixed so far, can ask two free questions on a path, select such a tree and such a pair of **first two** free questions in fixed order. Fix both cells to their actual values. Repeat, stopping as bad upon taking $k$ pairs. Eliminate repetitions along any path first, and extend all trees to every possible stored word with the same depth cap.

For a fixed full stored word $y$ all pairs selected in a given tree lie in a list of size at most $`t^2`$ determined before sampling $I$. The first free question lies on its path at $y$. To reach the second, take either answer there and follow $y$ until the next free question. A node with subtrees of depth at most $`t-1`$ thus adds at most $`2(t-1)`$ choices to the list for its actual child. This also explains why just taking pairs on the actual path would be invalid. The pairs taken by the procedure are disjoint. The chance of $k$ such pairs in $I$ is at most
```math
       \binom{\lfloor4k^3t^2\rfloor}k (H/S)^{2k}
               \le (4\exp(1)c^2 B^4)^k\le2^{-100k}
```
by taking $c$ small enough. [TwoLiveReads.Reader.firstPair and bankBound](../lean/TwoLiveReadsAfterFixingAnArbitraryStore.lean) check the list inclusion and size.

This is a partition into cells determined by the values outside $I$ and at most $`4k`$ more bits in $I$. At each step the next positions are chosen from the restricted trees, before looking at those extra bits. A good cell has constant header. Each remaining output on the selected positions is constant or affine in a **single** still free sample bit. Two outputs can of course use the same bit.

The bad-path probabilities hold for every fixed word, exterior and proposal, using randomness only from $I$. In particular they hold for the true proposal chosen using $x$ and also for a substituted proposal. We charge the two bad events directly, before expanding the signed difference. There is no need to find a single good restriction for all choices of the toggled positions.

## What survives the restriction

Use the shorthand $`\chi_b(u)=(-1)^{b\cdot u}`$. Choose any orientation $`\omega(x)\in\{-1,1\}`$ before the random data and include it when averaging the difference. This allows the absolute value in (1). For fixed $I$ and fixed old word $x$, consider **all** cells through $x$ of the form
```math
        {\cal C}(T)=\{x':Y(x')_{I^c\cup T}=Y(x)_{I^c\cup T}\},
        \qquad T\subseteq I,\quad |T|\le4k .
```
They depend on no measurement rows. The actual partition selects some of them later. For $B$ sufficiently large, the number of choices of $T$, patterns on $T$, possible headers, row pairs $`(\alpha,\beta)`$, either orientation $`\omega`$ or the constant one, and an additional set of at most $k$ sample cells with a binary value per cell, **multiplied together**, is at most $`2^{Bk/1000}`$. Indeed the set costs are bounded by $`2^{O(k\log B)}`$, and all other exponents are linear in $k$ with constants fixed before $B$. Take $`a+1\le B/1000`$ as well.

Except with probability at most $`2^{-100k}`$ over $x$, all the cells through it have at least $`2^{H-Bk/128}`$ old words. For each $T$, count at most $`2^{S-H+|T|}`$ possible stored patterns defining a cell and charge small cells by their cardinality divided by $`2^n`$. This argument permits many-to-one and nonlinear storage.

For one such cell define
```math
 F_{{\cal C},P}(A)=\mathbb E_{x'\in{\cal C}}
              \omega(x')\chi_P(x')\chi_A(Y(x')_I),
                 \qquad A\in\mathbb F_2^I.
```
Condition on $I$, $x$ and the stored function. For a fixed $J$, nonzero $`\alpha`$ and any $`\beta`$, the second moment over the measuring rows of **each** of these coefficients is $`1/|{\cal C}|`$, by orthogonality in $P$. Hence, except with probability at most $`2^{-100k}`$, the following hold simultaneously through $x$:
```math
 \begin{aligned}
     \sum_A |F_{{\cal C},P}(A)|^2 &\le 2^{Bk/32},\\[0pt]
     |F_{{\cal C},P}(A)| &\le 2^{-Bk/16}
                                   && (|A|\le H/3).
 \end{aligned}                                                        \qquad (2)
```
For the first use Markov and the count above. For the second use the same second moment on at most $`2^{H H_2(1/3)}`$ coefficients, with $`H_2`$ binary entropy in bits. The exponent loss $`(1-H_2(1/3))H`$ dominates the linear losses in $`Bk`$. These bounds apply also to orientation one. In particular on such a cell, Fourier inversion using $`A=0`$ and $`\beta=0`$ gives
```math
      2^q\Pr_{x'\in{\cal C}}[Qx'+e=w]\le 2
```
for every $w$. This prevents a small number of problematic proposals being charged by an exponential conditioning factor.

### Why a pointwise bound suffices

For a fixed $w$ and exterior, let $`s_w(x)`$ denote the proposed score evaluated with the true reader output for $x$ and the reserved convention. The exact quantity to average over uniform $w$ and $x$ is
```math
    \omega(x)s_w(x)\big(2^q{\bf1}_{Qx+e=w}-1\big).
```
Replace it by its average within each good cell of the partition for that proposal. This preserves the sum. Bad paths were already charged. Discarding cells that fail the size or moment conditions for that cell costs at most $`(2^q+1)2^{1-100k}`$, since the preceding exceptional bounds held even for all possible cells through $x$.

At a good cell the support, correction table and all header checks are fixed. The combined mask parity on the change is affine on the remaining sample coordinates with coefficient $`A_w`$ extended by zero on $T$. The correction sign has a Walsh expansion on the at most $h$ affine nuisance bits with every coefficient of magnitude at most one. Thus the absolute value of the **cell average** above is at most
```math
          \min\left\{3,\quad
          \sum_{\alpha\ne0,\ \beta}
                |F_{{\cal C},\alpha Q+\beta L_J}(A_w)|\right\}.           \qquad (3)
```
Here the zero frequency of the address cancels exactly. Expressions (2) and (3) are valid whatever the late, header and support selection rules. The cap three uses the cell probability estimate. From this point we average over uniform $w$ and uniform $x$, bounding the value assigned to each point by its cell. We can thus charge additional exceptional events involving the path at $x$ without supposing they are constant on that cell.

## Many latent columns or small sample support

At the actual stored word $y$ form a binary matrix $D$ with one row per memory location and one column per array position. At a valid header the entry is the change of the individual raw mask bit under a single memory flip, on the **same** tape, holding the header and its validity decision fixed. At a malformed header take the zero matrix for the fixed fallback. This convention matters. Rechecking validity after the flip could charge extra header probes. The header was fixed throughout the remaining store subcube. Thus this derivative is the correct one on every still free cell and is zero at every location unread on the actual path for this output. In particular each column has weight at most $t$. These finite differences use the reader's extension to arbitrary stores. They are defined without reference to $I$ or the proposed address.

After restriction on a good cell, the coefficient $`A_w`$ equals
```math
          \big[D D_\delta(v)\big]_{I\setminus T}
             =\big[g_\delta+M_\delta v\big]_{I\setminus T}                \qquad (4)
```
with zeros inserted on $T$. Indeed each relevant bit is unary on the entire remaining store subcube, so its coefficient is its derivative at the particular $y$. The same derivatives work through this $y$ for all the proposed changes. From the support bounds on the array,
```math
               |g_\delta|\le 3k^2t,\qquad
               |(M_\delta)_{\cdot j}|\le 2kt
```
on the full store.

Suppose the restriction of $`M_\delta`$ to $`I\setminus T`$ has rank below $`Bk`$. Then the rank on $I$ is at most $`(B+4)k`$. Except with probability at most $`2^{-100k}`$ over $I$, this implies $`|A_w|\le H/3`$. To see it, sample the $H$ indices in order without replacement. Until the rank exceeds $`(B+4)k`$, choose pivot columns for the span of the rows seen so far. Every nonzero row in that span must meet a pivot column. The union of their supports on the store together with the support of $`g_\delta`$ has size at most
```math
                    (2(B+4)+3)k^2 t .
```
[TwoLiveReads.dependentRows](../lean/TwoLiveReadsAfterFixingAnArbitraryStore.lean) checks the counting step. At every draw, conditional on all preceding draws, the chance to hit this union is at most $`2^{-200}`$ for $c$ small enough, since $`S-H\ge n/2`$. After exceeding the rank limit score no more hits. If the rank stays within the limit, all possible nonzero positions of (4) are hits or rank increases. There are at most $`(B+4)k\lt H/12`$ increases. A union over the choices of at least $`H/4`$ specified hits gives the stated exception. This proof is for each fixed $w$, reader, word and print independently of $I$, and is uniform in the later erasures $T$. By (2) the low-rank contribution to (3) off that exception is exponentially small in $`Bk`$.

## Paying for adaptive selection after the latent table is visible

A common derivative matrix is essential here. Choosing an independent matrix for each proposal would invalidate the argument.

Call a memory location heavy at the current stored word if it is read by more than
```math
                         U=C_0(1+k^4 t/n)
```
array output routines. There are at most $`3k^4t/U`$ such locations in the full store by counting incidences. Choose the constant $`C_0`$ sufficiently large in terms of $B$. The chance over $I$ of sampling more than $k$ of them is at most
```math
             \binom Hk(3/C_0)^k\le 2^{-100k}.
```
This event too can use the **actual**, late-dependent reader, since $I$ is independent. By the cap in (3) it is negligible.

Set the heavy rows to zero in the sample derivative matrix, retaining the matrix $`D'`$ of size $H$ by at most $`3k^4`$. There are at most
```math
                     2^{C_1 k(1+k^4 t/n)\log_2 k}
```
possible matrices because each row has at most $U$ ones. Here and below constants can absorb $B$ and $`C_0`$. This count uses the sample only. It is independent of how the reader computes a bit or which part of the generating data it uses.

Now fix $x$, $I$, the early data and the whole walk, excluding the independent initial vector polynomials. **For a single fixed possible matrix** $`D'`$ define a bounded envelope at each proposal $w$ and latent value $v$ as follows.

* Take all $T$ as above and a further set $Z$ of at most $k$ erased rows for the heavy positions. Use all possible correction supports $J$. Only include cells satisfying the size and Fourier bounds (2). For each such choice, compute the coefficient on $`I\setminus(T\cup Z)`$ by (4) using $`D'`$. Require that its linear part in $v$ have rank at least $`(B-1)k`$.
* Extend the coefficient by zero on $T$ and by every binary possibility on $`Z\setminus T`$. Maximize (3) over these choices. An empty maximum or a list without distinct hits gives zero. Divide by three to obtain $`0\le Z_w(v)\le1`$.

If the original restricted rank was at least $`Bk`$, erasing $k$ heavy rows leaves at least the required rank. The envelope therefore dominates the high-rank term up to the stated factor three. The maximizing cell, support and heavy rows can depend on the proposal. The only item required to be common across different addresses, besides the fixed data, is $`D'`$.

Under an ideal uniform $v$ for one proposal and one term in the envelope, the resulting coefficient is uniform on an affine space of size at least $`2^{(B-1)k}`$. Cauchy and (2) bound its expected absolute Fourier value by
```math
                   2^{(Bk/32-(B-1)k)/2}.
```
After summing all the choices and frequencies, a bound of $`2^{-100k}`$ remains for the mean of each envelope. There is no conditioning on how the reader selects $`D'`$.

To pass to the actual table use a factorial moment. The $`Z_w(v_w)`$ are independent through $`2k^5`$ distinct proposals for this fixed matrix. They need not have equal means. For an integer $s$ up to that order, the expected sum of ordered distinct $s$-fold products is at most $`(2^{q-100k})^s`$. If their total is at least $s$, this sum is at least one, by extending each partial product using remaining mass at least one. Take
```math
                 s=\left\lceil C_2(1+k^4t/n)\log_2 k\right\rceil .
```
This is $`O(k^2\log k)`$ and is within the independence order. A union over the possible $`D'`$ gives failure at most $`2^{-100k}`$ for a sufficiently large constant $`C_2`$. Thus all choices together still cost at most $`3s/2^q`$ on the average over $w$, outside the failure event. Integrate over the frozen data, **including** $x$ and $I$. There is no union over all stored words. The low-rank and bad-event costs above are negligible, proving (1).

This is where it matters that the reader sees the print before reporting but does not get the proposed address used later to evaluate a given report. Free access to that address at each call could select fresh derivatives.

## A matching construction at the first useful probe order

Take $`S=n`$ and store the old word. This part is a data-structure upper bound. It costs unrestricted work in general. The previously tested full-rank odd formulas allow polynomial-time construction using their parity equations. The receiving algorithm gets no supplied answer. We show that for $`t=O(n/k^3)`$ with a suitable constant it can obtain expected real separation minus substituted separation of order $`k\log k\,2^{-q}`$, counting only distinct-hit scores as in (1).

Use the [physical table and the root partition](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#finding-the-questions-without-a-layout) on the erased old sites. The signed computation uses the quotient on the **whole** free suffix to identify the groups. [Incidence with the diagonal](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#reading-the-boundary-from-the-signed-clauses) identifies each edge by its two sites. A key gives both signed readings and their difference. Full measurement rank gives uniform proposals on drawing a uniform old word, and the table can be weighted by key multiplicity. In particular the physical reader can enumerate all root classes and sample uniform measured entries in one by linear algebra. These computations do not use the contents of the store.

Take
```math
                 p=\lfloor 2^{-20} k\log_2 k\rfloor
```
target differences on the **same** root, with distinct full indices at each target. Require at least $`k/2`$ groups where in each target there is exactly one hit. For such a group and each of its sites $u$, let $`I_u`$ be the targets hitting $u$. We seek many disjoint sets of array positions, each with parity one against **every** target.

Use sites $v$ outside all groups hit anywhere in the targets. For each $u$ with nonempty $`I_u`$, the edge $`\{u,v\}`$ has a pattern on the targets which is zero off $`I_u`$ and is exactly the list of initial bits of $v$ on $`I_u`$. The reader needs only the pattern of the signed **differences**. Partition as many of these edges as possible into disjoint pairs of complementary patterns on $`I_u`$. Each pair has sum exactly the indicator of $`I_u`$. Require at least $`\lfloor d/10\rfloor`$ pairs per nonempty site. To form a set take one such pair per nonempty site in a single group. Their sum is all ones. Taking successive pairs and using all the qualifying groups gives $`\Omega(kd)`$ disjoint sets, as the second site always lies outside. These sets use actual edge names.

### Why enough targets are available

We give the probability argument for sampling one uniform root class and drawing $`k^2`$ entries there, taking the first $p$ of full change. On the good rank and grouping event these samples can equivalently be drawn on the underlying root and suffix coordinates before inspecting the data. Ignore repetitions at first, losing at most $`k^4/2^{24k}`$ by a union bound. The following estimates are on those underlying samples. The public tests and rank checks can be charged separately. All tests needed for accepting a set of targets can be carried out on the signed data.

* At a uniform root the $`2k`$ high visits are iid uniform on $`M\ge512k`$ groups. The number in singleton groups has expectation $`2k(1-1/M)^{2k-1}`$ and variance $`O(k)`$ by bounded differences, since changing a label affects at most two singleton counts. Thus there are enough singleton groups with probability tending to one. Conditional on the high labels let the probability of full change over fresh lows be $`p_H`$. Its mean is $`(d)_r/d^r`$, bounded below by a constant. Consequently with probability bounded below, both the singleton condition holds and $`p_H`$ is bounded below by a constant.
* For this fixed high list, all the low lists at the drawn distinct points are independent through the required count. With probability tending to one we get at least $p$ full changes. At the accepted targets the sites within each singleton group are independent uniform, since full change in that group is automatic. Each $`I_u`$ therefore has binomial marginal of mean $`p/L\le 2^{-10}\log_2 k`$, using $`L\ge k/1024`$. A binomial upper tail at $`\tfrac12\log_2 k`$ and a union over at most $`2k^2`$ sites give simultaneous success with probability tending to one. Indeed the exponent from $`(2\exp(1)/1024)^{(\log_2 k)/2}`$ beats this union.
* There are at least $`d(1-2k/M)`$ outside sites. Their initial bits on the targets are independent fair, by the polynomial evaluation order. For fixed $u$ each of at most $`\sqrt k`$ patterns therefore has expected multiplicity at least $`d/(2\sqrt k)`$. By a binomial bound all multiplicities exceed half their respective means simultaneously, outside a vanishing probability. Pairing complements now gives the required number. Dependence between different choices of $u$ needs no additional assumption.
* We also check that the selected columns are independent and that no other measured address has its change in their span. At a fixed nonzero increment, the rank in $v$ of the map $`D_\delta(v)`$ is $`d-1`$, since its linear part vanishes precisely on the line through $`\delta`$. Condition on the candidate points and walk labels, including those used to accept the targets. Expose just the initial values at the targets in order. The chance of a dependence is at most $`p\,2^{p-d+1}`$. Any additional point has a uniform initial value independently of the exposed ones. When its change is nonzero, the same estimate for membership costs at most $`2^{p-d+1}`$. Union over $`2^q`$ points is still negligible. Every measured increment is nonzero on the good high event. For this test only the target initials and one additional point need be jointly independent. Charge the failure of this test and of the pairing separately.

For the last public check the table must distinguish all $`2^q`$ addresses. One may test full key rank and distinctness of all table changes. The same rank calculation on pairs of points gives distinctness simultaneously outside a negligible probability, and forces full key rank on full measurement rank. Thus there is a constant probability of passing all requirements.

### The cut and its sign

Choose a nonzero old linear question $P$ constant in value on the old words giving the target columns. Those words form a union of cosets of the key kernel. Solve the linear conditions on that kernel and differences of representatives. A nonzero linear part of a root measurement is one possible question because all targets have the same root. Take the first nonzero solution in fixed order. Write $b$ for its common answer on representatives. The reader gets $b$ from the table, without seeing the true key.

Sample a uniform mask orthogonal to all targets by solving the binary linear system. For one of the sets of positions toggle every bit by $`1+b`$. Split the old indices used by $P$ evenly over the disjoint sets. At each position in such a set also toggle its bit by the sum of the assigned old bits, probing them from the store. Each position redoes its own reads. The most it uses is $`O(n/(kd))=O(n/k^3)`$. The difference against each target is $`1+b+P\cdot x`$. On a matching actual entry this equals one. On any other measured entry the difference is fair because the column is outside the span. Every target is checked to have distinct hits, visible as full weight on the diagonal.

On the accepted exterior, with full key rank, the genuine entry is one of these targets with probability $`p/2^q`$ over old flips. The corresponding expected sign including all the other entries is $`-p/2^q`$. Under substitution, for any fixed proposal the signed mean over $x$ is zero, since $P$ is nonzero and chosen without looking at $x$. This comparison is made **after** fixing the exterior but **before** conditioning on the actual old entry. It follows that the magnitude of the averaged signed difference is $`\Omega(p/2^q)`$.

Decline to a fair mask whenever a table, rank, size or other required check fails. The sign calculation only needs that the displacement table is correct, that the distinct target changes are the only entries in their span, and that the question is constant on the target cosets. These are ensured by the [erased grammar and direct checks](reading-the-old-store-separately-at-each-changed-position.md#making-one-measurement-at-the-indicated-positions) even if a grouping gives a different partition. There is no subtraction of an unscaled late promise error from the small success probability. The exceptional probability for identifying old names by incidence is $`2^{-\Omega(k\log k)}`$. All table, comparison, search, sampling and verification steps after preparing the old store can be capped by fixed polynomials in the arity, with the same random tape at every output. In particular sampling suffixes can use uniform keys within the specified root coset without rejection. This gives the asserted order together with (1).

## Signed control and boundary of the claim

The [separate-read test](../experiments/sharing_one_old_parity_across_the_actual_star_changes.py) and the [restriction checks](../lean/TwoLiveReadsAfterFixingAnArbitraryStore.lean) passed from `74437de15`. The control uses the same shuffled 1,236,892 names and 5,118,749 signed clauses as the preceding random-initialization check. It recovers 36 array positions, including all their endpoints by multiplicities. The old 37-bit store here uses a nonlinear permutation, toggling the third bit of each disjoint triple by the product of the first two. Reading the product can skip the second operand. The old word itself is recovered in the processor by the 222 odd equations on this source. The check covers all 32 genuine changes by altering only those clauses and rechecking their physical representatives. The original two complete words were also verified directly.

At this small size there are eight roots with four measured settings each and only one site per high group. The four diagonal singletons always give disjoint sets. For five of the eight roots four more sets come from the complementary edges. Taking all four settings of one uniformly chosen root gives true separation $`9/16`$ and substituted separation $`65/128`$ on every key, a gap of $`7/128`$. This includes a zero question with probability one eighth, unlike the nonzero question used above for the averaged lower example. The largest number of actual adaptive reads of any output was eleven.

Among 448 small restriction tests, eight had at most one sampled position on the actual query path but needed a second position on a different path. For instance at the zero store with the two product operands free, toggling both changes the decoded third bit while the two individual derivatives there vanish. For the signed reader, 448 restricted matrices had ranks zero, one, two and three with counts 240, 123, 58 and 27. All 114,688 latent evaluations agreed with (4) and its exact image multiplicities. These computations test the predicates and the algebra at small sizes. The magnitude bound and the growing construction use the estimates above. Lean 4.19 checked the query list and dependent-row lemmas at trust zero with standard axioms.

```sh
python3.13 -B experiments/sharing_one_old_parity_across_the_actual_star_changes.py --signed
D="$PWD"
(cd ../math && ~/.elan/bin/lake env lean --trust=0 -DwarningAsError=true "$D/lean/TwoLiveReadsAfterFixingAnArbitraryStore.lean")
```

A report allowed to read the complete store before computing its mask can already determine the true key in these examples. The argument leaves such readers and arbitrary efficient use of the old clauses open. There is no conclusion about the classes without a further step.
