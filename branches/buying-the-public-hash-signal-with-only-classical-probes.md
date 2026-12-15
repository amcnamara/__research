# One found address can reduce the cost of a classical sender

A sender probes hidden witnesses **classically** before the public hash exists. A receiver then uses reversible membership on one fresh history. What does the sender need to pay for the performance of a reader who already knows how many witnesses there are?

Use the [same public experiment and cost conventions](acquiring-count-advice-before-the-public-history.md#what-the-sender-can-tell-the-receiver). The supplied affine space has size $`N=2^R`$ on $n$ names. There are $`q=2^d=2^{\lceil\log_2(n+2)\rceil}`$ possible widths. Leave the inactive rows, original tag $`E(x)`$, mask and polarity in the input. At width $m$ a word survives if all $m$ active independent random affine rows vanish. Event $F$ requires a nonempty true bucket in which all words indicate the same answer. Each width has probability between $`1/(2q)`$ and $`5/q`$. For every fixed nonempty marked set, $`3/(32q)\le\Pr(F)\le18/q`$.

There are $M$ marked addresses. At every $`1\le M\le N`$ the receiver's ordinary and forced expected query budgets are both $`T=2^\tau\ge1`$. Ask for a constant fraction of the [informed score](reading-a-forced-mask-by-searching-the-public-hash-bucket.md#attaining-the-tradeoff)

```math
 S(M)=\min\{1,(T^2 M/N)^{1/3},T\sqrt{q M/N}\}.
```

The score is the probability of returning a **verified surviving word** conditional on $F$. A miss gives a fair answer. Charge both directions of every executed query, all failures and the receiver's final verification, including when the sender already found the word. The separate sender price $P$ is the worst expected number of classical membership queries over counts before the history. It may use randomness and adaptively chosen individual locations. Classical probing means each address and its answer can be recorded without disturbance. The lower bounds even grant arbitrary processing of this classical transcript. Use a uniform hidden set at each count for lower bounds. The upper bounds work for every fixed set.

Put $`H=\max(0,R-2\tau)`$. For growing $H$, the optimal prices are

```math
 \begin{aligned}
 P_{\rm count} &= \Theta\!\left(N \min\{1,2^{(3d-H)/2}\}\right),\\[0pt]
 P_{\rm full} &= \Theta\!\left(N \min\{2^{d-H/2},2^{-H/4}\}\right).
 \end{aligned}
 \qquad (1)
```

In the first line the delivered state including any side information, conditional on shared coins, can depend on the marked set only through $M$. In the second the entire transcript may be exposed. A single marked address on one arm in addition to a count message on another arm suffices. For example when $`H\ge4d`$, this permission saves a factor of order $`\sqrt q`$. For bounded $H$ the [fixed-cap search](acquiring-count-advice-before-the-public-history.md#misleading-admissions-and-receiver-costs) alone gives a constant fraction depending on that bound.

The comparison searched was hybrid quantum-classical search, multi-uniform search and classical preprocessing for quantum queries. Grant [Cojocaru, Garay and Song, ASIACRYPT 2024, Theorems 1 and 2](https://www.pure.ed.ac.uk/ws/portalfiles/portal/494401716/Hybrid_Search_Asiacrypt_Camera_Ready.pdf#page=9) for distributional search under hard caps. Their general search problem permits a mark anywhere. Here a new hash intervenes between the two machines, only an eligible mark earns credit, and the receiver has two mean clocks. We reuse the earlier receiver estimates under the exact posterior left by the sender. The [quantum sender price](acquiring-count-advice-before-the-public-history.md) covers only count messages and allows coherent probes.

## Construction and count-only converse

Start with the [funding and letter schedule](acquiring-count-advice-before-the-public-history.md#a-preparation-using-rare-searches) at levels $`0\le i\lt H`$. Keep its receiver, thinning $`\sigma=2^{-16}`$, disjoint sparse events and independent later events. Before thinning the probability of funding $i$ obeys

```math
 b_i\asymp \min\{1,2^{(3d-H+i)/2}\}.
```

For each funded level take $`D_i=N/2^i\ge2`$ independent uniform classical probes with replacement. Admit this level exactly when there is **one** hit. Send the unique admitted index or abstain as before. With $`\alpha=M/N`$ and $`j=\lceil\log_2 M\rceil`$, the admission probability given funding is

```math
 D_i\alpha(1-\alpha)^{D_i-1}.
```

At $`i=j`$ the first factor lies in $`(1/2,1]`$ and the second is at least $`(1-1/D_i)^{D_i-1}\ge1/e`$. For $`u=j-i\le0`$ the product is at most $`2^u`$. For $`u\gt0`$ it is at most $`2^u\exp(-2^{u-2})`$. This obeys the [old envelope](acquiring-count-advice-before-the-public-history.md#misleading-admissions-and-receiver-costs), using probability at most one through $`u=9`$ and $`2^{u-2}\ge 5u`$ thereafter. Thus both receiver budgets and the guaranteed score hold, including all wrong indices and collisions. The count-only sender spends $`\sigma\sum_i b_iD_i`$. This is within a constant factor of its first term by geometric decay.

For the converse take counts one and $`2^\Delta`$ for a sufficiently large fixed integer $`\Delta`$. The [empty-receiver test](acquiring-count-advice-before-the-public-history.md#a-count-only-message-must-separate-nearby-levels) distinguishes their messages with a difference in event probabilities at least a constant times $`b_0`$. Run the sender on empty membership through its first $`N/2`$ calls. Its truncated mean is at most twice the singleton mean, since through each such call a uniform singleton avoids all earlier probes with probability at least a half. On the same coins a count $K$ can change the outcome only if the empty list meets a mark or the cap is reached. The first probability is at most $`2KP/N`$ by the union bound and the second at most $`4P/N`$. This coupling works also for a state prepared from the transcript by using the same test on identical transcripts. One may truncate time first and take limits. Summing for the two fixed counts gives the first lower bound in (1).

## The address arm

Set

```math
 j_*=\min\{d,\lfloor H/4\rfloor\},\qquad
 r=\min\{2^{d-\lceil H/2\rceil},2^{-\lceil H/4\rceil}\}.
```

Toss a fair coin before preparing anything. On one arm use the count schedule only for $`i\gt j_*`$, retaining the old fixed-cap fallback. Its expense is $`O(Nr)`$ from the first remaining term. It still handles all $`j\gt j_*`$. On the other arm make $`Nr`$ independent probes with replacement, sending the first mark found or abstaining. The receiver tests the hash, verifies by membership and uses the actual mask on a surviving mark. It may spend one call even on a hash miss. This arm respects both budgets by itself.

If $`M\le2^{j_*}`$ then $`Mr\le1`$ and a location is sent with probability at least $`Mr/2`$. Conditional on sending, it is uniform on the true set independently of the history. Every forced history retains at least one true word. Thus this arm scores at least $`r/2`$, and $`S(M)\le S(2^{j_*})=O(r)`$. Checking these inequalities uses $`H\ge4d`$ and $`H\lt4d`$ separately. We only require one index in the supplied affine basis in addition to the count alphabet and a choice of arm. The number of trials can be exponential. Address generation, each trial and hash testing have polynomial arithmetic cost in the public representation.

## Lower bound with arbitrary classical transcripts

Suppose along a sequence with growing $H$ one achieves at least $`aS(M)`$ for all counts for a fixed $`a\gt0`$, but $`P/N=o(r)`$. Give the receiver the complete classical transcript, including any private random choices. This analysis permits any additional initial state determined by those data. Given that transcript, the remaining marks are uniform among the unqueried addresses because the prior is uniform and every next probe depended only on the previous answers. Distinct positions can be remembered at no query cost. It suffices to count distinct probes in lower estimates.

Fix a target count and rank offset

```math
 \begin{aligned}
 k&=j_*, & M&=2^k, & t&=\min(d,(H-k)/3),\\[0pt]
 k&\le t\lt k+1, & \alpha&=M/N, & S&=S(M)=T\sqrt{\alpha}\,2^{t/2}\asymp r .
 \end{aligned}
```

Here $k$ grows since $`H\le n\le q-2`$. We have $`M^4\le N`$, $`S\ge M/\sqrt N`$ and $`P/N=o(S)`$. We may always discard a prehistory event of probability $`o(S)`$, since conditioning on $F$ inflates its probability by at most 192. In particular discard transcripts longer than $`N/4`$.

### A discovered mark must still survive

The probability that a specified true word survives and forces agreement can depend on which word is specified. We need a bound uniform over adaptively discovered positions. Let $D$ count the four-element subsets of the true set with zero binary sum. Index a random ordered sample without replacement by $M$ distinct positions. Each four-position event has probability at most $`2/N`$ for sufficiently large $N$. Two different four-position events together have probability at most $`4/N^2`$. Leave one position exclusive to each event unexposed, reveal the other at most six and note that both missing values are determined. Thus

```math
 \mathbb E D^2\le 2M^4/N+4M^8/N^2\le 6M^4/N,
 \qquad
 \Pr(2D\ge M)\le 24M^2/N=o(S).
```

The [finite second moment and tail steps](../lean/ClassicalHashTranscripts.lean) use the individual and pair bounds as hypotheses.

On the remaining sets fix **any** true word $x$. Delete a word other than $x$ from each still-present zero quadruple. This leaves more than $`M/2`$ true words, including $x$. Condition on $x$ surviving at width $m$. Survival of the other retained words is four-wise independent with mean $`2^{-m}`$ per word. Indeed subtracting $x$ leaves nonzero distinct differences. A dependence of three would give a quadruple involving $x$ and a dependence of four would give one among those four. Conditioning on survival only fixes the constant in each row.

Write $`\lambda=M2^{-m}`$. For $`\lambda\ge1`$ the probability of fewer than $`\lambda/8`$ retained survivors is $`O(1/\lambda^2)`$. To see this, the count apart from $x$ has mean $`\nu\ge\lambda/4`$ and fourth centered moment at most $`\nu+3\nu^2`$ by expanding the four-wise independent sum. On any $h$ distinct survivors the independent public mask gives four-wise independent fair answers. The leading one and the linear and cubic coordinates of the [original tag](one-witness-from-the-average-over-forced-histories.md#one-activated-input) suffice. Odd sums cannot vanish, a pair has distinct linear coordinates and four distinct field inputs with sum zero have nonzero cubic sum $`(u+v)(u+w)(v+w)`$ using the first three $`u,v,w`$. Therefore the fourth moment of the sum of the $h$ signs is at most $`3h^2`$, so all signs agree with probability at most $`3/h^2`$.

Agreement of all true survivors implies agreement of the retained ones. Including survival of $x$, summation over the two geometric tails gives

```math
 \Pr(x\text{ survives}, F\mid\text{true set})
 \le O\left(\frac1{qM}\sum_{m=0}^{q-1}
                 \min(\lambda,1/\lambda)\right)=O(1/(qM)).
 \qquad (2)
```

Before the first $`N/4`$ probes are spent, each new location is marked with probability at most $`2M/N`$ conditional on the past. Thus the mean number discovered by then is at most $`2MP/N`$. By (2) and the force lower bound, the entire contribution with any known mark surviving is $`O(P/N)+o(S)=o(S)`$. From here use the original prior on sets again. We have discarded an event by bounding its contribution, without conditioning the remaining posterior on small $D$.

### Large buckets on the unseen domain

Write $U$ for the set of unqueried addresses. For a consistent hash of actual rank $i$, write $B$ for its bucket in the whole supplied space, $`Y_i=|B|=N2^{-i}`$ and $`Y'=|U\cap B|`$. Use the [rank estimate](sending-one-quantum-state-about-the-count-before-a-public-hash.md) that rank $i$ and consistency together have probability at most $`10/q`$. Given that event, $B$ is a uniform affine coset of its dimension by affine invariance. Each pair of distinct addresses has inclusion probability $`Y_i(Y_i-1)/(N(N-1))`$. Since $`|U|\ge3N/4`$, Chebyshev gives probability $`O(1/Y_i)`$ for $`Y'\lt Y_i/4`$ at fixed transcript. The probability of a fresh mark anywhere in $B$ is at most $`2\alpha Y_i`$. Hence the omitted small intersections contribute to forced success at most

```math
 O\left(\sum_i\min\{1/Y_i,\alpha Y_i\}\right)
   =O(\sqrt{\alpha})=o(S).
```

Now fix a transcript and full public history, with no known mark surviving and $`Y'\ge Y_i/4`$. Conditional on $F$ every unknown location has posterior marking probability $`O(\alpha+1/Y_i)`$. Indeed outside the bucket there are at least $`N/4`$ unseen sites when $`i\ge1`$, and no outside sites at rank zero. Inside, apply the [two mask classes calculation](searching-a-public-bucket-without-the-witness-count-under-both-clocks.md#large-buckets-under-the-target-count) to the uniform remaining set on $U$. Mean count given force is at most one plus the original mean, and given count $h$ each site has probability at most $`2h/Y'`$. Histories where force is impossible contribute zero.

The same comparison of two independent draws from that posterior bounds success by $`O(\sqrt{\alpha+1/Y_i})`$ times the expected calls. Known oracle responses are identical for the two draws and can never be credited here. For a large fixed integer $b$, the contribution from all ranks $`i\lt k+t-b`$ is therefore at most

```math
 O(T\sqrt{\alpha}\,2^{(t-b)/2})=O(2^{-b/2} S).
```

We have used the original forced receiver budget at $M$, averaged over transcripts. No individual transcript has to satisfy the budget separately.

### Short transcripts that found nothing

Take a second count $`K=2^\Delta M`$, with $`\Delta`$ a fixed large integer to be chosen after $b$. For the ranks $`i\ge k+t-b`$ we can discard transcripts with any discovery or more than $`N/(4K)`$ probes. Their ordinary probability is $`O(KP/N)`$ by the discovery bound and Markov. For any fixed transcript and true set, the probability of a surviving mark on those ranks is at most

```math
 \sum_{i\ge k+t-b}\frac{10}{q}M2^{-i}=O_b(2^{-t}/q).
```

After dividing by the original force probability their contribution is at most $`O_{b,\Delta}(P/N)=o(S)`$, since $`M\le2^t`$. This is the step that matches the cost of a location to the probability of seeing a useful narrow bucket.

For the remaining short all-zero transcripts, each prefix of proposed classical queries is determined by the sender coins and zero answers. Randomized classical outcomes can be generated from a tape independent of the true set. The chance at count $K$ that this whole list avoids every mark is at least $`3/4`$. Thus the measure on these transcripts at count $M$ is bounded above by $`4/3`$ times its counterpart at $K$, jointly with every independent history. Use this domination only for these transcripts, without renormalizing the retained mass.

At each retained rank and transcript, $`KY'/|U|=o(1)`$ uniformly for fixed $b$ and $`\Delta`$. Under count $K$ the probability of exactly one survivor is at least a constant times $`K2^{-i}`$, by the first two factorial moments of the hypergeometric law, using $`Y'\ge Y_i/4`$. This event always forces. Given it, each inside site has marking probability at most $`4/Y_i`$, while each outside site has probability at most $`4K/N\le4/Y_i`$. The ordinary target prior on $U$ at count $M$ also has maximum probability at most $`4/Y_i`$.

Let $C$ be expected receiver queries through its first $`L=\lceil\sqrt{Y_i}/16\rceil`$ calls on empty membership, fixed transcript and history. The [short-run comparison](searching-a-public-bucket-without-the-witness-count-under-both-clocks.md#the-empty-run-through-the-first-expensive-step) gives $C$ at most four times the corresponding actual expected calls under either of the preceding priors. The smaller cap handles $`4/Y_i`$ since $`8L(L-1)/Y_i\le1/4`$. At the target the probability of a verified hit jointly with force is at most $`O(\alpha\sqrt{Y_i}\,C)`$. Indeed the empty continuation term costs at most $`2\Pr(F\mid w,\text{transcript})C/L`$ with the force factor at most $`2\alpha Y_i`$ at history $w$. The squared query disturbance costs at most $`16L\alpha C`$. These comparisons apply after any finite truncation, so empty termination is unnecessary.

Write $`B_i`$ for the integral of $C$ over the retained rank $i$ and transcript events at count $M$, and $`s_i'`$ for their contribution to the conditional score. We have

```math
 \sum B_i\le4T,\qquad
 B_i\le O(T2^i/(qK)),\qquad
 s_i'\le O(q\alpha\sqrt{Y_i}\,B_i).
```

The second estimate uses transcript domination, the singleton probability at $K$ and the forced receiver mean at $K$. The third divides by the force probability at $M$.

Above $`k+t+b`$, if $`t=d`$, the first and third estimates sum to $`O(2^{-b/2}S)`$. If $`t\lt d`$, we have $`S=2^{-t}`$ and the probability of any survivor there after division is at most $`O(2^{-b}S)`$. On the window $`|i-k-t|\le b`$, sum the second and third estimates as a geometric progression to obtain

```math
 O\left(\frac{\alpha T\sqrt N}{K}\,2^{(k+t+b)/2}\right)
     =O(2^{b/2-\Delta}S).
```

The constants in these last window and tail estimates are absolute. Taking $b$ large, then $`\Delta`$ large, then the sequence far enough contradicts score $`aS`$. This proves the second lower bound in (1). The argument uses classical observation before the history, where revealing queried addresses leaves a uniform posterior. With a coherent sender that posterior step remains open.

## Checks on the original signs

[The exact checker](../experiments/buying_the_public_hash_signal_with_only_classical_probes.py) compares 43 cases on each of the two policies. Ordinary and forced expenses including errors and empty buckets were both below $`0.685T`$. At $`R=72,d=12,T=1`$, the unthinned count funding cost per address is $`2^{-18}`$ at a singleton and $`2^{-24}`$ at the crossover $`M=4096`$. The address arm uses fraction $`2^{-24}`$. These are asymptotic cost comparisons. The shared constant thinning of the count schedule is very conservative and can make it cheaper on small inputs.

* The 4,368 five-subsets of sixteen addresses give eleven transcripts under an adaptive probe schedule. The residual uniform-set counts match every transcript. In all 1,680 sets with a zero quadruple, at least two of the five individual weights in (2) differ. Summing over all 308 distinct buckets gives fractions approximately 0.291500, 0.250166 and 0.458333 of the forced mass for a known survivor, a positive transcript with no known survivor and an all-zero transcript. This census concerns the posterior, with no asymptotic promise on this tiny size.
* With seven known negatives among 32 addresses, a consistent rank-two bucket of eight can leave a single unseen position. Under a singleton prior conditioned on a surviving mark it has posterior probability one. Six of 23,250 rank-two singleton pairs in that check require the small-intersection exception. Replacing the unseen size by the original bucket size would miss this possibility.
* The two original four-name sources accept $`\{0,1,2,3\}`$ and $`\{0,1,2,4\}`$. On each 635-name body with 2,239 clauses, the same probe sequence sends the first found word, respectively three or four. A fresh hash isolates it, isolates zero instead, or kills all witnesses. On both polarities a reader of the actual numbered clauses retrieves the set from the eight possible triples and the fixed fourth bit. It passes verification on both live choices, including the case the sent location misses. Reversing each answer fails. The membership lower bound supplies no lower bound against this inspection or for general SAT.

The [Lean arithmetic](../lean/ClassicalHashTranscripts.lean) checks `pairMoment` and `many` at Lean 4.19 with `--trust=0`. Both report only `propext`, `Classical.choice` and `Quot.sound`. Run `python3 -B experiments/buying_the_public_hash_signal_with_only_classical_probes.py` from the repository and `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/ClassicalHashTranscripts.lean` from the sibling math project. The sampling, posterior and search arguments are mathematical proofs above.
