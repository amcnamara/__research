# Buying the count signal before a public witness search

In the [verified public hash experiment](searching-a-public-bucket-without-the-witness-count-under-both-clocks.md#experiment-and-comparison), a short message about the number of solutions helps if someone already knows that number. Here the sender starts with the same membership oracle as the receiver. The price of producing the signal can greatly exceed the receiver's budget.

Let $`N=2^R`$ be the number of addresses in the supplied affine space. For $n$ source names let $`q=2^d=2^{\lceil\log_2(n+2)\rceil}\ge8`$ be the number of possible public widths, with $`R\le n`$. Take equal ordinary and forced expected receiver budgets $`T=2^\tau\ge1`$. Rounding a budget down to a power of two costs at most a constant factor. Put $`H=\max(0,R-2\tau)`$. For growing $H$ the optimal worst expected number of **sender** queries for a count-only message is

```math
 \Theta\!\left(\min\{\sqrt N,Tq^{3/2}\}
        \big(1+\max(0,H-3d)\big)\right).
 \qquad (1)
```

The lower bound is already on the sender's mean **at one mark**. It permits a quantum state of arbitrary dimension. The upper bound uses one classical letter and shared classical randomness, with the [optimal alphabet size](pricing-a-count-message-before-the-verified-public-hash.md) up to constants. For bounded $H$, no sender is needed to obtain some constant fraction depending on that bound.

## What the sender can tell the receiver

There are $M$ genuine words, with $`1\le M\le N`$. Both machines have reversible Boolean membership. The sender queries before the history exists. It sends one letter or unassisted quantum state. Shared randomness is independent of membership. Conditional on the public seed, the **entire delivered state**, including any accessible timing or stop information, has the same law at all marked sets of a fixed size. The sender may use the locations internally. It gives no address, purification, reflection oracle or second message. The upper construction discards the addresses and hides its private query record.

After transmission draw the [original independent history](one-witness-from-the-average-over-forced-histories.md#one-activated-input) including both width indices, active and unused affine rows, mask and polarity. Let $F$ say that at least one genuine word survives the active rows and all such words indicate the same bit. The receiver never sees a force flag. Credit requires a surviving word checked by membership. With a fair fallback on misses, conditional signed agreement is this verified success probability on $F$. The target at **every count** is at least a fixed positive multiple of the [count-informed optimum](reading-a-forced-mask-by-searching-the-public-hash-bucket.md#attaining-the-tradeoff)

```math
 S(M)=\min\{1,(T^2M/N)^{1/3},T\sqrt{qM/N}\}.
```

Write $P$ for the worst ordinary expected sender cost over counts. On the lower side use a uniformly hidden set of each size, averaging over that set too. The upper works for each fixed set. Charge all queries including failures, inverse calls, outside probes and the final verification. Executed controlled calls cost a full query. Measurements can stop a branch. The receiver alone must meet both expectations $T$ at each count, including advice randomness. Sender costs are additional. The oracle model does not charge classical processing as membership calls.

Grant [Brassard, Høyer, Mosca and Tapp, version one Theorem 15](https://arxiv.org/pdf/quant-ph/0005055v1#page=22). A constant-accuracy relative count with constant confidence takes expected order $`\sqrt{N/M}`$. At a singleton this can exceed (1) exponentially. Also the probability of a misleading estimate matters when a letter can initiate a very costly search. Searches covered approximate counting, uncertain search, variable stopping times, location advice and low probability detection. We use [Boyer et al., version one Lemma 2](https://arxiv.org/pdf/quant-ph/9605034v1#page=3) for the Grover average and grant the earlier [two-prior query proof](reading-a-forced-mask-by-searching-the-public-hash-bucket.md#two-priors-at-the-same-public-input) using [Belovs and Yolcu, version one Theorem 7.4](https://arxiv.org/pdf/2301.02003v1#page=25). Neither count advice nor a supplied set of feasible locations is available for free.

## A preparation using rare searches

For a power-of-two cap $b$, use the earlier equal mixture of a uniform direct test and Grover search with a uniform number of iterations from zero through $`b-1`$. Always check the word. For marked fraction $`\alpha`$, success has order $`\min(1,b^2\alpha)`$, is at most $`4b^2\alpha`$, and is at least $`1/8`$ for $`b\ge1/\sqrt\alpha`$. One sign query per iteration and one verification fit the cap.

Consider candidate levels $`0\le i\lt H`$. Let

```math
 \begin{aligned}
 G_i&=\sqrt{N/2^i}, & D_i&=2^{1+\lceil(R-i)/2\rceil},\\[0pt]
 s_i&=\min(d,\max(1,\lfloor(H-i)/3\rfloor)), & m_i&=i+s_i,\\[0pt]
 L_i&=2^{\lceil(R-m_i)/2\rceil}, &
 b_i&=\min(1,T2^{s_i}/L_i).
 \end{aligned}
```

Here $`D_i`$ is the sender cap, $`L_i`$ the receiver cap and $`b_i`$ an unscaled trigger probability. Each width is positive and at most $R$. Set $`\sigma=2^{-16}`$. Fund candidate $i$ with probability $`\sigma b_i`$.

* For $`i\le H-3d`$ make these events disjoint on the shared public tape. This is possible since $`b_i\le Tq^{3/2}/G_i`$ sums to less than four over these levels.
* Draw funding independently for the remaining levels and independently of the shared draw. There are at most $`\min(H,3d)`$ such indices.

For each funded candidate, try full-domain tests at increasing powers of two through $`D_i/32`$, with 48 independent attempts per cap. On any hit, reject this candidate. If all short tests fail, try one final test at $`D_i`$ and admit the candidate exactly on a hit. Always use fresh work. Run all funded candidates. Send a letter only for a unique admission and otherwise signal abstention. An admission from the disjoint pool needs one letter since the public draw specifies its index. The other indices have individual letters. The alphabet size is $`O(1+\min(H,d))`$. The earlier dimension lower applies since a sender with the count supplied could prepare the same delivered state, for example by simulating the sender on an arbitrary set of that size. Without shared coins one can simply transmit the index using $`H+1`$ letters including abstention.

The total cost per funded candidate is at most $`4D_i`$ because the short caps sum to at most $`D_i/16`$ before repetition. Hence sender cost is bounded by $`4\sigma\sum_i b_iD_i`$. Each term before the factor costs $`O(Tq^{3/2})`$ on the disjoint pool. After it, the caps form a geometric sum up to a constant factor, starting at order at most $`\min(\sqrt N,Tq^{3/2})`$. This proves the upper price in (1), including all rejected attempts. Funding, iteration counts and the shared draw use dyadic coins. Running work registers require only polynomial bit length in the parameters' binary descriptions and the affine data. The caps themselves may be exponential.

### Misleading admissions and receiver costs

For analysis only put $`j=\lceil\log_2 M\rceil`$. Conditional on funding, admission at $`i=j`$ has probability at least $`1/512`$. Indeed $`D_j^2 M/N\le8`$. Each short hit probability is at most $`1/32`$ and they sum to at most two, since the sum of squared shorter caps through $`D_j/32`$ is at most $`4(D_j/32)^2/3`$. Thus no hit has probability at least $`\exp(-4)\gt1/64`$ by independence and $`1-x\ge\exp(-2x)`$ for $`0\le x\le1/2`$. The final attempt has probability at least $`1/8`$.

For arbitrary $i$, the admission probability conditional on funding is at most $`v(j-i)`$, where

```math
 v(u)=
 \begin{cases}
 \min(1,32\cdot2^u)&u\le0,\\[0pt]
 2^{-4\max(0,u-9)}&u\gt0 .
 \end{cases}
```

For nonpositive $u$ use the final detection bound. For positive $u$ the number of short caps at least $`\sqrt{N/M}`$ is at least $`\max(0,(u-9)/2)`$ by the endpoints of the doubling sequence. Each such cap permits continuation with probability at most $`(7/8)^{48}\lt 2^{-8}`$. Summing the geometric tails gives

```math
 \sum_{u\in\mathbb Z}v(u)\le17,\qquad
 \sum_{u\in\mathbb Z}2^u v(u)\le1100 .
```

Conditional on a matched admission, every other disjoint-pool candidate is either impossible or unaffected, and the independent candidates are unaffected. Thus another admission has probability at most $`17\sigma\lt1/2`$. A correct letter at $`j\lt H`$ is issued with probability at least $`\sigma b_j/1024`$. Any letter for level $i$ has probability at most $`\sigma b_i v(j-i)`$.

With probability a half, ignore the letter and search the received affine bucket with cap $T$. On the other half, use the letter only at its designated width $`m_i`$, then search that bucket with cap $`L_i`$. In all cases give a fair fallback on any miss or skip. Even an empty bucket may be charged the full proposed cap. All sender laws here depend only on the count. They are independent of the history and of force given each fixed marked set.

* A designated width has probability at most $`1/q`$. Since $`b_iL_i\le T2^{s_i}\le Tq`$, the ordinary letter cost before the last half coin is at most $`17\sigma T`$.
* The joint probability of that width and force is at most $`2^{j-i-s_i}/q`$ by the mean occupancy. Divide by the [unconditional lower bound](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced) $`3/(32q)`$. The conditional letter cost before the last coin is at most $`(32/3)1100\sigma T\lt T/4`$.

Both receiver budgets hold. For $`j\ge H`$, the fixed-cap half already gives constant success. Indeed the width $`j+1`$ gives a singleton in a bucket of size at most $`6N/M`$ with probability at least $`1/16`$ conditional on that width, and $`T^2 M/N\ge1/2`$.

For $`j\lt H`$, only use the correct letter in the score lower bound. At width $`m_j`$, put $`\lambda=M2^{-m_j}`$ and $`\mu=N2^{-m_j}`$. Then $`2^{-s_j-1}\lt\lambda\le1/2`$. The [singleton and size estimate](searching-a-public-bucket-without-the-witness-count-under-both-clocks.md#a-schedule-that-needs-no-scale) gives probability at least $`\lambda/4`$ of one true survivor and bucket size at most $`4(1+\mu)`$. This event forces the answer. On it the cap $`L_j\ge\sqrt\mu`$ gives constant success. The width weight is at least $`1/(2q)`$ and force has probability at most $`18/q`$. The resulting conditional score has order at least $`b_j2^{-s_j}`$, within a constant factor of $`S(M)`$. This follows directly by substituting $`s_j=d`$ in the sparse range and $`s_j=(H-j)/3+O(1)`$ elsewhere.

## A count-only message must separate nearby levels

Suppose the score is at least $`aS(M)`$ for a fixed $`a\gt0`$ at all counts. The next estimates may depend on $a$. Take powers $`M_j=2^j`$ with $`j\lt H`$ and define real parameters

```math
 t_j=\min(d,(H-j)/3),\qquad
 S_j=S(M_j)=T2^{t_j/2}/G_j,\qquad
 \rho_j=2^{t_j}S_j\le1 .
```

Here $`\rho_j`$ is the size of the rare signal we will need to detect. For rank $i$ write $`Y_i=N2^{-i}`$ and let $`D'_i`$ denote consistency and rank $i$ of the received hash on the supplied space. There is an [empty-receiver test](sending-one-quantum-state-about-the-count-before-a-public-hash.md#the-empty-computation-gives-a-measurement) independent of the marked set. Draw a history conditional on $`D'_i`$, choose a uniform call index through $`L'_i=\lceil\sqrt{Y_i}/4\rceil`$ and run the receiver on the supplied message with empty membership. Test whether it reaches that call. Write $`e_{ij}`$ for its mean power on the message for count $`M_j`$ and put $`b_{ij}=\Pr(D'_i)L'_i e_{ij}`$. These tests can use the complete receiver including all its adaptive use of quantum advice. For the proof truncate the receiver to a common finite time retaining at least half its required success at all selected counts. No termination on the empty oracle is assumed.

Write $`s_{ij}`$ for the rank contribution to conditional success, distinct from the integer offsets $`s_i`$ in the construction. Grant [the earlier empty and posterior inequalities](pricing-a-count-message-before-the-verified-public-hash.md#what-one-letter-must-pay) and their [quantum measurement version](sending-one-quantum-state-about-the-count-before-a-public-hash.md#correct-level-and-false-alarms). They apply because the delivered state conditional on the shared seed is independent of the actual set at a fixed count. In particular

```math
 \begin{aligned}
 1/(8q)&\le\Pr(D'_i)\le10/q,\\[0pt]
 \sum_{i\lt l}s_{ij}&\le O(T2^{(l-j)/2}/G_j)\quad(l\ge j),\\[0pt]
 s_{ij}&\le O(qG_j^{-2}\sqrt{Y_i}\, b_{ij})
       \le O(2^{j-i}e_{ij}),\\[0pt]
 \sum_{i\ge j} b_{ij}&\le4T,\qquad
 b_{il}\le O(T2^{i-l}/q)\quad(i\ge l).
 \end{aligned}
```

The sum on $b$ uses the ordinary budget. The comparison at $l$ uses the forced budget there.

Use the window $`|i-j-t_j|\le b`$ for a sufficiently large fixed integer $b$, when $`t_j`$ is sufficiently large. Below the window the score is at most $`O(2^{-b/2}S_j)`$ by the first score estimate. Above it, when $`t_j=d`$, sum the ordinary expenses to get

```math
 O(q T G_j^{-1} 2^{-(t_j+b)/2})=O(2^{-b/2}S_j).
```

Otherwise $`S_j=2^{-t_j}`$, and the bound from $`e_{ij}\le1`$ gives $`O(2^{-b}S_j)`$. Thus a uniform choice of test rank in the window has mean power at least $`\kappa\rho_j`$ on the $j$ message, for some fixed $`\kappa\gt0`$.

Take the later level $`l=j+\Delta`$ for a large **constant** integer $`\Delta`$, requiring $`t_j\ge b+\Delta`$. Every window rank satisfies $`i\ge l`$. Its power there is at most

```math
 O(T2^{i-l}/\sqrt{Y_i})\le O(2^{3b/2-\Delta}\rho_j).
```

Choose $`\Delta`$ making this at most $`\kappa\rho_j/8`$. This single test distinguishes two deliveries at the probability scale $`\rho_j`$. No measurement that simultaneously extracts every count is needed.

## One stopped sender pays across the scales

Run the sender on the empty oracle and write $`c_t`$ for the probability of reaching its $t$-th call. This is a common nonincreasing sequence for every comparison count. Use $`B_j=\lceil G_j/4\rceil`$. By [the initial empty expense comparison](searching-a-public-bucket-without-the-witness-count-under-both-clocks.md#the-empty-run-through-the-first-expensive-step) with the uniform singleton as reference,

```math
 \sum_{t\le B_0}c_t\le4P_1 ,
```

where $`P_1`$ is the sender's mean at one mark. This applies to the sender's full work before the history, even if it never delivers a message on the empty input.

Use the same test of the delivered state from the previous section. Let $x$ and $y$ be the square roots of its powers at counts $`M_j,M_l`$. Thus $`x^2\ge\kappa\rho_j`$ and $`8y^2\le x^2`$. Compare both senders to their common empty computation up to just before call $`B_j`$.

At count $`M_k`$ the change of the square root of any event probability on this truncated computation is at most

```math
 U_k=\frac2{G_k}\sum_{t\le B_j}\sqrt{c_t},
 \qquad k\in\{j,l\}.
```

Indeed in purifications retain the hidden-set draw, shared seed and all measurement records. In the empty path at call $t$, the mean squared mass querying a marked position is $`c_t M_k/N`$ at most. Replacing that query costs at most twice its square root in norm. Telescope using empty prefixes and then contract by the event measurement. The simulated empty-receiver test uses no real membership, even after an early delivery. One may first give all branches a finite time horizon and take limits on the events of early delivery and reaching the cap. Delivery on promised inputs is assumed almost sure.

At $j$ cover a yes by either an early yes or reaching the cap. Compare this union to the empty computation. There the square root of the union probability is at most the square root of early yes probability plus $`\sqrt{c_{B_j}}`$. Compare just early yes to count $l$. This gives

```math
 x\le y+\sqrt{c_{B_j}}+U_j+U_l.
```

Squaring and absorbing $`4y^2`$, then using $`G_l=2^{-\Delta/2}G_j`$, proves

```math
 \rho_j G_j\le O_a\left(
    G_j c_{B_j}+\frac1{G_j}
        \left(\sum_{t\le B_j}\sqrt{c_t}\right)^2
 \right).
 \qquad (2)
```

Keeping the square roots inside this sum matters. A single bound by the entire expected clock at every scale would lose the desired multiplicity.

Sum (2) over the tested $j$. The first terms total at most a constant times $`\sum_{t\le B_0}c_t`$. Charge the last half of each prefix using monotonicity and $`G_j\le4B_j`$. Within one residue class modulo four these half intervals are disjoint since $`B_{j+4}=\lceil B_j/4\rceil`$ and the tested caps are large. For the second terms use the weighted square-sum estimate

```math
 \frac1{G_j}\left(\sum_{t\le B_j}\sqrt{c_t}\right)^2
 \le \frac{2}{\sqrt{G_j}}\sum_{t\le B_j}\sqrt t\,c_t .
```

This is Cauchy–Schwarz with factors $`t^{-1/4}`$ and $`t^{1/4}\sqrt{c_t}`$, using $`\sum_{t\le B_j}t^{-1/2}\le2\sqrt{B_j}`$. For each column $t$ the sum of $`\sqrt{t/G_j}`$ over the relevant levels is bounded by $`1/(1-2^{-1/4})`$ since $`G_j\ge B_j\ge t`$ and the levels are geometric. Hence

```math
 P_1\ge\Omega_a\left(\sum_{j:\ t_j\ge b+\Delta}\rho_j G_j\right).
```

For growing $H$ also $d$ grows, since $`R\le n\le q-2`$. If $`H\ge3d`$, each of the $`1+H-3d`$ sparse levels pays $`Tq^{3/2}`$. Otherwise level zero alone pays $`\sqrt N`$. This proves (1). The pair test at $`j=0`$ alone already costs order $`Tq^{3/2}`$ in the sparse regime. For a prescribed performance constant $a$, the needed separation $`\Delta`$ can depend on $a$.

## What changes when locations can be sent

For arbitrary precomputation and a message that can depend on the actual set, absorb all preparation into the receiver as a first operation ignoring the history. The ordinary mean is at most $`T+P`$. Even if sender runtime depends on the actual set, the force bounds on each fixed set put the forced mean at most $`T+192P`$. Apply the [all-count inequality](searching-a-public-bucket-without-the-witness-count-under-both-clocks.md#experiment-and-comparison) at a singleton. Necessarily

```math
 T+P\ge\Omega_a\big(T\min(\sqrt q,2^{H/6})\big)
```

when $`H\gt0`$. This is a weaker bound even if the receiver later erases all the sender's work.

There is a concrete difference on the two-count comparison. Fix an arbitrary constant $C$ and promise $`1\le M\le C`$ in the sparse regime. With probability of order $`\min(1,T\sqrt{qC/N})`$ run $`O(C\log(2C))`$ independent full-domain attempts of cap $`2^{\lceil R/2\rceil}`$. Each finds a uniform true word with probability at least $`1/8`$. A union bound gives every marked address with probability at least a half by taking a large enough absolute constant. Send the list of found addresses. After the history, filter it and verify one survivor if present. The receiver pays at most one call. For each fixed set the probability of gathering all its words is independent of force. Thus a common absolute fraction of the informed score is possible on all these counts with only $`O_C(T\sqrt q)`$ expected sender calls. This includes $`C=2^\Delta`$ for the fixed separation used above. Fix the required performance fraction small enough for the list construction first and then choose the separation. The count-only pair proof would fail because its receiver test presumes no location information. The optimal unrestricted **all-count** price remains open.

## Checked prices

[The checker](../experiments/acquiring_count_advice_before_the_public_history.py) at `c95955116` uses $`R=72`$, $`q=4096`$, $`T=1`$ for the initial comparison. Before the common factor $`\sigma`$, the level-zero and level-six triggers are $`1/262144`$ and $`1/32768`$. Each trigger times its own $`G_i`$ is $262144$. By the Grover sine average the matched admission probability given funding is about $0.18549449$. At level six, candidate zero admits with probability about $`1.60445\cdot10^{-5}`$. Multiplying by the forced-price factor $64$ gives about $0.001027$. Ending the short checks at $`D_i/128`$ instead gives about $8.128$ after this factor. These numerical values concern one gate before the final thinning.

The small checks use exact rational amplitudes, occupancy probabilities, rank failures and admission laws at nine counts and sizes with $`R=8,14`$. They charge the full caps for every attempt reached, even on empty buckets. All have positive misleading and dead costs and both expected receiver prices are below $0.501$ with unit budget. As an example $`R=14,M=2`$ gives sender mean cap charge about $0.0291733$, receiver ordinary and forced means about $0.50000589$ and $0.50000129$. The conservative thinning makes the matched contribution tiny on these small sizes. These calculations establish costs only. Four stopping profiles check the geometric sum. The separate address-list comparison checks all eight counts through eight marks on 256 addresses.

The [visible signed shortcut](sending-one-quantum-state-about-the-count-before-a-public-hash.md#the-visible-signed-shortcut) still wins on the public controls. Here twelve old names give 17,937 body names. Signed positions specify one, two or three solutions on the first triple and force all later names to zero. Reading the slots recovers the list directly without count advice. The checker uses the active offsets, includes both polarities and verifies the completion on the correct arm and rejection on the other, with six further dead cases. Charge both printed layouts of $`8\binom J3`$ slots on $J$ names, the signed prefixes and active checks if materialized. No membership lower bound is asserted for unrestricted formula inspection.

[Lean 4.19](../lean/CountSignalScales.lean) checks `CountSignalScales.separate` and `combine`, the square-root separation inequality and the weighted row and column estimate. Run `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/CountSignalScales.lean` from the adjacent Mathlib checkout. Both use `propext`, `Classical.choice` and `Quot.sound`. The oracle comparison, schedule and asymptotic bounds are mathematical arguments. This is a cost of acquiring advice in the specified hidden experiment. It supplies no general public witness algorithm.
