# The traffic between halves of a planted address

December 17, 2026. BIAS, family 947, r1879.

The [full scan bound](how-much-to-keep-on-a-full-scan-of-the-signed-measurements.md) can be made independent of the number of rounds. The distinction matters if the reader chooses when to go back to an earlier clause. On the same family with sufficiently many blocks, a single read head starting at the first signed clause needs
```math
                        T(S+1)=\Omega_h(L^2)                       \qquad (1)
```
for the [sufficient constant on the genuine pair](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair). Here $L$ counts all clauses, $S$ counts state bits, and $T$ caps the total number of adjacent moves. The head can stay, reverse and compute locally. In the lower bound it may see the exterior and slot map for free. A table slot is identified by its block, entry and side. Its signed third literal requires reading the clause. The bound holds also when success at each promised input is averaged over one uniform shuffle. A jump charged its full length can be expanded into moves with $`O(\log L)`$ extra state.

The underlying bound is linear in $L$ on **total communication** between the two sides of a split. It allows adaptive interaction with unlimited local work. Its proof below uses marginal information directly on the planted distribution. At the end I give a matching pass tradeoff over a range of state sizes. Random access at unit cost and polynomial space remain available on the original problem.

## A one-block comparison that survives many rounds

Recall the [old table](how-much-to-keep-on-a-full-scan-of-the-signed-measurements.md#two-clauses-at-each-address-of-an-old-table). The signed generator has $`m=2^k`$, old length $`n=\lfloor m/k^3\rfloor`$, $`B=\lceil C_h k\rceil`$ blocks, $`q=\lfloor n/(12B)\rfloor`$, $`N=q^3`$ pairs of slots per block and $`L=2BN+o(BN)`$. A unique plant determines each block word $`w(i)`$. Use the following single-block law $`\mu`$.

* A public layout specifies a set of $`J\ge J_0`$ eligible entries and their orientations. It can have the conditional, size-biased law after a random split. Independently draw a common uniform binary row $P$ on the old block names. Include the layout and $P$, together called $U$, in both inputs $`X,Y`$.
* Choose the plant $i$ uniformly in the eligible set. At $i$ both sides have a one. At every other eligible entry an independent fair direction selects which side gets a fair bit. The other side gets a zero. These are the disjoint or null settings $`00,10,01`$. Neither party is given the directions.
* The target bit $f$ is $`P\cdot w(i)`$. The signs $`s_i=(-1)^{f}`$ at different possible plants are orthogonal over $P$ by distinctness of the words. The positions outside the eligible set can have their independent public null inputs supplied through shared randomness. Extend the function arbitrarily outside the promise.

For any fixed $`b\gt0`$, for large $`J_0`$, a protocol on $a$ independent blocks of this law with XOR sign correlation at least $`2^{-ba}`$ in absolute value needs
```math
                         \Omega_b(aJ_0)                            \qquad (2)
```
bits in total, with no bound on the number of rounds. All messages and any choices about who speaks next are counted in the ordinary binary protocol model. A single final answer can be appended at cost one. It suffices to consider deterministic protocols since coins can be fixed to attain the signed mean. For a fixed finite cap one can send dummy bits after stopping and insert dummy turns to alternate speakers, at a constant factor cost.

## What to extract from marginal information

Use [Iyer and Rao, XOR Lemmas for Communication via Marginal Information, Definitions 2 and 3](https://arxiv.org/pdf/2312.03076#page=5) and [Theorems 5 and 6](https://arxiv.org/pdf/2312.03076#page=7). Their general distributional communication conclusion in Theorem 11 gives a smaller budget here. The two parties' inputs are correlated even after fixing the public layout and row. The product-input bound does not apply. Likewise [Yu's bounded-round conclusion](https://arxiv.org/pdf/2208.11152#page=4) in the full scan proof depends on the number of messages.

Write $`\lambda\ge1`$ for the parameter called $I$ by Iyer and Rao. If the total communication including the answer is at most $`a\lambda`$, up to an absolute constant factor, and the correlation meets the premise of (2), Theorem 5 bounds the marginal information by $`O_b(a\lambda)`$. Indeed the transcript's average absolute conditional bias is at least that correlation. Theorem 6 gives a **protocol distribution** $p$ on one block, with input marginal $`\mu`$ and marginal information $`O_b(\lambda)`$. For one block use Theorem 5 directly. We use no compression of the resulting protocol.

Logs and relative entropies below are in bits. By the definition, taking an approximation to the infimum, there is a distribution
```math
               Q(x,y,t)=\mu(x,y)A_t(x)B_t(y)
```
on the two inputs and transcript $t$. The factors may be taken nonnegative by absolute values. Put $`\theta_t=|\mathbb E_Q[(-1)^f\mid t]|`$. Taking the expectation of the log in Definition 3 gives for some $`C=C_b\ge1`$
```math
 \begin{aligned}
 I_Q(X;t\mid Y)+I_Q(Y;t\mid X)&\le C\lambda,\\[0pt]
 D(Q\Vert p)&\le C,\\[0pt]
 \mathbb E_Q\log(1/\theta_t)&\le C/180.                            \qquad (3)
 \end{aligned}
```
In fact the first two log likelihoods average to the displayed internal informations plus two nonnegative conditional divergences of the input law from $`\mu`$. The remaining terms have coefficients $`\lambda`$ and $`180\lambda`$. Thus some sign of the transcript has correlation at least $`\beta=2^{-C/180}`$ under $Q$, by Jensen. The law $Q$ can change the input marginal.

### Control outside the promise

By [Definition 19](https://arxiv.org/pdf/2312.03076#page=11) the transcript kernel of $p$ has a factorization $`u_t(x)v_t(y)`$ with
```math
                  \sum_t u_t(x)v_t(y)=1
```
on **all** inputs. Multiply the local message probabilities, putting the public coin factor on one side, and complete conditional distributions on unreachable prefixes arbitrarily. Summing the leaves gives the identity even where $`\mu`$ vanishes.

There is no such guarantee for the raw factors of $Q$. Refine the transcript by **both** local integers
```math
 r=\left\lfloor\log\frac{A_t(x)}{u_t(x)}\right\rfloor,\qquad
 s=\left\lfloor\log\frac{B_t(y)}{v_t(y)}\right\rfloor .
```
Keep the point only if all four factors are positive and $`|r+s|\le K`$. This loses at most $`\beta/2`$ of the $Q$-mass for a constant $K$ depending on $C$. Indeed for $`Z=\log(Q/p)`$, the negative tail $`Q(Z\lt-j)`$ is at most $`2^{-j}`$ and $`\mathbb E_Q Z_+\le C+2`$ by (3). On the support, $`r+s\le Z\lt r+s+2`$. Use Markov on $`Z_+`$ and the negative tail.

Let $d$ be the retained probability. After normalization the resulting law is
```math
 \nu(x,y,t')=\mu(x,y)K_{t'}(x,y),\qquad
 K_{t'}(x,y)=a_{t'}(x)b_{t'}(y),\qquad t'=(t,r,s).
```
For a retained pair of bins restrict the original local factors to the bins and divide by $d$ on one side. For every $`x,y`$, including those with multiple plants,
```math
          \sum_{t'}K_{t'}(x,y)\le A,\qquad A=2^{K+2}/d.           \qquad (4)
```
For each original transcript **at most one** bin pair contributes at $`x,y`$. Its factor product is at most $`2^{K+2}u_t(x)v_t(y)/d`$. This is why domination just on the support need not be extrapolated.

Write $V$ for this refined label. Under $`\nu`$, the original transcript sign still has correlation at least $`\beta/2`$. The internal information cost of the refined transcript satisfies
```math
  F=I_\nu(X;V\mid Y)+I_\nu(Y;V\mid X)
   \le (C\lambda+2)/d+2\log(2K+1).                              \qquad (5)
```
Indeed including the acceptance bit in each internal information costs at most one. The accepted conditional term has weight $d$. Given either input and the original transcript, that party's bin is known, and the opposite bin has at most $`2K+1`$ choices. Charging the full description length of two unbounded integers would lose this estimate.

## Low cost forces insensitivity on a random set

Here is the needed estimate on any law $`\nu=\mu K_V`$ with (4), (5) and the indicated product factors. Fix an integer $`3\le H\le J_0`$. We will show that for any sign $`\sigma(V)`$
```math
 |\mathbb E_\nu\,\sigma(V)(-1)^f|
 \le A(H^{-1/2}+H^{-1})+
 8H4^{H-1}\sqrt{\frac{2(\ln 2)(H-1)(F+2\log A)}{J_0-1}} .        \qquad (6)
```
Neither the exponent of $H$ in the error nor the dependence on $A$ needs to be efficient. We choose $H$ constant after $`A,\beta`$ are fixed.

Extend $`\nu`$ by the conditional distribution from $`\mu`$ of the plant $i$ and all the other directions $D$ given $`X,Y`$. Let $`R=(U,i,D)`$. The likelihood of the extended input relative to the original extended law is still at most $A$. Given $R$, the original input is product between the parties, with $`J-1`$ independent fair bits. Given $`R,V`$, the input under $`\nu`$ is product between parties too, by rectangularity. It follows that
```math
 \mathbb E_\nu D\big(\nu_{XY\mid R,V}\Vert\mu_{XY\mid R}\big)
                      \le F+2\log A.                             \qquad (7)
```
For example the left input's contribution equals the expected divergence of $`\nu_{X\mid Y,R,V}`$ from $`\mu_{X\mid Y,R}`$ by the two product properties. Split it into $`I_\nu(X;V\mid Y,R)`$ and the divergence without $V$. The first is at most $`I_\nu(X;V\mid Y)`$ since $R$ and $V$ are conditionally independent given $`X,Y`$. The second is at most $`\log A`$ by the chain rule and the likelihood bound. Repeat for the other party.

Adjoin a uniformly random set $S$ of $H$ eligible indices containing $i$, independently given the layout and $i$. Project the fair bits in (7) onto $`S\setminus\{i\}`$. The averaged divergence from uniform drops by at least the factor $`(H-1)/(J_0-1)`$ in the sense that the new upper bound is this fraction of the old one. Indeed expand the divergence from the independent fair bits in order. On projection each retained entropy conditions on fewer earlier bits, and each position is retained with probability $`(H-1)/(J-1)`$.

For fixed $`U,S`$ and directions outside $S$, average $`K_v`$ over the remaining **original** fair bits outside $S$. Denote the resulting function of subsets $`E,G\subseteq S`$ by
```math
          M_v(E,G)=a_v^*(E)b_v^*(G).
```
The subsets indicate the left and right ones in $S$. Independence given the exterior directions gives the factorization. Retain (4) at every $`E,G`$. Put
```math
 \begin{aligned}
 w_{iv}&=M_v(\{i\},\{i\}),\\[0pt]
 \delta_v&=\max_{i\in S}\ \max_{E\cap G=\{i\}}
                         |M_v(E,G)-w_{iv}|.
 \end{aligned}
```
Under the original law, $S$ is a uniform set of size $H$ and $i$ is uniform within it. We claim
```math
 \mathbb E_{\mu}\sum_v\delta_v
 \le 2H4^{H-1}\sqrt{\frac{2(\ln 2)(H-1)(F+2\log A)}{J_0-1}}.       \qquad (8)
```

For the change of measure in this claim, fix $`R,S`$. For fair bit string $z$ on $`S\setminus\{i\}`$ let $`g_v(z)`$ be the corresponding $`M_v(E,G)`$, and $`\bar g_v`$ its uniform mean. The base mass of $`R,S`$ times $`\bar g_v`$ is exactly the $`\nu`$-mass of $`R,S,V=v`$. At positive mass the conditional density of $z$ relative to uniform is $`g_v(z)/\bar g_v`$. Hence the mean under $`\mu`$ of
```math
                    \sum_v\mathbb E_z|g_v(z)-\bar g_v|
```
is the mean conditional $`\ell_1`$ distance under $`\nu`$. Zero masses contribute zero. Apply Pinsker and Cauchy to the projected (7) to bound this by the square root in (8). Each possible disjoint pattern in the other $`H-1`$ places arises from one of $`4^{H-1}`$ equally probable direction and bit strings. Compare each to the all-zero string **with the same directions**, through $`\bar g_v`$. The all-zero value $`w_{iv}`$ is independent of those directions. Bounding the maximum by the sum over the strings costs at most $`2\cdot4^{H-1}`$ including the zero comparison. Replacing the average over $i$ by the sum costs $H$. This proves (8).

## Three sites and the exceptional transcript

Fix the exterior and drop the index $v$. Write $`M(E,G)=a(E)b(G)`$, $`w_i=M(\{i\},\{i\})`$, and $`\delta=\delta_v`$. The control on inputs with one plant implies
```math
                w_i\le M(E,E)+2\delta\quad(i\in E\subseteq S).
```
In fact $`M(E,\{i\})M(\{i\},E)=w_i M(E,E)`$, and the left side is at least $`(w_i-\delta)_+^2`$. This gives the claim even when $`w_i=0`$.

Take three distinct $`i,j,k`$ in $S$. Cross the left set $`\{i,k\}`$ with the right set $`\{j,k\}`$, then do the reverse. Both resulting inputs have plant $k$. By multiplying and factoring the two weights,
```math
 (w_k+\delta)^2\ge
 M(\{i,k\},\{i,k\}) M(\{j,k\},\{j,k\})
 \ge (w_i-2\delta)_+(w_j-2\delta)_+.
```
Thus $`\min(w_i,w_j)\le w_k+3\delta`$. Apart from a single largest weight, all weights are within $`3\delta`$ of their minimum $`w_*`$. The largest is at most $`M(S,S)+2\delta`$. For the plant signs this gives
```math
         \left|\sum_{i\in S}s_i w_i\right|
           \le w_* \left|\sum_{i\in S}s_i\right|+M(S,S)+3H\delta.
```
[ThreeSitesOfAPlantedTable](../lean/ThreeSitesOfAPlantedTable.lean) checks the three scalar and finite sum steps.

To compute the signed expectation under $`\nu`$, average $`\sum_v\sigma(v)s_i M_v(E,G)`$ over the **original** layout, row, set, plant, directions and internal fair bits. Replacing $`M_v(E,G)`$ by $`w_{iv}`$ costs at most the left side of (8). Now sum the last display over $v$, divide by $H$, and apply (4) both to the minima and to the all-ones inputs $`S,S`$. The mean of $`|\sum_i s_i|`$ is at most $`\sqrt H`$ by orthogonality, as $S$ under the original law is independent of $P$. The weights themselves need no such independence because the bound on their sum is pointwise. Together the four error units from (8) prove (6).

This use of an input with many intersections is essential to this argument. The product weights $`K_i(x,y)=x_i y_i`$ on eligible entries sum to one on the promise and name the plant with at most $`2\log J`$ internal bits at fixed $J$. Their sum on $`S,S`$ in the restricted kernel is $H$ with null exterior. All of their one-plant variations vanish. The exceptional term cannot simply be discarded.

To conclude (2), first fix $C$ by the implication to (3) under a communication cap $`a\lambda`$, allowing the constant-factor changes of coding. Fix $`\beta,K`$ and use $`A\le 2^{K+3}`$. Choose a fixed $H$ making the first term of (6) less than $`\beta/4`$. Take $`\lambda=\epsilon J_0`$ for sufficiently small fixed $`\epsilon\gt0`$. Then (5) makes the other term less than $`\beta/4`$ for large $`J_0`$, contradicting the retained correlation. This proves (2). The argument uses the actual distributional theorems of Iyer and Rao as premises. It makes no general claim about XOR on other input laws.

## Allowing the cut to depend on a run

Use a cap of $T$ moves on every call, including malformed input and all coins. The head starts at slot one and has no external clock or externally stored working data. All persistent control, including any accessible clock, is counted in $S$. The fixed output format is write-only. As in the [two-draw comparison](how-much-to-keep-on-a-full-scan-of-the-signed-measurements.md#the-price-of-seeing-the-entire-measurement-print), its entire contents fit in $`o(L)`$ bits and can be combined at the end. A random tape whose read index carries state must count that index. Independent fresh coins can instead be generated privately.

Each move crosses one cut. Among the cuts after slots $j$ with $`L/4\le j\le3L/4`$, assign the run to the **first** with at most $`\lfloor 4T/L\rfloor`$ crossings. Such a cut always exists. For each fixed $j$ multiply the bounded real or substituted score by the indicator that this is its assigned cut. Take the difference of expectations at fixed old input and order as in the parent, obtaining $`\Delta_j`$. Even if the proposal is supplied at the start and affects the trajectory,
```math
                     \Delta=\sum_j\Delta_j .
```
No distribution is conditioned on the reader taking a short path.

For this $j$ use the following simulation. Supply the whole left interval to one party, the right to the other. When the head crosses, send its state. The entering location and direction are already known. Abort with score zero **before** passing the state one time too many. Otherwise the left party can check all earlier eligible crossing counts from its local history, and the parties know the count at $j$. They include the resulting indicator in the score. Control bits for a stop, abort and the final answer cost a constant per transfer plus a constant. Two independent draws at this same cut on the same old data and order therefore use
```math
                   O\big(\lfloor 4T/L\rfloor(S+1)+1\big)+o(L)
```
bits in total. In particular when there is no transfer one need not send even the initial state. This is a communication simulation. Counting earlier crossings locally need not fit in the reader's memory.

To generate the correct uniform shuffle, first independently put each physical slot in the left interval with probability $`j/L`$. Use uniform ranks within the two intervals. In a block each pair of table slots is split with probability $`2(j/L)(1-j/L)\ge3/8`$. Activate a block when its plant is split and there are at least $`N/8`$ splits in the block. The probability of activation is at least $`1/4`$. Reveal all inactive data and all unsplit entries in active blocks. Before conditioning on the interval length, the active blocks given their set are independent copies of $`\mu`$ with $`J_0=\lfloor N/8\rfloor`$ and layout law tilted by $`(J/N){\bf1}_{J\ge N/8}`$. Use the two-slot symmetry to put the left halves on the same side regardless of orientation. The chance of fewer than $`B/8`$ active blocks is at most $`e^{-B/32}`$.

Insert the indicator that the left count is **exactly** $j$ in the protocol. The count is public, so abort with zero on a mismatch. This event has probability at least $`1/(L+1)`$, since $j$ is a mode of that binomial law. Conditional on the count, the ordering is uniform and independent of the old table bits. This charges the conditioning without asserting independence of blocks after it.

Apply (2) with $`b=1`$ to the product of the two signed tests in [the Fourier expansion of the score](how-much-to-keep-on-a-full-scan-of-the-signed-measurements.md#the-price-of-seeing-the-entire-measurement-print), equation (4) there. Both trials use the same indicator of the public count. Each has its own assigned-cut test. For clarity, at fixed correction codes and pairs of characters, the two measurement contributions together still give a uniform row on each old block. Use that row as $P$ and fill one reserved measurement row last to realize the conditioning. All unreserved taps, prefix offsets, inactive signs, output masks, distinctness events and computation of proposed readings use the same simulation as there. Only the indicator of the chosen path is extra. The cap holds on every transcript. In particular no free choice among assignments of opposite signs was made.

If $`T(S+1)\le cL^2`$ for sufficiently small $`c\gt0`$, this simulation fits the total cost cap in (2) whenever at least $`B/8`$ blocks are active, since $`L\sim 2BN`$. For $`t=26k`$ measured bits and at most $`2^{j_0}`$ correction codes with $`j_0=O_h(k)`$, we obtain
```math
 \begin{aligned}
 \mathbb E \Delta_j^2&\le
   2^{2(t+h+j_0)}(L+1)(e^{-B/32}+2^{-B/8}),\\[0pt]
 \mathbb E|\Delta|&\le L\max_j\sqrt{\mathbb E\Delta_j^2}.
 \end{aligned}
```
Here the expectations use the shared old input and uniform ordering. Only one factor $`L+1`$ is needed because the two trials use one shared ordering. Taking $`C_h`$ sufficiently large makes the result $`o(m^{-2})`$. This contradicts the same [actual versus substituted sign comparison](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) as in the fixed-pass case, proving (1). The direct address test again allows any fixed inverse power by enlarging $`C_h`$.

## A matching tradeoff across many passes

Restrict to table inputs with every name in the six rows $`X,Y,Z,Z',D,D'`$ of every block occurring at least $`q^2/8`$ times in the table. This costs $`e^{-\Omega(q^2)}`$ in probability. For the first two rows the counts are $`2q^2`$. For each of the others at least $`q^2-1`$ independent entries contribute with probability $`1/4`$ or $`3/4`$. Use a binomial tail and a union bound. The signed comparison survives the restriction, since all scores are bounded on the discarded draws. Require the algorithmic caps on every input, truncating before excess if necessary.

For full arity $M$, both $M$ and the number of exterior rows are $`m k^{O(1)}`$. Keep enough bits for all exterior rows with literal names, the name counts, and the working arrays for the [one-pass control](how-much-to-keep-on-a-full-scan-of-the-signed-measurements.md#a-one-pass-control-without-a-chart). This is $`O(m k^{c_0})`$ bits for an absolute $`c_0`$, without any table bitmaps. The following works for budgets $`m k^{c_0}\le W\le L`$, increasing $`c_0`$ if necessary.

1. Count occurrences in one pass. Those above $`M^{3/2}`$ identify exactly the six rows, since the whole exterior is smaller while $`q^2/8`$ is larger. Save the rows containing at least one low name in another pass. These are exactly the exterior. Read the three one-hot chains of each block, including the active signs, and the equal copies from this list. Chains are not yet grouped into blocks.
2. Use one further pass to group chains. Each real table row identifies three chains after translating the equal copy. Ignore dummy entries with a pinned third name. Join the indicated chains. Every triple except one occurs in at least one real row, so these components are the desired blocks. Maintain the component labels on the chain names. There is no need to store the graph on all pairs.
3. Order the $`Bq^3`$ possible triples by the groups and names just recovered. Process batches of $W$ consecutive triples. One pass per batch sets a bitmap of which triples are prohibited in either table, ignoring dummy rows and translating equalities. Save just the unique missing triple per block. Apply the same propagation and full verification as in the parent, using an extra pass for the table clauses. The two words and their whole coordinate difference fit. No guessed values on the old input enter this reader.

This takes $`O(W)`$ bits and $`O(L/W)`$ passes including rewinds, so $`O(L^2/W)`$ head moves. Local work and checks have polynomial caps including on malformed inputs. The memory parameter can be chosen by the algorithm, for example using a fixed power of the supplied length. The reader needs no true layout, and works at every ordering and signing in the restricted family. This is a tradeoff for movement of one head. It does not charge local time at the same rate as head motion.

## Direct checks and limitations

The [finite check](../experiments/pasting_two_offers_at_a_third_planted_site.py) realizes all 16 parities on four eligible locations by rows of the actual old block. On 48 likelihood truncations it tests 7,368 conditional rectangle calculations. The retained weights, rectangle identities and paste tests use exact arithmetic. The entropy comparison uses numerical logarithms. A raw likelihood product at most one on the support reaches 512 on the all-ones input. This illustrates the warning from the supervisor about (4). On three sites the exhaustive binary test finds 1,416 of 65,536 rectangle pairs with zero variation. None has exactly two live plants. The movement comparison checks 2,640 cuts with nine different first light cuts.

The three declarations in the [Lean file](../lean/ThreeSitesOfAPlantedTable.lean) passed Lean 4.19 at trust zero with only the standard three axioms. The marginal information transfer, conditional entropy argument, simulation and growing family comparisons remain handwritten. I have not established a barrier to unrestricted public search. Even the easy full reconstruction just given is outside (1)'s excluded range.
