# How many rows support an active gate count?

For the [fixed active rule](charging-only-true-gates-on-sat-permissions.md) on arbitrary Boolean circuits, both signs together need at least order $`s^2\log s`$ distinct inputs at gate budget $s$ and target error $`1/s`$. This is a necessary bound for every successful rule of this form. The matching existence theorem requires circuit hardness. We do not have that hypothesis on SAT. A *single* witness can use much less than the common list.

Here is a sharper statement with asymmetric costs. Let $n$ be the number of input bits, $`s\ge Cn`$ for a sufficiently large absolute constant $C$, and $s$ sufficiently large. Use free literal signs and count binary De Morgan gates with arbitrary reuse. Write $`L=s^2\ln s`$, $P$ for the number of distinct positive inputs of the law and $Q$ for the number of distinct negatives used across all its witnesses. Repetitions and weights are free. There is no assumption that these inputs or the witnesses can be found efficiently.

* **Necessary.** If every designated AND of every circuit of size at most $s$ has active loss probability below $`1/s`$, then
```math
Q=\Omega(L),\qquad P\ln(2+Q/L)=\Omega(L).
```
  This holds even if only literals true at the positive input have to be accepted. On the SAT permission array with $v$ names we also have $`Pv=\Omega(L)`$, independently of $Q$.
* **Sufficient under hardness.** Fix any $`\tau\ge1`$. If the binary circuit complexity of the function exceeds $`C'ns^2\tau`$ for a sufficiently large absolute $`C'`$, there is an exact law with
```math
Q=O(\tau L),\qquad P=O(L/\ln(2+\tau)).
```
  Thus for example $`\tau=1`$ matches both lower bounds at minimum order of total support. The upper bound for increasing $`\tau`$ spends additional hardness. These parameters do not imply that a particular function has the required hardness.
* **Incidences.** List separately for each positive $x$ the negatives $`Y_x`$ used by any witness with that positive. Then $`\sum_x |Y_x|=\Omega(sL)`$, counting the same negative once for each positive it serves. If every witness uses at most $r$ negative rows, even with different lists at the same $x$, then $`r=\Omega(s)`$. For SAT on two disjoint equal copies of a hard input length, the same hardness hypothesis on one copy at $`\tau=1`$ suffices for $`r=O(s)`$ with exact literal consistency, $`P=O(L)`$ and $`\sum_x |Y_x|=O(sL)`$. This construction can use $`O(sL)`$ distinct negatives in total. Simultaneous sharpness for the common list and the local lists is left open.

The distinction from a two-sided anti-checker is important. We need the hit rate on positives below $`1/s`$ for every circuit which is **zero** on the negative sample. These tests can choose their entire logic after looking at both supports. The lower bound exploits that choice.

## Reduce to one-sided tests on the same rows

Put $`A=2048`$. By [common conditioning](charging-only-true-gates-on-sat-permissions.md#extracting-one-positive-law-from-arbitrary-witnesses), a successful law gives a positive distribution $`\mu`$ on a subset of the same $P$ rows such that every test $h$ costing at most $`s/2`$ and vanishing on the $Q$ negatives satisfies
```math
\mu(h)\lt  A/s.
```
Here and below $`\mu(h)`$ means the probability of output one. If individual witnesses use different samples, the conditioned **joint** distribution $`\rho`$ also obeys
```math
\Pr[h(x)=1,\ h|_{Y_F}=0]\lt A/s
```
for every $h$ in that size range, where $`Y_F`$ is the witness's own sample. In fact the same fixed conflicting test exposes $h$ on that event, since only the trace on $`Y_F`$ matters.

In the reverse direction, if a positive law scores below $`1/s`$ against every one-sided test of size $`s+n`$, the [maximal exact family](charging-only-true-gates-on-sat-permissions.md#reconstruction-by-the-greatest-exact-family) works once all two-position restrictions of the positives have negative matches. We arrange those matches in the upper bound.

## A sufficient hardness assumption

Write $`X,Y`$ for the full positive and negative sets of the function $f$. Use only positives $`X_*`$ whose restrictions to at most two coordinates have matches in $Y$. All other positives are handled exactly by the OR of the at most $`O(n^2)`$ one- and two-literal terms excluding all $Y$. This overhead fits the hardness assumption. In particular, both $`X_*`$ and $Y$ must be nonempty.

Put $`\delta=1/(100s\tau)`$. There are probability measures $`\mu,\nu`$ on $`X_*,Y`$ such that, for **every** circuit $h$ of size at most $`s+n`$,
```math
\mu(h)\le\delta+2\nu(h).
```
Otherwise finite minimax on pairs $`(x,y)`$ and tests $h$, with payoff $`h(x)-2h(y)`$, gives a mixture of tests whose least positive acceptance $p$ on $`X_*`$ exceeds $`\delta+2q`$, where $q$ is the greatest negative acceptance. Only the two marginals of a pair distribution affect the payoffs. Take $`m=\lceil C_0 n/p\rceil`$ independent tests. Accept when at least $`3pm/4`$ accept. Multiplicative Chernoff bounds at rates $p$ and $`p/2`$ give error $`\exp(-\Omega(pm))`$ on each relevant word. By a union bound there is one choice correct on them all. Thresholding costs $`O(m)`$ gates by carry-save addition and comparison to the hardwired threshold. With the easy positives restored, the entire circuit costs $`O(ns^2\tau)`$, a contradiction.

There are $`\exp(O(s\ln s))`$ tests by listing the two input indices and operation at each gate. Choose $`\lceil C_1\tau L\rceil`$ negative draws from $`\nu`$. With positive probability every test vanishing on the sample has $`\nu(h)\lt \delta`$, since an individual exception survives with probability at most $`\exp(-\delta C_1\tau L)`$. Add one representative per feasible two-position pattern, at most $`O(n^2)`$ more. Fix this sample. Now every vanishing test satisfies $`\mu(h)\lt 3\delta`$. Draw
```math
p_0=\lceil C_2 L/\ln(2+\tau)\rceil
```
positives from $`\mu`$. For any such test the probability of empirical mean at least $`1/s`$ is at most $`(3e/(100\tau))^{p_0/s}`$ by the upper binomial tail. Another union bound makes all tests pass for one choice. The ceiling does not affect the asserted order, since the hardness hypothesis and the size of a full truth table imply $`\ln(2+\tau)=O(n)`$. Use the empirical law and the maximal family.

## Cheap address operations

These constructions are used only to contradict the necessary one-sided condition. Nonuniformity allows every hash, choice of addresses and lookup value to be fixed in the circuit. Constant factors include the dual rails. Increase $C$ in $`s\ge Cn`$ to leave space for a fixed number of linear-size operations.

1. A linear-cost sketch separates any $M$ specified words using $`O(\ln(2+M))`$ output bits. Encode the word by a fixed-distance binary code with $`O(n)`$ XOR wires, and choose independent output positions with repetition. By [Drucker and Li, v1, Section 3 and Corollary 3.14](https://arxiv.org/pdf/2402.00378v1#page=16), we can take relative distance $`1/8`$ and length $`32n`$. Section 3 specifies XOR gates. Two words collide with probability at most $`(7/8)^w`$ on $w$ selected bits. Take $`w=\lceil 24\ln(2+M)\rceil`$ or just the original $n$ bits if shorter. In particular for $`M\le 2s^4`$ use a sketch of $`w=\lceil 100\ln s\rceil`$ bits. On any fixed such list the probability of an accidental collision is $`o(1)`$. In this last case keep the stated length even if $n$ is smaller.
2. On distinct sketches of the last length, hash to a power of two $`R\le s^5`$ by a random polynomial of degree less than $`k=\lceil 200\ln s\rceil`$ over $`\mathbb F_{2^w}`$, keeping $`\log_2 R`$ output bits. Any at most $k$ distinct arguments have independent uniform outputs by interpolation. Polynomial-basis multiplication and reduction modulo a fixed irreducible polynomial take $`O(w^2)`$ binary gates by school arithmetic. The entire additional cost is polylogarithmic in $s$. No independent random table on the original cube is assumed.
3. Recognize any list of $`d=\lfloor s/128\rfloor`$ or fewer addresses of at most $`5\log_2 s`$ bits within the remaining budget. Cut into chunks of $`\lfloor(\log_2 s)/2\rfloor`$ bits. A binary tree of prefix tests computes all equalities in each chunk at $`O(\sqrt s)`$ cost. At most twelve chunk equalities per address and an OR over the list cost at most $`12d`$ more. We need only the positive output sign of this final test. With the sketch and hash the cost fits $`s/2`$.
4. For a longer sketch of $`w\le n`$ bits, the same budget allows recognition of
```math
\Omega\left(\frac{s\log s}{\max(w,\log s)}\right)
```
  specified strings. For $`w\le s^{1/4}`$ the chunk trees still cost $`o(s)`$, and the comparisons cost $`O(1+w/\log s)`$ per string. Otherwise split the desired strings into batches of $`\lfloor(\log_2 w)/2\rfloor`$. Group the input positions by the column they form across that batch. Compute the all-one and all-zero checks on each such group, at total cost $`O(w)`$. Each string in the batch requires just a conjunction of at most $`\sqrt w`$ of these checks. Thus each batch costs $`O(w)`$, even the last partial batch. Since $`\log w=\Omega(\log s)`$ and $`s\ge Cn`$, this gives the stated capacity.

These sketches are Boolean subcircuits. Only the bit positions chosen from an already computed codeword can be read without more gates.

## A counting lemma with some private negatives

This is the lower bound that allows partial reuse of negative inputs. Choose any event of mass $`\eta\ge 4A/s`$ under $`\rho`$, involving at most $`p_0`$ distinct positives. Suppose that throughout this event all individual negative lists lie in one common pool of $`q_0`$ negatives plus at most $`Bs`$ additional negatives per witness. These additions may depend arbitrarily on the witness, and $`B\ge0`$. We claim
```math
p_0\ln\left(\frac{2+B+q_0/L}{\eta}\right)
  \ \ge\ c\eta L                                      \qquad (1)
```
for a sufficiently small absolute $c$. Taking the whole conditioned space and no private rows gives the claimed tradeoff for $P$ and $Q$. Taking no common rows instead will give the incidence bound.

Write $`D=2^{24}A`$. Suppose (1) fails, so $`p_0\lt L`$. We may count just the positives actually used. Our contradiction will be one random test, from a law independent of the realized witness, such that for **each** witness of the event the probability of hitting its positive and missing its own negatives is greater than $`A/(s\eta)`$. Averaging then contradicts the joint bound. A few small-support cases use the conditional mean directly.

**Long addresses.** If $`B\gt s^2`$ or $`q_0\gt s^4`$, choose the long sketch above using the size bound $`M=p_0+q_0+\lceil Bs\rceil`$. For each fixed witness, with probability at least one half the sketch is injective on all event positives, the common pool and that witness's private negatives. The sketch is sampled without learning that witness. Accept the heaviest event-positive addresses, by positive weight under the law conditioned on the event, up to the long-address capacity. Here we select the positive words before sketching. On injection, membership in this chosen list is tested exactly on all the rows relevant to the witness. Since
```math
\max(w,\ln s)=O\left(\ln((2+B+q_0/L)/\eta)\right),
```
the conditional success probability averaged over sketches is at least half the smaller of one and a constant times
```math
L/(sp_0\ln((2+B+q_0/L)/\eta)).
```
This suffices by $`\eta\ge4A/s`$ and the assumed failure of (1).

**Short lists.** Henceforth $`q_0\le s^4`$ and $`B\le s^2`$. If $`p_0\le\eta s^2/D`$, use the heaviest $d$ positives or all if fewer. An independent uniform binary matrix projecting to $`\lceil 10\log_2 s\rceil`$ bits is injective on the relevant at most $`2s^4`$ words for each fixed witness with probability greater than half by a union bound. This projection costs $`O(n)+o(s)`$. Group at most $`\lfloor(\log_2 s)/2\rfloor`$ output rows together, and within each group add input bits having identical coefficient columns by XOR. This costs $`O(n)`$ per group. Combine at most $`\sqrt s`$ partial sums per output. There are boundedly many groups. The chunk tests now need at most $22$ comparisons per address, so $d$ still fit. The conditional probability at least $`\min(1,d/p_0)/2`$ again suffices.

**Heavy bins.** In the remaining case set
```math
t=\lceil Dp_0/(\eta s^2)\rceil,\qquad
U=1024((1+B)s^2+q_0/\ln s).
```
Use a power of two $`U\le R\lt 2U`$, hence $`R\le s^5`$ for large $s$. A bin is good if it contains exactly $t$ event positives and no member of the common pool. The private rows are **not** used to make this choice.

Under fully independent uniform labels the chance of a particular bin being good is
```math
p=\binom{p_0}{t} R^{-t}(1-1/R)^{N-t}
\ge (p_0/(tR))^t\exp(-2N/R),\qquad N=p_0+q_0.
```
Indeed $`\binom{p_0}t\ge(p_0/t)^t`$. We have $`N/R\le(\ln s)/1024`$ and $`t\le 2Dp_0/(\eta s^2)`$. In particular $`t\le p_0`$ for sufficiently large $s$. Also $`tR/p_0\le4096D(1+B+q_0/L)/\eta`$. Thus
```math
t\ln(tR/p_0)
 \le C_D\frac{p_0}{\eta s^2}\ln((2+B+q_0/L)/\eta)
 \lt  C_D c\ln s
```
for a fixed $`C_D`$. Take $c$ small enough that this is at most $`(\ln s)/8`$ and $`t\le\ln s`$. Hence $`p\ge s^{-1/4}`$.

Fix a marked event positive $x$. Let $G$ mean that $x$ lies in a good bin. Let $M$ count good bins. Under full independence
```math
u=\Pr(G)=Rtp/p_0,\qquad
\mathbb E[1_G M]\le u(1+2Rp).
```
For the second estimate two specified distinct bins are both good with probability at most $`2p^2`$. The ratio to $`p^2`$ is zero if $`p_0\lt 2t`$. Otherwise it is
```math
\frac{\binom{p_0-t}{t}}{\binom{p_0}{t}}
\frac{(1-2/R)^{N-2t}}{(1-1/R)^{2N-2t}}
\le(1-1/R)^{-2t}\le2.
```
Given that both are good, $x$ is in the first with probability $`t/p_0`$ by symmetry. Sum over ordered pairs and include the equal-bin term $u$. If $y$ is any one private negative outside the common pool, its probability of landing in any particular bin is still $`1/R`$ independently of these events.

**Limited independence.** For each marked witness condition on a sketch injective on all $N$ words and its private negatives. This has probability at least half. Use the polynomial hash in the address construction. The one-bin and two-bin probabilities just used, even with the mark and a specified destination for a single private negative, have vanishing relative error compared with the ideal probabilities. To see this, specify the identities sent to the named bins. There are at most $`2t+1`$ fixed labels including the private destination. Conditional independence survives through order $`\lceil100\ln s\rceil+2`$. What remains is avoidance of one or two bins by at most $N$ words. For $`a\in\{1,2\}`$ forbidden bins, the consecutive inclusion-exclusion bounds through order $`j=\lceil100\ln s\rceil`$ agree with those under full independence. Their gap is at most
```math
\binom Nj (a/R)^j\le(eaN/(jR))^j\le(e/400)^j .
```
If $`N\lt j`$, use the exact sum. The ideal avoidance probability is at least $`(1-2/R)^N\ge\exp(-4N/R)\ge s^{-1/2}`$. The relative estimate survives summation over disjoint choices of identities. Impossible events stay impossible. The same estimate holds term by term for the marked first moment.

**Selection.** Pad the list of good bins with dummy entries to length $`M'=\max(M,\lceil Rp\rceil)`$. Choose $d$ entries uniformly without replacement, ignoring dummy entries in the circuit. For the implemented hash after conditioning on injection,
```math
\Pr(G)\ge u/2,\qquad
\mathbb E[1_G M']\le(1+o(1))u(2+3Rp)\le4uRp.
```
By Markov's inequality, mass at least $`u/4`$ has $G$ true and $`M'\le16Rp`$. Since $`d\le Rp`$, the positive is hit with probability at least $`ud/(64Rp)`$.

Padding limits the conditional probability of selecting a particular good bin to $`a_0=d/(Rp)`$ and that of selecting two specified distinct good bins to $`a_0^2`$. For any one private $y$ outside the pool, the probability of selecting both $x$ and $y$ is at most
```math
\frac{2u}{R} a_0 +4up\,a_0^2
\le 6u a_0\,d/R.
```
For the first term $y$ lands in the marked bin, good and selected. For the second it lands in a distinct good bin. Before selection the latter probability is at most $`(1+o(1))\mathbb E_{\rm ideal}[1_G (M-1)]/R\le4up`$ by the two-bin comparison. At most $`Bs`$ private rows cost at most $`6Bs\,d/R\lt 1/128`$ times $`ua_0`$ in total. All common negatives are avoided. Removing the injection conditioning costs at most a factor of two. Thus the chance of hitting $x$ while missing its whole private list is at least
```math
\frac{ud}{256Rp}=\frac{dt}{256p_0}\gt \frac{A}{s\eta}.
```
This proves (1). The selected labels, including all choices based on the event support, are circuit constants. No gate evaluates a histogram on the original domain.

## Why the common negative list alone must be large

Suppose $`Q\le L/(16D)`$. Repeat the hash argument, now calling a bin good simply when no listed negative lands there. Take a power of two
```math
s^2/D\le R\lt 2s^2/D.
```
For each fixed positive $x$ the sketch need only separate the $Q$ negatives and $x$. The choice of good bins never uses $x$. Full independence gives
```math
p=(1-1/R)^Q\ge\exp(-2Q/R)\ge s^{-1/4},\qquad
u=p.
```
Two distinct bins are good with probability at most $`p^2`$ by $`1-2/R\le(1-1/R)^2`$. Independence of the marked destination gives the same marked first moment bound. The inclusion-exclusion proof applies with $`N=Q`$, using $`Q/R\le(\ln s)/16`$. Thus padded selection hits each positive with probability at least $`d/(128R)\gt A/s`$, including the factor for injection. Every selected label avoids the entire negative list regardless of collisions. This contradicts the one-sided condition and proves $`Q=\Omega(L)`$.

## Incidences and the largest private list

For any real $`1\le b\le s`$, the mass under $`\rho`$ of witnesses using at most $b$ negative rows is at most $`8Ab/s`$. Use one random affine binary projection to a power of two $`2b\le R\lt 4b`$ and accept just label zero. This costs $`O(n)+o(s)`$ gates by the grouped construction. Each pair of different inputs has independent uniform addresses, so a marked positive hits and avoids its own at most $b$ negatives with probability at least $`(1-b/R)/R\ge1/(8b)`$. Apply the joint bound. In particular $`r=\Omega(s)`$.

To count incidences write $`J=\sum_x|Y_x|`$ and $`b=s/(32A)`$. We can assume $`J\le sL`$. Mass at least $`3/4`$ remains on positives with $`|Y_x|\gt b`$. Group these by ranges
```math
2^j b\lt  |Y_x| \le 2^{j+1}b,\qquad j\ge0.
```
Only $`O(\ln s)`$ ranges can be nonempty since $`J\le sL`$. If their masses are $`\eta_j`$, some range has $`\eta_j\ge c_1 2^{-j/2}`$ for an absolute $`c_1\gt 0`$, by summing the geometric series. We may also require $`\eta_j\ge 4A/s`$, since smaller masses together contribute $`o(1)`$. Apply (1) with no common pool and $`B=2^{j+1}b/s`$. Its logarithm is at most $`C_3(j+1)`$. Thus the number of distinct positives in that range is at least $`c_4L 2^{-j/2}/(j+1)`$. Multiplying by $`2^jb`$ gives
```math
J\ \ge\ c_5 sL\, 2^{j/2}/(j+1)=\Omega(sL).
```
This does not require a uniform law on either the positives or the witnesses.

## Exact local lists by changing one of two inputs

Suppose the hardness assumption holds on one SAT length, with $`\tau\ge1`$. Form one permission array on twice as many names, placing two SAT instances on disjoint groups, with all other clauses released. The new length is within a constant factor. Take $`s\ge Cn`$ large enough for the new length. Choose $`x_1,x_2`$ independently according to the positive law $`\mu`$ from the minimax argument on the original length. This is a positive of the larger problem. For each side sample $`b=\lceil100s\tau\rceil`$ independent negatives from $`\nu`$ and replace just that side, keeping the other fixed. All $`2b`$ rows are negative. Add three more negatives, each obtained from the positive by requiring all eight clauses on one of three distinct triples. Every two-position restriction now has a match, since at least one of the three changes touches neither position. Use the maximal exact family on this local sample.

Fix an AND output $g$ of a size-$s$ circuit. If $g$ is true and its trace is rejected, there cannot be a hit among the replacements of each side. Any two such hits would jointly agree with the positive in every column, since the changed positions of the two rows are disjoint. For the first side, condition on $`x_2`$. The restriction $h$ of $g$ to the first input has size at most $s$. With $`q=\nu(h)`$ the probability of a positive hit and no first-side hit is
```math
\mu(h)(1-q)^b\le(\delta+2q)(1-q)^b
\le\delta+2/(eb).
```
The other side obeys the same bound. Hence the probability of an active loss is below $`1/(20s\tau)`$. This bound is for each designated gate in each candidate. We used the two-input construction only to charge exactness on an actual SAT length.

As in the sufficient bound, take $`O(L/\ln(2+\tau))`$ independent complete witnesses and a union bound over all circuits and designated gates to obtain an empirical law with error below $`1/s`$. In detail, for $m$ samples an individual upper tail is at most $`(e/(20\tau))^{m/s}`$. This gives $`r=O(s\tau)`$ and $`J=O(s\tau L/\ln(2+\tau))`$, counting each sampled list even when the same positive repeats. For constant $`\tau`$ all three orders for local size, incidences and positive count at that local size match. No simultaneous claim on the minimum union of the negatives follows.

## The verifier also costs positive support

For SAT, an accepted positive of length $n$ has a $v$-bit satisfying assignment verifiable in $`O(n)`$ gates. Take the $t$ heaviest positives of $`\mu`$, or all if fewer, where
```math
t=\lfloor c_6 s\log_2 s/v\rfloor.
```
Choose a random affine binary hash to a power of two $`4t\le R\lt 8t`$. Each designated positive has probability at least $`3/4`$ of being alone in its address among the chosen positives. Supply the witnessing assignment there, with arbitrary values elsewhere. Verify on the original input. This gives a one-sided test even on negatives outside the given list.

For clarity, an arbitrary $v$-bit table on $R$ addresses costs $`O(vR/\log R)`$ gates. Take $a$ a power of two between $`(\log_2 R)/4`$ and $`(\log_2 R)/2`$. Precompute every function of the low $`\log_2 a`$ bits by disjunctions of minterms, for $`O(a2^a)`$ gates. For each high address, select the proper precomputed function at each output. All high-address equality tests cost $`O(R/a)`$ together by a prefix tree and the final ANDs and ORs cost $`O(vR/a)`$. Since $`n=8\binom v3`$, we have $`\log R=\Theta(\log s)`$. Choosing $`c_6`$ small enough and $C$ large enough includes the table, hash and verifier in $`s/2`$. Therefore
```math
(3/4)\min(1,t/P)\lt A/s,
```
which proves $`Pv=\Omega(L)`$. A procedure extracting the assignment from a shorter per-input hint with enough gate slack gives the corresponding improvement, provided the resulting table and lookup still fit. Compressing truth labels alone ignores this verifier access.

## Checks and remaining burden

[ActiveFusionProbability.lean](../lean/ActiveFusionProbability.lean) proves the common-conflict averaging step and the marked selection estimate for finite real weights. For the latter, take weights zero off $G$, the actual padded count for the number of choices and $`K=Rp`$. Lean 4.19.0 with `--trust=0 -DwarningAsError=true` and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` reports only `propext`, `Classical.choice` and `Quot.sound` for `common_conflict` and `marked_selection`. The occupancy comparison, hash cost, verifier construction, sampling and asymptotic inequalities here are handwritten.

[Lipton and Young, Theorem 6](https://arxiv.org/pdf/cs/0205035#page=4) use the circuit-input minimax game for two-sided error against circuits measured by encoding length. We use its strategy comparison with a different payoff and count gates, including the hash circuits used in the reverse direction. The [anti-checker lemma in Oliveira, Pich and Santhanam, Section 4.1](https://theoryofcomputing.org/articles/v017a011/v017a011.pdf#page=17) addresses construction under a circuit simulation assumption. [Pich, Section 4.1, Theorem 7](https://arxiv.org/pdf/2212.09285#page=26) gives completeness of anti-checker Fusion with a family of semi-filters on a restricted universe. That is an integral cover question. The present bounds concern **one fixed law**, active gates computed in budget, and separate positive, negative and incidence counts. The [ordinary loss obstruction](how-many-distributions-are-needed-to-count-boolean-gates.md) concerns another quantifier. We also checked one-sided anti-checkers, sparse sample supports, approximation barriers, limited independence and circuit-input games. Priority beyond these comparisons is unresolved.

The necessary bounds do not upper-bound support on SAT. The sufficient construction uses the very hardness we seek. A proof from the active criterion would need, for every fixed polynomial budget on arbitrarily large SAT lengths, a positive distribution beating the one-sided tests, or an argument that establishes the required law directly. An efficient anti-checker generator would be extra. These cost comparisons give neither a generator nor the lower bound for SAT.
