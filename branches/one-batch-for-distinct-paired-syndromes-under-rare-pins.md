# Exact generation of distinct paired syndromes under rare pins

For a binary $N$ by $N$ matrix $M$ with three ones per row and column, put $t=N/8$ and assume integral $t$. A marked coordinate has value zero on every kernel vector of weight at most $2t$. Given a shift $`\sigma`$ and any consistent partial setting of the **first** syndrome, use the distinct addresses

```math
 S=\{s:\ s\text{ extends the pins},\space
      \exists x,z,\ Mx=s,\ Mz=s+\sigma,\ |x|,|z|\le t\}.
```

There is one atom per $s$, even when many pairs $(x,z)$ realize it. Assume $S$ is nonempty. Pins on the mate translate to further pins on the first syndrome.

**Result.** Uniform exact sampling from $S$ in expected polynomial time on all such inputs is equivalent to SAT in RP in the classical model, or SAT in BQP in the quantum model. The output is measured. The construction also supplies two verified words for the reported address, with no uniformity claim on those words. It uses a single nonadaptive batch of polynomially many bounded-error SAT calls. A rare branch uses the description of the base algorithm and ordinary computation. There is no black-box claim for an unknown noisy oracle.

The hard direction already holds with an exponentially rare pin, a displayed member and both words supplied, and only one designated syndrome row requested to variation error $1/10$. Either marked value of the shift is allowed. Thus the conditional objective still needs an actual efficient sampler or another way of deciding SAT. Under the external premise $`\mathsf P=\mathsf{BQP}`$, such a quantum sampler would give $`\mathsf P=\mathsf{NP}`$.

## A pin that preserves the old problem exactly

Start with the [public-shift construction](one-row-of-a-paired-prism-address-with-a-public-short-lift.md) at `56538e61`. On its unpinned addresses a designated row has probability tending to $1/2$ on NO and at most $37/128+o(1)$ on YES. The address itself has an efficient partial verifier recovering both lifts on a fraction within exponentially small error of one. The old converse samples from this verifiable subset. Its bound alone gives no coverage under arbitrary pins. Even an exponentially small exceptional set could contain the whole conditioning event.

For any such $`N_0`$-site instance take a direct sum with the $24a$-site circulant $C$ of consecutive triples, $`a=N_0`$. Set the new mark at extra site zero. The new budget is $`t_0+3a`$. In the kernel of $C$, two initial bits force a period-three sequence having even parity on each period. All three nonzero possibilities have weight $`16a>2(t_0+3a)`$. Both degrees remain exactly three.

Let $u$ be one on the first $3a$ sites only. In this block add shift $Cv$ where $v=0$ or $`v=e_0+e_{3a}`$. Pin all these new syndrome rows to $Cu$. The representatives $u,u+v$ have weight $3a$ each. In each coset every other word has weight at least $`16a-3a>t_0+3a`$. This has two consequences.

* The pinned addresses correspond bijectively to the old ones and preserve all their lift multiplicities. Appending $u,u+v$ to the old displayed pair gives the required public example. The old public short shift can also be extended by $v$.
* Replacing $u$ by any word of weight $3a$ containing site zero and omitting site $3a$ gives the same cost. These give $`\binom{24a-2}{3a-1}`$ disjoint copies before pinning, since no two such words differ by a nonzero kernel vector. This count grows exponentially in the new length.

The old row retains its gap even after giving the sampler a completion of the pin. Truncate an exact expected-polynomial procedure at twenty times its mean bound to lose at most $1/20$ in variation. Thus the earlier decision test applies. In the classical case a bounded-error decision can be used on successive restrictions with amplified accuracy, accepting only after checking the completed SAT witness. This gives RP. No procedure for empty pins is needed.

## Hash the outputs and verify the lifts

The upper bound works for any polynomial-time predicate $V(y,w)$ on $n$ visible and $m$ hidden bits with nonempty projection. Pad a zero-length field canonically if necessary. Here $y$ encodes the free syndrome positions, $w$ contains both words, and $V$ checks all pins, the two weights and all rows. Write $s$ for the number of distinct visible strings.

We use bounded buckets as in [Bellare, Goldreich and Petrank, Theorem 3.1](https://cseweb.ucsd.edu/~mihir/papers/ug.pdf#page=7), nonadaptive preimage listing as discussed by [Shaltiel and Umans, §5.3](https://users.cms.caltech.edu/~umans/papers/SU05-final.pdf#page=17), and [Valiant–Vazirani isolation](https://ics.uci.edu/~vazirani/ValVaz.pdf). The issue after projection is that the visible answer by itself can lack a polynomial-time verification test. The following bounds are direct.

Let $D$ be the least power of two at least $8(n+1)$ and $P$ the least power of two at least $n+1$. Guess $j$ uniformly from $0$ through $P-1$ and fail if $`j>n`$. Pick a $D$-wise independent random hash from $n$ bits to $j$ bits. A uniform polynomial of degree below $D$ over a binary extension of degree $r$ suffices, projecting its value to $j$ bits. Take $r$ to be the smallest power of two at least $n$. Embed inputs by zero padding. Distinct interpolation points give independent values by the Vandermonde determinant. For an explicit tower start with trace-one element $`\tau=1`$ over the binary field. Adjoin a root $X$ of $`X^2+X+\tau`$ and replace $`\tau`$ by $`X\tau`$. The quadratic has no root in the lower field since a sum of a square and its argument has trace zero. The new element has relative trace $`\tau`$ and therefore absolute trace one. The successive quadratic arithmetic has polynomial cost in $r$.

Choose a uniform bucket and a slot $`\ell`$ uniform from 1 through $D$. Ask whether **some** bucket anywhere contains $D+1$ distinct visible strings, each with a lift. If yes, fail. Ask for each $`1\le k\le D`$ whether the selected bucket contains $k$ strictly increasing visible strings with respective lifts. Use the largest affirmative $k$, failing if none or $`k<\ell`$. All these questions are ordinary NP questions. With exact answers the ideal trial reports the $`\ell`$th string in the bucket in canonical order. Indeed asking for each of its one-bits in such a $k$-tuple recovers it, since at the correct $k$ the visible tuple is fixed. The questions for all guesses can be issued together.

For any hash passing the global test at any scale, each string has probability $1/(2^jD)$ of being returned. Write $c/s$ for its unconditional probability. The two size ranges below give $`c\ge c_0=1/(2PD)`$.

* If $`s\le D/8`$, use $j=0$ and success at least $1/D$ conditional on that guess.
* Otherwise take $`j=\lceil\log_2(8s/D)\rceil\le n`$. The mean occupancy belongs to $`(D/16,D/8]`$. A union bound over buckets and sets of $D$ strings gives overflow probability at most $`2^n(e/8)^D<1/2`$. The conditional success on a good hash exceeds $1/16$.

We next replace the visible bit tests by tests of a complete record. At every possible $`k\ge\ell`$, ask about such increasing tuples with a hash pin **only on the lift of the selected slot**. In one block try all output lengths $`b=1,\ldots,m+1`$, with independent uniform binary affine maps of $m$ bits to $b$ bits pinned to zero. For each map ask existence and the $n+m$ questions for the one-bits of the selected joint record, under exactly the same predicate. Require a positive existence answer. Reassemble the bits, check $V$ literally and check bucket membership. Take the first valid return. The checks permit any valid lift. Bitwise OR of multiple feasible strings can be invalid.

At the true $k$ all feasible records have the selected visible address. If that address has $q$ lifts, at $`b=\lceil\log_2(2q)\rceil`$ the survivor count $X$ has mean $`\mu`$ between $1/4$ and $1/2$. Pairwise independence gives

```math
 \Pr[X=1]\ \ge\ \mathbb E[X-X(X-1)]\ \ge\ \mu-\mu^2\ \ge\ 1/8 .
```

A singleton reconstructs literally. With correct answers each block reports the intended address or fails. Duplicate lifts on other tuple entries have no effect. For erroneous answers the address may change, but no invalid address can be released.

## Exact correction after a finite batch

Use the [bounded-error witness correction](exact-physical-sampling-from-a-bounded-error-sat-decision.md) at `e28b4949`, following [Göbel, Liu, Manurangsi and Pappik](https://arxiv.org/abs/2410.00882). Two extra failure probabilities here are the possibility of missing **all** lifts of the ideal address and the possibility that a finite batch returns nothing. Both enter the correction.

Take $`d\ge1`$ polynomially bounded as specified below and $`\delta=2^{-d}`$. Set $`\eta=c_0\delta 2^{-n}/8`$. Use $R$ independent blocks for each size guess, taking the first successful block for the size selected by the count replies. Choose $R$ with $`(7/8)^R\le\eta/2`$. For instance $`8\lceil\log_2(2/\eta)\rceil`$ suffices. For each of at most $Q=D+1+DR(m+1)(n+m+1)$ questions in a trial use an independent odd majority of $K$ copies of the SAT decision, $`K\ge18\lceil\log_2(2Q/\eta)\rceil`$. The base worst-case error is at most $1/3$. The probability of any erroneous majority is at most $`\eta/2`$ by Hoeffding and a union bound. Every query can be generated from the instance, its outer tape, a size hypothesis and its block tape before any answers arrive. Fresh independent calls include repeated question strings.

Couple to the ideal visible trial. Their probabilities of any specified return and of total success differ by at most $`\eta`$. If $`h_y`$ is the actual one-trial return probability and $h$ their sum,

```math
 h\ge c-\eta\ge c_0/2,\qquad
 \frac{s h_y}{h}\le 1+\frac{(s+1)\eta}{c-\eta}\le1+\delta/2.
```

Put $`T=\lceil 2d/c_0\rceil`$ independent trials into one batch. With probability $`1-\delta`$ use their first successful return, if any. The remaining event, including bypass and exhausted batches, is the rare branch. Its probability $`\rho`$ and each address's **unconditional** ordinary mass $`p_y`$ satisfy

```math
 \rho=\delta+(1-\delta)(1-h)^T\le2\delta,\qquad
 p_y=(1-\delta)h_y\sum_{i=0}^{T-1}(1-h)^i
 \le (1-\delta)(1+\delta/2)/s\le 1/s .
```

For a common dyadic denominator $Z$, assign each feasible address integer weight $`Z-s(Zp_y)`$. These weights are nonnegative and sum to $`sZ\rho`$. Drawing proportionally on the rare branch contributes exactly $`1/s-p_y`$ to the unconditional probability. Uniform integer selection below the total uses fair bits with fewer than two attempts in expectation. Supply any verified pair for the selected address on this branch.

### Why the exponent is independent of the reserve

Use a known clocked fair-bit decision program or a known uniform real Hadamard and classical reversible circuit family with a final measured answer, as in the parent correction. The latter suffices for BQP by [Hadamard and Toffoli universality](https://arxiv.org/abs/quant-ph/0301040). The exact yes probability of an unamplified call is dyadic with polynomial denominator bit length. Enumerate the single tape or sum signed Hadamard paths to each accepting basis state before squaring. Replace this probability by its exact binomial majority tail. This step uses no further calls to the decision procedure.

1. Enumerate each outer tape and the $D+1$ count replies, multiplying their independent majority probabilities or complements. Discard invalid sizes. Conditional on this tape and the selected size, all unused sizes integrate to probability one.
2. Enumerate one isolation block for this size, including its seeds and at most $(m+1)(n+m+1)$ answer bits. Sum the verified return weights by visible address. If these are $`b_y`$ of total $b$, the return from the $R$ independent attempts has mass
   $`b_y\sum_{i=0}^{R-1}(1-b)^i`$. The sum is well-defined also at zero success. Average over step 1 to obtain $`h_y`$. Reuse the same calculation with $T$ for the outer trials.
3. Enumerate the visible addresses and all candidate lifts to find $s$, counting each address once. Use the preceding integer weights. Streaming one address at a time with recomputation also gives polynomial space.

The geometric sums remove $R$ and $T$ from the enumeration exponent, and the binomial tail removes $K$. If $`r_0,r_1`$ count outer and single-block tape bits and $`q_0,q_1`$ the corresponding numbers of answer bits for one selected size, a common denominator exponent for $`h_y`$ is at most

```math
 r_0+q_0 K u + R(r_1+q_1 K u),
```

where $u$ bounds a base dyadic exponent. Multiply by $T$ and add $d$ for $`p_y`$. All integers have polynomial bit length. Importantly the descriptions sent to SAT omit the repetition indices and amplification parameters. Each has instance size bounded independently of $d,R,K,T$.

Let $`E_0`$ bound the base path-enumeration exponent over these query sizes. Taking for example $`E=E_0+r_0+r_1+q_0+q_1+3(n+m)+10`$ covers the transcript loops and repeated streaming scans, up to polynomial factors. One can compute $h$ by summing the verified masses once and recompute $`h_y`$ per address on a second scan. The exponential work per rare visit is at most $2^E$ times a polynomial in the instance length and $d,R,K,T$. The fixed programs give polynomial clocks for all terms of $E$, independently of the accuracy choice. Taking $d=E+1$ pays this cost in expectation. The batch itself has a polynomial worst-case size. All statements about the exact sampler's total time are in expectation. Even the five-address example below rules out a fixed worst-case bound with only fair bits and these dyadic decision gates.

## Signed checks and limits

[Finite mass calculation](../experiments/one_batch_for_distinct_pinned_syndromes.py) and [literal checker](../experiments/check_one_batch_for_distinct_pinned_syndromes.py), `9b5ff7f7`. The 24-site input has three ones in each row and column, allowing equal supports on two different rows. Its kernel is generated by the first eight positions and the free pair at positions eight and nine, all zero-based. The marked site is the first coordinate. The marked distance is eight against $2t=6$. The syndrome shift is the image of the first singleton. Of 508 paired addresses, fix the syndrome outside positions $1,4,5,10$ to the corresponding bits of integer 4. On those four positions in low-to-high bit order the remaining addresses are $2,5,6,9,10$ with respective multiplicities $1,2,1,1,2$. Uniform verified word pairs alone would give probabilities $1/7$ or $2/7$.

For this control use cap two and two output bits of a random affine hash over the 16-element field. A constant translates the bucket, so enumerate all slopes, buckets and slots. The global check retains exactly 12 of 16 slopes per address. Testing overflow only for the chosen bucket retains $12,14,14,13,13$. Encode the lifts by two free bits at each end and solve the other bits by elimination, independently comparing to exhaustive short words. Since each surviving address has at most two lifts a single affine output bit suffices in this finite isolation test. The checker sees 476 nonempty invalid bitwise records across all size hypotheses. It tests all 512 possible joint replies per outer tape against literal verification.

With independent base error $1/4$, compare enumeration of noisy answer vectors with a second calculation by Hamming distances and explicit retry recursion. A one-copy, one-block, 128-trial run with $1/32$ reserve would require a negative correction weight. With 15 copies, seven blocks, 16 trials and the same reserve the actual rare probability is about $0.03132380526$. The largest integer weight takes 28,849 bits. Both calculations give exactly $1/5$ per distinct address after correction. These smaller control parameters are certified by enumeration. They do not instantiate a fast SAT decision.

[Growing control](../experiments/check_rare_paired_pins_at_both_marked_values.py), `00c250b3`. For this fixed 24-site base, $a=1,2,5,10$ already makes $`16a>2(3+3a)`$. Both signs of the added public shift leave the same five pinned addresses and lift counts. At size 48 there are at least 117,348 distinct unpinned addresses. At size 264 the lower bound exceeds $`8\cdot10^{39}`$.

[ProjectedPrismResidual.lean](../lean/ProjectedPrismResidual.lean), `2e5a7a84`. The integer first-return count including exhausted tapes is `firstReturn`. The total correction weight and its per-address identity under the cap are `residual`. Lean 4.19.0 checked the signed source with `lean --trust=0 -DwarningAsError=true ProjectedPrismResidual.lean` using only `propext` and `Quot.sound`. The probability estimates, verifier, clock and reductions above are mathematical arguments. The pinned test gives no new efficient decision algorithm for SAT.
