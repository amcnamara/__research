# Recovering the old word from shifted address pairs

**Conditional search.** The [threshold on the actual pair](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) suffices. The [single Walsh challenge](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress) also works. Here is a weaker sufficient test. On each print the choice of inspected positions can depend on the entire print. Even if the signed difference averages to zero, a difference with unknown signs on polynomially many observable labels can suffice. A single parity query shifts **all** measured bits together. The number of addresses affects offline work, with no division of the signal by the number of addresses, steps or supports.

This does not construct a reader meeting the test. The [equal-gain reader](one-public-parity-law-with-equal-gain-at-every-legal-address.md) is not evidence for a discrepancy between matched laws.

## Check of the receiving comparison

Fix a positive rational $c$ and the [padded old source and measurement gates](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). For each sufficiently large unique old formula let $`X=(1,x)`$ have length $`v=m_0+1`$. Use $`t=b+l`$ measured positions and $`S=s+2`$ independent uniform binary affine rows per position, including the constant. In particular $`t=26k`$ for $`c=1`$ with $`m=2^k`$. Write $Q$ for the matrix of their $t$ row sums. Markers vanish on the good core. The generator knows its coins, layout and formula. It does not know $x$. The cut chooser sees only the arity and proper signed ternaries. Keep the layout including the zero-coefficient copies, the signing and the ordering fixed across changes to measurement coefficients. All reader tapes are fresh unless explicitly shared within one comparison.

Use the [two scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores), zero on failure of distinctness. The sign is positive on agreement. Take $`p_*=(d)_{2k}/d^{2k}`$. Its logarithm is $`-2k^2/d+O(1/k)`$, so one can take $`p_0=e^{-3}`$ for large $k$. On distinct draws, the other failures including bad endpoints cost $`O_c(m^{-c-3})`$ in **unconditional** probability. Grant the [simultaneous high and low comparison](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) with constant $`A_4`$. At success $`1/2+B\sqrt{k}m^{-c}`$ or better on every promised print, the subtraction gives

```math
 \mathbb E(S_{\rm syn}-S_{\rm act})
 \ \ge\ (2p_0 B-A_4)\sqrt{k}\,m^{-c}-O_{c,h}(m^{-c-3}).
```

In particular $`2p_0B\gt A_4+1`$ gives the required gap above $`m^{-c}`$ eventually. No test failures are resampled. The uniform synthetic bound allows any reservation fixed for each support before the late coins. A mixture of such plans works by averaging their bounds. In particular choose, for each possible support, one eligible reservation uniformly and independently in a conceptual table before the experiment. Only the marginal at the returned support matters. No such table needs to be built.

For the brief's separately **computable** score $`g(Q,D,z)\in[-1,1]`$, let $D$ include the individual shares and other data. For a nonzero mask $u$ condition on $`u^\top Q=P`$ by drawing all but one share in a row with mask bit one and solving for it. Use this completed print in $g$. With independent uniform $P$, this restores the full generator independently of $u$. Write $`\chi_X(P)=(-1)^{P\cdot X}`$. With $Z$ independent uniform, averaging $`\chi_X(P)(-1)^{u\cdot Z}g(Q,D,Z)`$ over all nonzero $u$ gives in expectation

```math
 \frac{\mathbb E[(2^t {\bf1}_{Z=QX}-1)g(Q,D,Z)]}{2^t-1}
 = \frac{\mathbb E[g(Q,D,QX)-g(Q,D,Z)]}{2^t-1}.
```

A fair reply at the zero mask and uniform unrestricted $u$ replace the denominator by $`2^t`$. The correlations also work directly with bounded rational scores. The caller must still handle hidden coordinates when the reported cut uses a correction.

## Put the same unknown bit into every shifted row

Freeze independent base rows $`R_{ij}`$ for $`1\le i\le t`$, $`1\le j\le S`$, a uniform $t$-bit difference $a$, other generator data and reserved slots $`s_i`$. For fixed correction size $h$, let $N$ be the first power of two at least $`\max(1,2h)`$. Eventually $`S\ge N`$. Choose the slots independently uniformly in the first $N$. Even one common choice for all rows works. Guess the **base** address $`y_i=\sum_j R_{ij}\cdot X`$ once across all queries. There are $`2^t=m^{O_c(1)}`$ guesses.

On a query $P$ recompile the full print, changing only the indicated coefficients and their prescribed uses:

```math
                 R'_{ij}=R_{ij}+{\bf1}_{j=s_i}a_i P.
```

Call the actual chooser. Let $J$ denote its ordered correction support. Count a private chain as touched by a selected internal name, answer or copy. Eligibility means no reserved chain is touched. The conditional probability $`\pi_J`$ of eligibility given the resulting print, $P$, $a$ and the chooser's tape is obtained by simple counting. In fact translation preserves the whole uniform share table for every fixed $P$, $a$ and reservation. The slots are still independent of the actual print and tape. In the independent case multiply the fractions of available slots. With a common slot exclude the union of forbidden indices. Either way $`\pi_J\ge 1-h/N\ge 1/2`$, counting at most one chain per tapped coordinate.

On ineligibility return zero. Otherwise form two scores $`S_0,S_1`$, using $`y+ba`$ for $`b\in\{0,1\}`$. For each $J$ keep all $`2^h`$ candidate readings for its early unknown bits, padding unused entries. The true index within this vector is fixed across all $P$ returning $J$ on eligible calls.

* Untouched measurement prefixes, their copies and selected old bits have fixed base values. Pins and markers are known. A selected partial XOR of answers uses its guessed **base** value plus $`a_i b`$ if the reserved answer has entered it. Undo any printed polarity as appropriate.
* A trial aggregate determines the odd powers, products, redundant checks, raw address chains and both late readings. This uses the restriction that the raw address chains on all source names have coefficients only on powers and suffix. Unmeasured suffix bits vanish. All common terms in the dense parity cancel. The chooser can still read every coefficient of the changed input.

At the true guesses set $`W=(S_0-S_1)/(4\pi_J)`$ on eligible calls. It is bounded by one. Multiplication by $`\chi_X(P)`$ puts the actual score first. The other trial toggles the reserved answers by $a$, **only in the evaluation**. Conditional on the actual print and the chosen cut, $a$ is still uniform and independent of the slots. The other answers are therefore fresh uniform replacements. The full calculation gives

```math
     \mathbb E\,\chi_X(P)W=\tfrac14\mathbb E(S_{\rm act}-S_{\rm syn}). \qquad (1)
```

The independent table argument above identifies exactly this synthetic law. In the fully computable case use $`(g(Q,D,y)-g(Q,D,y+a))/2`$ without reservations, giving half the signed gap. For either construction a fixed independent law of $a$ instead gives the comparison to its own translated experiment. Selecting $a$ after seeing the changed print needs a new distribution argument.

## Opposite signals on observable labels

Here is a sufficient condition even if (1) vanishes. A query at a fixed freeze and fixed base guess returns **one** observable label $`j\in[K]`$ and a vector $`W\in[-1,1]^R`$. Allow polynomial $K,R$ and fresh coins. Use $`j=J`$ and $`R=2^h`$ above, with the vector zero on a miss. For the true base guess write

```math
 b_j=\mathbb E_{P,\rm coins}\big[\chi_X(P){\bf1}_{\rm label=j}W\big],
 \qquad \lambda=\sum_j\|b_j\|_\infty\le1. \qquad (2)
```

Suppose on every sufficiently large unique old source
$`\mathbb E_{\rm freeze}\lambda\ge\gamma`$ for a known inverse polynomial $`0\lt\gamma\le1`$. The true entries can depend on the label and freeze, with arbitrary signs. No list of their simultaneous assignments is needed. Equation (1) suffices by the triangle inequality. In the computable case one can also compare distributions on polynomially many values by reporting the value at a random endpoint as label with the sign of the endpoint as scalar. This represents half the difference of the two one-hot vectors in expectation. In particular total variation on such observations suffices. Reporting the entire print as a label can cost exponentially much.

A basic proof is to take each label and entry separately, retaining zero on mismatch. On a freeze with $`\lambda\ge\eta`$ some scalar has absolute correlation at least $`\eta/K`$. The [subset-sum decoder](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4) of Goldreich and Levin uses pairwise independent nonempty sums of uniform generating rows. Try both signs and all signs of $X$ against the generators. Adding each unit vector to all sums and taking a signed vote recovers each coordinate with error at most $`K^2/(M\eta^2)`$ on $M$ such sums, by the variance bound. Taking $`M\ge4vK^2/\eta^2`$ suffices, with only $`M+1`$ generator sign choices when $`M+1`$ is a power of two. At $`\eta=\gamma/2`$ a fraction at least $`\gamma/2`$ of freezes qualify.

An absolute value **after averaging the challenge rows at fixed label and freeze** matters here. For a fixed balanced character of the proposed address alone, the two trial scores on a freeze can differ by two. The difference is constant in $P$, and (2) with a single label is zero since $`X\ne0`$. The caller cannot label by the unknown bit.

## A shared batch for the whole word

For the actual corrected comparison the number of full chooser calls for constant success on a good core can be reduced to

```math
 O\left(\log(2v)\log(2K)
 \left[\frac{vR}{\gamma^2}+\frac{R\sqrt{vK}}{\gamma^2}
       +\left(\frac{vR^2 K^2}{\gamma^4}\right)^{1/3}\right]\right). \qquad (3)
```

Here the same call is reusable across all guesses of the base address, since the chooser gets only the actual print. If a procedure itself requires the proposed address, pay its polynomial multiplicity. This counts queries separately from polynomial postprocessing.

The obstacle is opposite signs on rarely repeated labels. The comparison with two-sample closeness testing changed the choice of pilot and the two sample sizes. [Diakonikolas and Kane, version 2, Definition 2.4, Fact 2.5 and Lemma 2.6](https://arxiv.org/pdf/1601.05557v2#page=7) split a distribution using counts, bounding its squared norm with a Poisson sample. [Canonne and Singh, ALT 2026, Algorithm 1, page 9](https://raw.githubusercontent.com/mlresearch/v313/main/assets/canonne26a/canonne26a.pdf#page=9) use expansion for unequal sample budgets. Here we weight collisions deterministically after a fixed-length pilot. A longer first batch serves every coordinate. The two samples carry unknown parity signs and the decoded word must be verified. The following estimates need only pairwise independence within each of the two batches.

Fix $`\lambda\ge\eta`$. Make $H$ independent pilot queries to uniform rows and put $`d_j=1+\#\{\text{pilot labels equal to }j\}`$. Use the vector $`Z=\chi_X(P)e_j\otimes W/\sqrt{d_j}`$ for analysis. With $`u=\mathbb E Z`$ and label probabilities $`p_j`$, Cauchy gives

```math
 \mu=\|u\|_2^2=\sum_j\|b_j\|_2^2/d_j\ge\eta^2/(K+H).
```

With probability at least $`0.98`$ over the pilot,

```math
 \sum_j p_j^2/d_j\le100/H,\qquad
 \max_j p_j/d_j\le 16\ln(100K)/H.
```

Indeed $`\mathbb E[1/d_j]=(1-(1-p_j)^{H+1})/((H+1)p_j)`$ for $`p_j\gt0`$ by binomial expansion, giving the first by Markov. For the second, counts with $`Hp_j\ge16\ln(100K)`$ fall below half their mean with probability at most $`\exp(-Hp_j/8)`$ each. All smaller probabilities satisfy the bound automatically.

For this pilot the covariance $C$ of $Z$ is dominated by the block diagonal second moment whose blocks have trace at most $`Rp_j/d_j`$. Thus

```math
 \|C\|_{\rm op}\le16R\ln(100K)/H,\qquad
 {\rm tr}(C^2)\le100R^2/H .
```

Take independent batches of $L$ and $B$ nonempty subset sums as above. Use the first at the sums themselves and the second at sums translated by a challenge $z$. Guess the generator signs for both sets, using the **same guesses for every** $z$. With the correct guesses the first mean $A$ estimates $u$, and the second mean $`D(z)`$ estimates $`\chi_X(z)u`$. Their covariances for each fixed $z$ are $`C/L`$ and $`C/B`$. The means are independent of each other conditional on the pilot, before fixing the batches. Expanding their inner product gives

```math
 \begin{aligned}
 \mathbb E \langle A,D(z)\rangle &= \chi_X(z)\mu,\\[0pt]
 {\rm Var}\,\langle A,D(z)\rangle
 &\le \mu\|C\|_{\rm op}(1/L+1/B)+{\rm tr}(C^2)/(LB).
 \end{aligned}
```

Put $`T=RK/\eta^2`$. Choose $`H=\min(K,\lceil(v T^2)^{1/3}\rceil)`$ and take $L,B$ at least a large absolute constant times, respectively,

```math
 T\left(\frac{\ln(100K)}H+\sqrt{\frac vH}\right),\qquad
 T\left(\frac{\ln(100K)}H+\frac1{\sqrt{vH}}\right).
```

Round upwards to the first permissible batch sizes. Since $`K+H\le2K`$, Chebyshev makes the sign error at most $`1/1000`$ for each fixed $z$. A constant $`10^6`$ suffices. All sizes may be computed by upward dyadic approximations, including a bit-length bound for the logarithm.

Freeze both sets of generators and the first batch replies. By Markov, except with probability $`1/50`$, the error averaged over uniform $z$ and fresh second-batch tapes is at most $`1/20`$. To read coordinate $i$, multiply the two predicted signs at $z$ and $`z+e_i`$. On these good choices the product is correct with probability at least $`9/10`$ by a union bound. For each coordinate use independent $z$ and fresh tapes for $`O(\log(2v))`$ repetitions. An odd majority with a sufficiently large constant recovers all coordinates with probability at least $`0.9`$ by a binomial tail and a union bound. Independence here is conditional on the fixed generators and first replies. The guesses tried offline include the correct one.

The call count for one freeze is $`H+L+O(v\log(2v)B)`$. For $`H=K`$ the pilot cost is bounded by a constant times $`(vT^2)^{1/3}`$. Otherwise $`v\le T`$ and $`vT/H\le (vT^2)^{1/3}`$. These give (3) with $`\eta`$ in place of $`\gamma`$. If $`\lambda`$ varies, for dyadic levels $`\eta`$ from one down to the first at or below $`\gamma/4`$ take $`\lceil C_0\eta/\gamma\rceil`$ independent trials each. For $`\lambda\ge\gamma/2`$ the largest level at most $`\lambda`$ is greater than $`\lambda/2`$. Hence $`\sum_\eta\eta\Pr(\lambda\ge\eta)\ge\gamma/4`$. Independence across trials gives high constant success for a fixed large $`C_0`$. Both powers of reciprocal $`\eta`$ in (3) exceed one, so summing the geometric costs gives (3) as stated.

## Uniform search and rejection

The full calculation is on binary strings. Use one declared uniform polynomial clock for the chooser on every input, including timeouts and malformed answers. The conversion of a [whole-cube evaluator](two-public-words-with-a-local-correction-to-the-cut.md#the-operation-that-would-suffice) reads the algebraic normal form through degree $`\max(1,h)`$ on a common tape. Pay every evaluation on dummy assignments. Absorb all linear terms into the parity and discard the output if the remaining support is too large. A promise only on two inputs would not justify this. On a bad print the same bounded conversion still returns a cut of the required form.

For the true guesses all sign votes above use exact rational arithmetic. Only equal labels contribute to the inner product, with factor $`1/d_j`$. No square root is evaluated. The denominators from eligibility and all other scores have polynomial bit length, as do sums of polynomially many such terms. Alternatively use polynomial precision making the pointwise error in each component smaller than $`\gamma/(4K)`$, and halve the lower bound used in the decoder. With a fixed tape bound even failed trials pay for their random bits. Use at most $`2^t(L+1)(B+1)`$ choices per batch pair for the base guesses and generator signs, and evaluate all the $R$ entries at each reported label. There is no exponential function of $K$ in the clock. The parameters $`K,R,1/\gamma`$ have fixed polynomial bounds. For the threshold above take $`\gamma=m^{-\lceil c\rceil}/4`$ and fixed $h$. The proof allows a fixed sufficiently large minimum size for the parameters and exhaustive search below it.

As in the [bounded core construction](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#the-cost-on-an-actual-two-word-input), draw one core before the trials for each old source. The 24 signed partitions use independent $`4\lceil\log_2 m\rceil`$-bit keys per element, declining on a tie. With probability $`1-o(1)`$ the core is good. The bound used here holds for each such core. An uncontrolled core can lose this search attempt, never certify an invalid word.

For a formula on $n$ input bits use [Valiant and Vazirani isolation](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=4), trying all widths one through $`n+1`$. Among $D$ satisfying inputs, a width with $`D/2^w\in[1/4,1/2]`$ exists if $`D\ge1`$. Pairwise independence of a uniform affine hash gives singleton probability at least $`(D/2^w)(1-D/2^w)`$ by subtracting the ordered double hits from the first moment. Encode the hash and original verification by complete gate definitions with unique extension. One can pad clauses of length below three by taking all polarities on enough other distinct variables, pinning any new padding variables. Pad to the first sufficient $`m_0=\lfloor2^k/k^3\rfloor`$ with pinned names. This grows polynomially and gives a proper unique old formula on a successful isolation. Try every decoded word, checking its leading constant, the entire old formula and the original assignment. A false instance is always rejected. Constant repetition raises the success probability on every true instance above one half, under (2). This yields $`\mathrm{NP}=\mathrm{RP}`$ under that hypothesis. No derandomization is used.

## Finite controls

[Shift and decoder replay](../experiments/recovering_a_parity_from_shifted_address_pairs.py) at `278f20654` uses a short two-row XOR model and a toy array. Its chooser can change the taps on every call. It checks the Walsh numerator print by print and both actual and translated signed scores on 24,608 eligible shift paths. The paid difference is $`13/2048`$. Dropping the weights changes 255 of 512 print and tape tests, giving $`55/4096`$. Treating the tapped partial XOR as fixed changes 111, giving $`17/4096`$.

The second control supplies opposite hidden label signs with $`\lambda=3/4`$ and zero scalar correlation. It uses 127 anchor and 31 moving rows, 4,165 total calls, 4,096 offline guesses and a proper pinned source. The true generator signs recover 7301. Inserting the forbidden triple for that assignment leaves the verified list empty. These are arithmetic and decoder controls. The score premise on the actual unbounded family remains open.

```sh
python3 -B experiments/recovering_a_parity_from_shifted_address_pairs.py
```
