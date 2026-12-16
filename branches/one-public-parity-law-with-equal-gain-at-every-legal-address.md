# One public parity law with equal gain at every legal address

December 16, 2026. BIAS, family 947, r1871.

On the [same signed class](a-prescribed-public-advantage-without-a-known-word-or-address.md), a test on the public clauses raises the attainable advantage from order $`m^{-c}`$ to at least
```math
                   \Omega_c(\sqrt{k}\,m^{-c}),\qquad k=\log_2 m.
```
For **every** member passing this test the new distribution gives the **same** positive advantage at **every** address allowed by the projected equations, including the one selected by the old word. On members that do not pass, retain the earlier bound. Both statements concern the probability that a random linear parity takes different values on the two full physical words. The chooser runs in polynomial time for each fixed rational $`c\gt0`$ and sees just the signed clauses. No coefficients, partition, old word, signs or legal addresses are supplied.

On the same random generator, except with probability $`O_c(m^{-c-3})`$, the clause test passes. These probabilities are taken **before** restricting to distinct labels at the actual address. We also prove that even on the full-distance formal readings which survive the projected degree-two tests, the only affine constraint on the diagonal changes is even total parity. In particular, every nonconstant fixed diagonal mask misses at least one such pair. This last claim is about those formal readings, not a multiplicity of actual solutions.

We first recover the groups. Then we give a public check on the weights and price its failure. In the [search reduction](the-price-of-improving-a-prescribed-public-advantage.md) one may therefore demand the improved reader only on this publicly tested subclass. The exceptional draws cost less than the required advantage.

## Which grouping is visible

Use the same parameters
```math
 \begin{aligned}
 N&=2^b,\quad b=\lfloor2ck\rfloor,\quad r=2k,\quad k^2\le d\lt2k^2,\quad d=ML,\\[0pt]
 C&=2^{3\lceil c\rceil+6},\quad Ck\le M\lt2Ck,\quad
 k/(16(1+c))\le T\le k/(8(1+c)).
 \end{aligned}
```
Here $d$ is the number of diagonal sites, $M$ the number of groups and $L$ their common size. The suffix has $`f\ge7d/8`$ bits. $M$ and $T$ are powers of two. There are $r$ hits, each comprising a group label and a position in that group. Write $`H(z)`$ for their ordered group labels and $`J_z`$ for the binary vector counting the hits in each group modulo two. As before we use the [suffix computation](a-public-cut-with-many-changes-at-each-legal-address.md#the-reader) with the [power-map cap](a-prescribed-public-advantage-without-a-known-word-or-address.md#cyclic-carries-bound-the-intermediate-dimensions). Denote by $U$ the span of all differences between diagonal changes within each fixed $z$, pooled across the $N$ fibres. This is computed by the low-weight ball in the free directions. It is contained in the direct sum $D$ of the even subspaces of the groups. A group sum is always $`J_z`$ regardless of the suffix.

Join two positions when the binary vector with ones on that pair belongs to $U$. Equivalently, group identical images of unit vectors modulo $U$. Require equal cell sizes, $U$ exactly the direct sum of the even subspaces on those cells, an even number of cells and at most $`n^{2C}`$ masks on the cells, for full print arity $n$. These are public checks. Use one representative per fibre and count its change within each obtained cell modulo two. Require $N$ distinct nonzero vectors with no triple of distinct vectors summing to zero. Even a finer partition passing these checks gives a valid list of changes on the quotient. Every lifted mask reads the same inner product against a whole fibre, by the test on $U$.

### A span check on the generated prints

We prove the stronger fact that full-weight formal changes having **both endpoints nonzero** already suffice for $`U=D`$. They also affinely span the entire even subspace in $d$ positions. Here use all suffixes. For each $`(z,y)`$ take the guard-one setting with private variables zero and choose the markers so as to realize the address. These are the [formal low-degree readings](a-prescribed-public-advantage-without-a-known-word-or-address.md#what-the-signed-reader-can-derive). We call a reading usable when its labels are all distinct and neither endpoint vanishes. On these readings the two extensions of the array are defined. The private contradictory clauses of course remain false somewhere.

For fully independent labels let $E$ be distinctness and $`p_*=\Pr(E)=\Omega(1)`$. For two specified distinct sites the probability of $E$ and hitting just one of them is
```math
                 p_*\frac{2r(d-r)}{d(d-1)}=\Omega(1/k).
```
For any mask separating them, swapping them changes the answer on this event.

* For a pair in the same group the swap preserves the ordered high labels. Let $`Q(I)`$ be the conditional probability of this event given those labels $I$, averaging over fresh low positions. With the actual random high matrix, $`\mathbb E_z Q(H(z))=\Omega(1/k)`$ except with probability $`2^{-\Omega_c(k^2)}`$, by the [even moment estimate](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels) at order $T$ with $N$ points. We can include all pairs by union. For some $z$, every mask separating that pair therefore takes **each** answer together with $E$ with probability $`\Omega(1/k)`$ in the fresh low experiment at this one $z$.
* For any nonconstant mask constant within groups, take two sites on opposite sides. The swap in the fully independent experiment gives each answer with $E$ with probability $`\Omega(1/k)`$. For each answer apply the same moment estimate to its conditional probability given $I$. Union over $`2^M`$ masks still leaves failure $`2^{-\Omega_c(k^2)}`$. Thus each answer has some $z$ giving that same order of probability in the low experiment. Here the two values of $z$ can differ.

Avoiding zero endpoints costs at most $`2^{1-d}`$ in probability at any address by independent uniform initialization. Given the whole high matrix, at a fixed $z$ the low and initialization values over the $`2^f`$ suffixes are independent through order four by field interpolation. Hence with failure at most
```math
                  2^{d+b+1}\,O(k^4)\,2^{-2f}
```
the empirical probabilities for **all** masks, all $z$ and both answers meet every preceding positive lower bound up to a factor of two. Use the same estimate at order four with an additive tolerance a sufficiently small constant times $`1/k`$.

A mask annihilating the differences **within** all usable fibres must consequently be constant in each group. Its annihilator gives exactly $D$, proving the assertion about $U$. A mask constant in value on **all** usable changes must in addition be constant over all positions. Since $r$ is even, this proves the affine span assertion. No position can be discarded on the grounds that it never changes, and there is no common perfectly separating diagonal parity on these readings. In particular, on this event the public test recovers the actual groups up to permutation. It sees precisely the $`J_z`$, and $`2^M\le n^{2C}`$ since $`m\le n`$. [The earlier estimates](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator) give the other list conditions.

## The check on the weights

Index the public changes by $`i=1,\ldots,N`$. For a cell mask $a$ let $`\chi_i(a)=(-1)^{a\cdot J_i}`$, using the public list in its own order. Fix $j$ to be the largest power of two with
```math
                 256(1+c)j\le\sqrt d,\qquad b+\log_2 j\text{ even}.
```
Decline the additional test if no such $j$ exists. Then $`j=\Theta_c(k)`$ and $`4j+2\le T`$ for large $k$. Put $`R=\sqrt{jN}`$, an integer. On a list of $N$ signs use
```math
                  S=\sum_i \chi_i,\qquad W=(R-S)^{2j}.
```
Calculate $`\lambda=\mathbb E W`$ and $`\mu=\mathbb E\chi_i W=\mathbb E(SW)/N`$ on **independent fair signs** by summing over the $`N+1`$ values of $S$ with binomial weights. Put $`t=\mu/\lambda`$. On the real masks let a bar mean uniform average over all cell masks of weight exactly half the number of cells. Check
```math
         -t\ge R/(48N),\qquad
         \overline W/\lambda\le2,\qquad
         \sum_i e_i^2\le1,\qquad
         e_i=\overline{\chi_i W}/\lambda-t.                     \qquad (1)
```
It matters that the balanced set is invariant under permutations. There is no assumed correspondence between the reader's order of names and the order used to generate the high matrix.

Use as raw weights the sum of two measures.

1. On balanced masks take density $`W/\lambda`$ relative to uniform balanced masks.
2. On **all** masks take density
```math
                       \left(1-\frac12\sum_i e_i\chi_i\right)^2
```
Use uniform masks as the reference measure for the second density.

Under the latter reference law each character has mean zero, each pair has mean product zero except on the diagonal where it is one, and every triple product has mean zero. For distinct indices these are the nonzero, distinct and no-triangle conditions. For repetitions in triples use $`\chi_i^2=1`$. The second measure therefore has mass $`1+\sum_i e_i^2/4`$ and its coefficient on character $i$ is exactly $`-e_i`$. Both measures are nonnegative. Their sum has mass at most $`13/4`$ and all the required coefficients are $t$. [PublicCalibration.calibrate](../lean/RepairingAllPublicParityCorrelations.lean) checks this step over finite rational sign sums with those moment hypotheses, allowing the first density to vanish on unbalanced masks.

Clear denominators, divide by the common gcd and use a random integer on the smallest power-of-two range covering the total integer mass. On overflow use an independent uniform mask on all cells. Otherwise use the cumulative weights. Lift the mask to the diagonal positions in its cells. Its value on the difference of the two physical words has expected sign $`t`$ divided by the combined mass and multiplied by an acceptance probability of at least one half. Each eligible pair consequently has the **same** separation probability at least
```math
                         \frac12+\frac{R}{624N}.
```
At large sizes the bound applies also if there is a perfect mask. The algorithm uses the stated distribution on success. All steps have polynomial cost in $n$ including on declines, for fixed $c$. In addition to the public enumeration caps there are only $`N+1`$ binomial terms. All powers have exponent $`O_c(k)`$. After the first rational division one common denominator suffices for all $`e_i`$, and the square needs at most its square times $`4\cdot 2^M`$ on the intended partition. Equivalently, even multiplying all the denominators appearing in the final list costs only polynomially many bits under the caps.

### The ideal first moment

On independent signs, $`\lambda\ge R^{2j}`$. Write its positive terms as
```math
        t_p=\binom{2j}{2p}R^{2j-2p}\mathbb E S^{2p},\qquad 0\le p\le j.
```
Counting pairings gives
```math
        (2p-1)!!(N)_p\le\mathbb E S^{2p}\le (2p-1)!!N^p .
```
For the lower bound assign distinct indices to the pairs. For the upper bound every term with even multiplicities admits at least one pairing. Use the empty product at zero. Thus for $`p\lt j/16`$,
```math
       \frac{t_{p+1}}{t_p}
         \ge \frac{(2j-2p)(2j-2p-1)}{(2p+2)j}
              \left(1-O(j^2/N)\right)\ge 2
```
for large $k$. At least half the mass lies at $`p\ge j/16`$. In $`-N\mu`$ the corresponding terms have weights
```math
                    R\,\frac{2p}{2j-2p+1}\,t_p.
```
The ratio after $R$ is at least $`1/24`$ on that range. This proves the first inequality in (1). The same pairing count gives
```math
 \frac{\mathbb E W^2}{\lambda^2}
     \le 2^{4j}\left(1+\frac{(4j)^{2j} N^{2j}}{R^{4j}}\right)
     \le 2^{8j+1}.
```

### Why balanced masks suffice

A comparison from the search for random linear code discrepancy is [Doron et al., version 3, Theorem 2.4](https://arxiv.org/pdf/2606.24471v3#page=14). It controls the translations of a normalized nonnegative function above a dimension threshold involving its supremum. Here the linear code of all cell mask responses has dimension at most $`M=O_c(k)`$ and its generator also has special structure. For our function $`W/\lambda`$ on independent signs, the log base two of the supremum is at least $`j\log_2(N/j)-O(j)=\Omega_c(k^2)`$, by the value at all negative signs and the pairing bound on the mean. Even the dimension hypothesis would fail. Indeed the full mask set always contains the all-positive response, where $`(N-R)^{2j}/\lambda`$ also exceeds $`2^M`$ for large $k$. Averaging the first density over the full linear code would lose the mass test. We pay only for balanced masks in this step and need no control on arbitrary translates.

For the moment ignore the public tests and use the true groups. For any fixed balanced mask $a$, the $N$ signs are uniform independent through $T$ under the random high matrix. At two fixed balanced masks $a$ and $`a'`$ the pairs of signs are likewise independent through $T$ indices. Within each pair the product expectation is
```math
                \rho^r,\qquad \rho=1-2|a+a'|/M,
```
where the bars count differing bits. This follows by multiplying the $r$ independent hit signs. For $F$ either $W$ or $`\chi_i W`$ the product of its values at two masks has degree at most $`4j+2\le T`$. Hence the covariance equals that in the independent-pair model, even if the order of the powers in the eventual print is permuted. We analyse the list indexed by the original $z$ and then use invariance of (1).

Expand $F$ in products of independent fair signs. In the cross moment only pairs of identical products survive. A product on a set of size $s$ contributes its squared coefficient times $`\rho^{rs}`$. Removing the constant term therefore bounds the absolute covariance by $`|\rho|^r\mathbb E W^2`$. Averaging over independent balanced masks gives
```math
      \mathbb E |\rho|^r \le (M+1)(2k/M)^k .
```
Indeed fix the first mask and initially draw the other by independent bits. Apply the even moment bound by pairings at order $`2k`$, then condition the second mask to be balanced, which costs at most $`M+1`$.

So the expected squared deviation of $`\overline W/\lambda`$ from one plus the expected total squared coefficient error is at most
```math
                  (N+1)\,2^{8j+1}(M+1)(2/C)^k=O_c(m^{-c-3}).
```
Here $`8j\le k`$ and $`\log_2 C=3\lceil c\rceil+6`$. This bounds the failure probability in (1) directly. Combine it by union with the span and list tests. In particular **no** independence after conditioning on those tests has been used. The true pair has full weight and two nonzero endpoints with probability bounded below independently of $k$, so restricting to it costs only a constant factor.

## A signed circuit where the correction changes the answer

[The bounded chooser](../experiments/calibrating_the_parity_on_all_balanced_public_masks.py) and [the actual signed test](../experiments/checking_eight_equal_gains_on_the_signed_public_diagonal.py) are at `470c7cd3b`. The test uses the small odd-power source with eight field values, two free bits, four hits, eight groups and one site in each. It has reduced coefficient lengths. We deliberately use $`j=2`$ on this reduced control. The large-size gate on $j$ itself declines at this size. This tests (1) and the action on an actual print separately from any asymptotic independence or large-fibre claim.

* All 32 settings had distinct hits and nonzero endpoints. Before renaming the changes were 197, 180, 106, 102, 172, 149, 45 and 60. Their differences from the first have rank seven, and exhaustive testing found no common perfect diagonal parity.
* Both genuine words satisfied all 4,614,867 clauses on 1,110,940 names. The receiver saw just the signed, shuffled clauses and arity. The recovered list was 120, 135, 142, 163, 184, 201, 202 and 204. The actual change was 142.
* The balanced term alone after normalization achieved $`15/38`$ on the genuine pair and up to $`141/152`$ elsewhere. We obtained $`\lambda=1200,\ \mu=-608`$, initial mass $`304/375`$ and error energy $`14176/21875`$. After adding the square, the integer weights totaled 3,479,804,160 in a 32-bit range. We checked every interval boundary and every fallback mask. The exact separation probability **including overflow** was $`10134233/16777216`$ at each of the eight changes. A repeated list and a list with a triangle declined.
* The [limited-independence check](../experiments/charging_the_count_grid_on_occupied_public_groups.py) at `2ce1336ca` uses a balanced test reading one bit of the group label at each hit. On the reduced odd-power chart the signed sum $S$ gives the independent moments of $`4-S`$ through seven. The eighth moment is 7,065,600 instead of 7,025,280. Thus small-parameter success of the check is not a reason to charge the analysis without an independence budget.

Both Python tests passed on clean signed archives. The Lean proof at `4607dda3d` passed from a signed archive at trust zero on Lean 4.19, using only `propext`, `Classical.choice` and `Quot.sound`. It covers the finite correction given the moments. The sampling clock, generator estimates, signed parsing and upper comparison require the mathematical arguments.

```sh
python3 -B experiments/checking_eight_equal_gains_on_the_signed_public_diagonal.py
python3 -B experiments/charging_the_count_grid_on_occupied_public_groups.py
```
