# Coherent collision testing at the original herald rate

[Forward access to a common positive rejection](forward-cubic-attempts-with-a-common-positive-rejection.md) tests the inverse premise on the original tape with no additional registers in the oracle.

The [public cubic test](detecting-cubic-information-cost-from-visible-collisions.md) used independent runs. Here one can apply the unitary $A$ preparing an entire attempt and its inverse. This includes the herald bit, output, failure branch and all private work. There is no oracle for a state already conditioned on success.

Write $p$ for success probability, and $C$ for the chance that two independent **successful** labels have inputs on a common exceptional line. Use the [public rank comparison](detecting-cubic-information-cost-from-visible-collisions.md#public-data-and-the-test-statistic) on the same promised quadratic chart. Take integer $`k\ge8`$ and a rate parameter $`0\lt p_0\le1`$. There is a bounded test with the following guarantees.

* If $`p\ge p_0`$ and $`C\le 2^{-24}/k`$, it reports spread with probability above $`0.95`$.
* If $`p\le p_0/128`$ or $`C\ge1/k`$, the report probability is below $`0.07`$. At zero success use only the first condition.

It costs $`O(k^{1/3}/\sqrt{p_0})`$ calls including inverse calls. This order is necessary in the worst case on the same graph for sufficiently large field width, already with known $`p=p_0`$. This is a query comparison. Efficient access to the whole attempt is an additional assumption.

## Prior comparison

[Random Grover counts](https://arxiv.org/pdf/quant-ph/9605034#page=3), Lemma 2, give the amplification formula. [Magniez, Nayak, Roland and Santha, Theorem 3](https://arxiv.org/pdf/quant-ph/0608026v4#page=5) give the reversible-chain search comparison for a marked set empty or of mass at least a specified bound. Here **both** sources can have marked pairs. [Xiong, November 2026 preprint, Theorem 1](https://arxiv.org/pdf/2611.25964v1#page=2) gives the integer Rényi comparison, including order two with soft cubic-root dependence on alphabet size at constant accuracy. With visible line indices and purified success samples one can hash each projection to $`O(k)`$ bins. Independent pairwise hashing adds at most inverse bin count in expected collision mass. Markov's inequality and constant relative estimates suffice at this contrast since one of the three collision masses is at least $`C/3`$ and each is at most $C$. The proof below uses the public relation without recovering the indices and charges the rejected work at every step. It does not depend on the entropy preprint.

## Amplification with the original work retained

Choose $L$ the smallest power of two at least $`1/\sqrt{p_0}`$. Prepare a uniform clock $`j=0,\ldots,L-1`$, apply $A$ to a blank, then $j$ Grover steps, reflecting about the good flag and the prepared state. Keep the clock. For $`\theta=\arcsin\sqrt p`$ the success rate of the new state $`\psi`$ is

```math
 s=L^{-1}\sum_{j=0}^{L-1}\sin^2((2j+1)\theta)
   =\tfrac12-\frac{\sin(4L\theta)}{4L\sin(2\theta)}.
```

Use the sum at endpoints. Its conditional output law is unchanged. If $`p_0\le p\le1/2`$, then $`\sin(2\theta)\ge\sqrt{2p_0}`$, giving $`s\ge1/4`$. For $`p\ge1/2`$, write $`h=\pi/2-\theta`$. When $`h\le\pi/(4L)`$ the correction to $`1/2`$ is nonnegative. Otherwise $`\sin(2h)\ge4h/\pi\ge1/L`$, again enough. Always $`s\le4L^2p\le16p/p_0`$.

Perform $`1024`$ fresh amplified tests. Continue if at least $`192`$ heralds occur. By Hoeffding, if $`s\ge1/4`$ the probability of stopping, or if $`s\le1/8`$ the probability of continuing, is at most $`e^{-8}`$. In particular the low-rate case is covered. No estimated rate is used to tune a unitary.

## The product test

Use $`r=\lceil k^{1/3}\rceil`$ fresh copies of $`\psi`$. Put $`\phi=\psi^{\otimes r}`$. Let $M$ mark the existence of two successful, close slots and write $`\mu=\|M\phi\|^2`$. The observed relation may even count identical labels from different attempts.

For $`s\ge1/8`$ and $`C\ge1/k`$, some one projection has successful collision mass $`c\ge1/(192k)`$ including the probability of both heralds. In this projection let $Z$ count successful colliding pairs and $`a=\binom r2 c`$. Disjoint pairs are independent. A shared-slot pair of edges has probability at most $`c^{3/2}`$ by the third power sum of the subprobabilities. Thus

```math
 \mathbb E Z^2\le a+a^2+r^3c^{3/2}\le5a(1+a),\qquad
 \mu\ge\Pr(Z\gt0)\ge\frac{a}{5(1+a)}\ge\frac{1}{4096r}.
```

Here $`a\ge r^2 c/4\ge1/(768r)`$. In the spread case, $`\mu\le\binom r2 C\le 2^{-22}/r`$ since $`r^3\le8k`$.

Add a uniform slot register $`|+\rangle`$. Use projections

```math
 P=|+\rangle\langle+|\otimes(1-M),\qquad
 B=\sum_{i=1}^r |i\rangle\langle i|\otimes B_i,\qquad
 B_i=(|\psi\rangle\langle\psi|)_i\otimes I_{\mathrm{others}} .
```

Project initially with $P$ and stop without reporting on failure. Write $`v=P(|+\rangle\otimes\phi)`$, leaving its lost norm charged. Use $`W=(2P-I)(2B-I)`$, $`J=256r`$. Prepare the uniform time control on $`0,\ldots,J-1`$, apply the controlled power $`W^j`$, and report on return of the time control to the uniform direction. Including the initial projection the report probability in this stage is

```math
 \left\|\frac1J\sum_{j=0}^{J-1} W^j v\right\|^2 .
```

**When marked mass is large.** On the range of $P$, $`P(I-B)P\ge(\mu/r)P`$. Indeed the commuting slot projectors satisfy $`\sum_i(I-B_i)\ge I-|\phi\rangle\langle\phi|`$, and an unmarked unit vector overlaps $`\phi`$ by at most $`\sqrt{1-\mu}`$. Solve $`P(I-B)Pz=v`$ on this range, and put $`w=(I-B)z`$. Then

```math
 Ww=w-2v,\qquad
 \frac{\mu}{r}\|z\|^2\le\|w\|^2=\mathrm{Re}\langle z,v\rangle.
```

Telescoping the powers gives a report probability at most $`r/(\mu J^2)\le1/16`$. [HeraldedCollisionWalk.phase_sum](../lean/HeraldedCollisionWalk.lean) checks this norm estimate at any positive gap. The linear solve is for analysis only.

**When marked mass is small but positive.** For each slot $i$, let $`M_{-i}`$ mark a pair using only the other slots. This commutes with $`B_i`$, which fixes $`\phi`$. Consequently

```math
 \|(I-B_i)(1-M)\phi\|^2\le \|(M-M_{-i})\phi\|^2.
```

Every marked word has at most two slots whose removal destroys the mark. Fix any witnessing pair. All slots outside it leave that pair intact. Summing the last display therefore costs at most $`2\mu`$, including unequal weights, shared collisions and all the retained clocks. It follows that

```math
 \|(W-I)v\|^2=4\|(I-B)v\|^2\le 8\mu/r .
```

The mean squared deviation of the vectors $`W^j v`$ from their average is at most the mean squared deviation from $v$. By telescoping this costs at most $`8\mu J^2/(3r)`$. Thus the report probability is at least $`1-\mu-8\mu J^2/(3r)`$. The stated constants include the calibration failure.

**Calls and other operations.** Each amplified preparation or inverse costs $`2L-1`$ original calls. Select a slot by reversible swaps, unprepare it, test for blank by a phase and reprepare it. Both the clock-conditioned Grover steps and controlled reflections can condition just the sign, with the surrounding preparation and inverse unconditional. No controlled black-box call is needed. The total upper bound is

```math
 (1024+r+2(J-1))(2L-1).
```

A direct implementation computes and clears all $`O(r^2)`$ pair tests per walk step, with $`O(b^3)`$ bit operations per pair after the public polarization table is acquired. Routing uses polynomially many gates in $`r,L`$ and the attempt width. As usual these are ideal query bounds. Uniform control preparation and ordinary circuit gates may be approximated to inverse-polynomial error in the total gate count with a smaller constant error margin.

A report gives $`C\lt1/k`$ and $`p\gt p_0/128`$ except for the bounded false-report event. Substitute these in the [visible information inequality](detecting-cubic-information-cost-from-visible-collisions.md#what-a-small-probability-forces), with $`\epsilon=p_0/(128m)`$. The left side exceeds $`\log_2 k`$. The conclusion may charge a hidden continuation. It does not require or infer that the index or work can be sampled separately.

## Lower bound with the identical oracle interface

Let $`q=2^d`$ with odd $d$, $`q\ge 3\cdot2^{24}k`$, $`N=q^2`$ and $k$ a power of two. Use a fixed public graph with labels $`y_x`$ for inputs $`x\in[N]`$. Vary a hidden function $`f:[N]\to[N]`$ and put

```math
 |G_f\rangle=N^{-1/2}\sum_i |1,i,y_{f(i)}\rangle .
```

Choose a fixed blank failure state $`|R\rangle`$ orthogonal to all of these. The attempted oracle is the rotation in the plane of $`R,G_f`$ sending $R$ to $`\sqrt{1-p_0}R+\sqrt{p_0}G_f`$, identity on the orthogonal complement. This specifies every column and the inverse. Under a permutation the conditional law is uniform, with $`C=(3q-2)/q^2\le 2^{-24}/k`$. Under an $`N/k`$-to-one function the conditional law is uniform on $k$ labels and exact repeats alone give $`C\ge1/k`$.

Apply the polynomial argument in [Kutin, Theorem 1 and its proof](https://arxiv.org/pdf/quant-ph/0304162v1#page=5). The proof after symmetrization uses only a real acceptance polynomial in the function indicators, bounded in $`[0,1]`$ for all functions and separating the two cases at $`1/3,2/3`$. Its degree is $`\Omega(k^{1/3})`$. Giving one ordinary function query for free per state call would lose the rate dependence.

Instead write each oracle, inverse or controlled choice as $`I+D_f`$. Every entry of $`D_f`$ has degree at most two in the indicators, since the plane correction uses at most an outer product of the two vectors. Uniformly $`\|D_f\|\le\sqrt{2p_0}`$. Purify any fixed-budget strategy and pad to $T$ calls. Expand its final vector and keep terms with at most $`l=\lceil 8T\sqrt{p_0}+10\rceil`$ differences. Even with arbitrary fixed unitaries between calls, the discarded norm is at most

```math
 \sum_{j\gt l}\binom Tj(\sqrt{2p_0})^j
 \le\sum_{j\gt l}(eT\sqrt{2p_0}/j)^j\lt 1/1024 .
```

The retained vector has degree at most $`2l`$. Divide the squared norm of its component on the rejection outcome by $`(1+1/1024)^2`$. This bounded polynomial of degree at most $`4l`$ separates permutations from many-to-one functions at Kutin's thresholds. One may first boost a bounded-error algorithm by a constant number of repetitions. Thus $`T=\Omega(k^{1/3}/\sqrt{p_0})`$ as $k$ grows. Rounding $k$ down to a power of two works with sufficiently large $q$. This lower bound allows access to every oracle column and all the work. It concerns black-box testing, with no lower bound for a supplied circuit description.

## Checks

[The direct walk](../experiments/the_full_attempt_in_a_cubic_collision_walk.py) keeps $`64`$ private indices and a failure vector. At $`p=1/36`$ each slot has $`520`$ amplitudes including the eight clock values. Computations on the scrambled public graph for $`d=3`$ and both $`p=1/36,1`$ agree within $`10^{-11}`$ with a ten-coordinate calculation at all $`24`$ checked two-slot settings. Two three-slot tests use nonuniform nontransitive mark relations. For two-slot laws with constant conditional neighborhood mass one groups the outcomes as two failures, either single failure, two close successes or two distant successes, retaining each refresh direction. At $`d=31,k=8,p=p_0=1/62^2`$, this calculation gives report probabilities $`0.999955895`$ for the whole plane and $`0.000030819`$ for eight transversal labels, with at most $`260096`$ attempted calls. The latter can be taken on a line of slope different from zero and one. This uses symmetry to avoid allocating the full field table.

[The fixed-space truncation test](../experiments/small_rotations_in_a_public_cubic_query_obstruction.py) holds the oracle basis fixed for all $`256`$ binary toggles on eight indices. At $`p=1/256`$ and nine calls, keeping three differences gave maximum vector error below $`1.88\cdot10^{-6}`$. Multilinear coefficients above degree six were below $`10^{-11}`$. The lower bound itself uses all functions. Only the telescoping norm estimate was checked in Lean.
