# When an average address gain is hard to certify

December 17, BIAS, family 947, r1879.

There are genuine two-word sources on which **any** inverse-polynomial lower bound on the signed address gain or its square needs exponential cost in the certificate model below. This applies to a score computed by any algorithm, even by checking the true pair directly. In fact the examples can have an easy genuine score of one against a substituted score of zero. The lower bound concerns the justification of a gain from the clauses. It leaves unrestricted algorithms open.

The issue arose in trying to justify a planted sign law by local changes of coins. A change can depend on the satisfying word in the proof. Allow even arbitrary affine queries about that word. If each comparison is justified by a small local check, the **total** leaf cost must still be large. This covers expectations over the entire measurement space without expanding their list of Walsh masks.

## The statistic and the charge

Take $`c=1`$ and $`t=26k`$ in the [genuine generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). Use the full independent draw $Q$ of the aggregate affine rows. Include all other generator randomness, shares, permutations, sign changes and scoring coins in $R$. Their conditional law given $Q$ is arbitrary but must be generated without the unknown word. Let $`g(Q,R,z)\in[-1,1]`$ be any score inside the [comparison](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress), possibly a nonlinear computation with the whole print. Account for discarded attempts inside it. Write $`W=(1,w)`$ for a formal old input with constant coordinate. Put

```math
 D(w)=\mathbb E_{Q,R}\left[g(Q,R,QW)-2^{-t}\sum_{z}g(Q,R,z)\right].
```

Only $`D(x)`$ at the actual unique old solution $x$ is the desired gap. No claim about hypothetical physical solutions at other $w$ is needed. A public failure common to all candidates can be assigned zero. A conditional result multiplied by its full event probability has the same interpretation when failures are given zero.

For functions of $w$, write $`A(f)=\sum_r|\widehat f(r)|`$ in the character basis $`\chi_r(w)=(-1)^{r\cdot w}`$, with the convention $`f=\sum_r\widehat f(r)\chi_r`$. This is submultiplicative by convolution. Use old clause violation indicators $`p_j`$. For a polynomial $P$ in a scalar variable with $`P(0)=0`$, consider an identity of real functions on the **whole old cube**

```math
 P(D)-\delta=\sum_i q_i^2+\sum_j h_j p_j,\qquad
 C=\sum_i A(q_i)^2+\sum_j A(h_j).
 \qquad (1)
```

Averaging identities is allowed, charging the average costs. Finite sums suffice. In particular one can use $`P(s)=s,-s,s^2`$. The charge on a square is on the function **before** squaring. We also allow additional free summands of either type in (1) using an arbitrary common set of at most $`\exp(c_0 N)`$ masks inside their squares and multipliers, with no limit on those coefficients. The constant $`c_0\gt0`$ below can be small.

Use one [switched majority block](false-addresses-in-the-leading-space-of-a-signed-clause-walk.md#a-hard-old-branch-with-a-single-real-setting) based on $`2N`$ vertices. Take $`N=\Theta(n)`$ with a small proportionality constant at the old length $`n=\lfloor 2^k/k^3\rfloor`$. No unconditioned filler slots are needed. Fix unused old positions, for example by units padded on both signs of other spare positions. One may include a disjoint unique payload taking up to half the positions. At the real setting the switch is zero and the block has a unique known completion. Use the ordinary guard and the actual two-word generator without any change.

**Bound.** For these formulas, for any $`P(s)=\sum_{j=1}^a b_j s^j`$ and all sufficiently large $N$,

```math
 \delta\ \le\ 2^{-N}\sum_{j=1}^a |b_j|(2^t-1)^j+
                     \exp(-c_1N)\,C
 \qquad (2)
```

with an absolute $`c_1\gt0`$. In particular either sign and the squared gap have the claimed exponential obstruction, even at the inverse-polynomial scales of the measurement test. There is no arity, degree, or support bound on the charged functions.

## A common signed table

Use the [position restrictions and signed cut table](false-addresses-in-the-leading-space-of-a-signed-clause-walk.md#exposing-high-weight-differences) at `5d8a3e9ec`. Work inside the old block, substituting the switch one and all outside positions at their actual solution. To be explicit about what is used, in a random restriction each raw position becomes a constant, signed logical bit or independent private coin. For a difference of masks of raw weight $h$, the probability of avoiding all private coins is at most $`\exp(-\alpha h)`$. Each selected coin occurs at exactly one raw position. The single-restriction functional uses the cut moment on the logical part and ordinary uniform integration on those coins. Its value on any character has magnitude at most one.

For any list of masks, include zero. The good event is that every pair difference avoiding the coins has raw weight below $`D_0=\lfloor\lfloor N/100\rfloor/2\rfloor`$. On this event the difference table on the list is positive semidefinite, and every listed character times each old violation has moment zero. This is exactly [the three-shore and clause check](false-addresses-in-the-leading-space-of-a-signed-clause-walk.md#the-normalized-table), since all other blocks are fixed. Write $`u=\exp(-\alpha D_0)`$.

Fix the free list for (1). Condition on its good event and on retaining at least $N$ private triple coins. This conditioning has probability at least $`1/2`$ for large $N$. Indeed there are at least $`3N`$ independent triple choices, each contributing such a coin with probability $`1/2`$, and the failure probability for the free list alone is at most $`(1+\exp(c_0 N))^2u`$. We choose $`c_0`$ sufficiently small throughout. This is conditioning in the construction of a signed functional, never a conditioning of the address experiment.

Let $`\Lambda`$ be the average of these normalized functionals. It deals exactly with all the free summands of (1). For each individual mask added on its own, failure on the list consisting of it and zero has conditional probability at most $`2u`$. The clause indicator has Walsh norm one, so

```math
 |\Lambda(hp_j)|\le 2u A(h).
```

For any $K$ masks, with repetitions allowed, the new list together with zero has failure probability at most $`2(K+1)^2u`$. On success the square of a sum of $K$ signed characters has nonnegative moment. On failure the moment is at least $`-K^2`$. For $`A(q)>0`$, sample those masks independently proportional to the absolute coefficients of $q$, keeping their signs. The expected moment of the square is

```math
 K+K(K-1)\Lambda(q^2)/A(q)^2\ \ge\ -2K^2(K+1)^2u.
```

The diagonal is $K$, since every squared character is one. [The Lean averaging lemma](../lean/AveragingSignedClauseTests.lean) at `7e10f66eb` proves the inequality from the list premise by exposing one index at a time. The signs go into its matrix entries. Take $`K=\lceil\exp(c_0N)\rceil`$, reducing $`c_0`$ if needed. Both the diagonal loss and $`2K(K+1)^2u/(K-1)`$ are exponentially small. Thus $`\Lambda(q^2)\ge-\exp(-c_1N)A(q)^2`$, including $`q=0`$, after choosing a common exponent for both estimates.

## Cancellation against true measurements

Expand $`g(Q,R,z)`$ in $z$ only. Subtracting its uniform average removes the zero frequency. Each remaining coefficient has magnitude at most one, even if it uses every part of this very print. To compute $`D(w)^j`$, use $j$ **independent** draws of the generator and its scoring coins. At any fixed tuple of nonzero frequencies $`a_1,\ldots,a_j`$, the character on old positions has mask equal to the linear part of

```math
 \sum_{i=1}^j a_i^\top Q_i.
```

This is a uniform mask. With any one of the restrictions retained in $`\Lambda`$, the mask avoids all its private triple coins with probability at most $`2^{-N}`$. Otherwise that character has exactly zero moment. The coefficients need no independence from this event, since their product has magnitude at most one. This works even if the chosen free list was designed using the **entire law** being proved. It is fixed before the independent draw in this sum. There are $`(2^t-1)^j`$ terms. Apply $`\Lambda`$ to (1), using $`\Lambda(1)=1`$ and the two errors above, to obtain (2).

The uniform row is important. Squaring the deviation of a **single** generator draw can leave a constant term. Also, incorporating arbitrary old equations as free constraints, or including input bits of the formal $w$ among the arguments of $g$, would change the proof.

## Charging a local verification of a planted law

Consider [the directional test](one-direction-of-a-plant-on-the-other-genuine-address-rows.md#giving-the-auxiliary-procedure-its-own-measurements). For a fixed slot the target has the form $`(P_0+v)W`$ for a fresh uniform row $`P_0`$ and fixed offset $v$. The weight may use the entire auxiliary print and the true projected readings $`BW`$, where $B$ is uniform and independent of $`P_0`$. Expanding the weight in the readings gives masks with rows

```math
 P_0+v+a^\top B.
```

For every $a$, **including zero**, the linear mask is uniform. Thus the argument also bounds the moment of the directional agreement by $`2^{t-N}`$ for any fixed slot, or for their average. For an adaptive selection one may expand separately for each of the polynomially many types and sum the bounds. This uses the original fixed slot offsets. A mask chosen to cancel the challenge after it is seen need not work. For example a support of the form $`a^\top Q+d`$ can lose the entire uniform part when multiplied by the corresponding address parity. The unconditional seven-term agreement is not excluded.

Here is a way to apply (2) before any sign refutation step. Suppose a proposed verification expresses the gain minus its claimed lower bound as a positive weighted sum or average of local checks. Each check is a real function of the formal $w$ computed by a tree of adaptive affine queries. The terminal values have magnitude at most one. The public processing and coin spaces are unrestricted. For each negative leaf the path equations are incompatible with **some** list of at most $v$ old clauses, which may vary between leaves. This hypothesis allows, for instance, a telescoping verification in which one averages over tapes and changes one conditional sign at a time. Both directions of each equality must be justified if used in both directions. Exact cancellations on the whole old cube cost nothing.

Each nonempty path has affine indicator $I$ of Walsh norm one regardless of the queried parities. Indeed it is an affine translate of a subspace, and its Fourier coefficients have constant absolute value on the annihilator and vanish elsewhere. A positive leaf of value $b$ contributes $`(\sqrt b I)^2`$. A negative leaf uses the identity

```math
 b I=\sum_{j=1}^v b I\left(\prod_{i\lt j}(1-p_i)\right)p_j
```

on its chosen list, shortening the list as needed. This holds since $`I\prod_i(1-p_i)=0`$ pointwise. For a proper ternary $`A(1-p_i)=7/4`$. Hence (1) costs at most the sum over checks of their weight times the leaf count times $`1+v(7/4)^v`$. In particular subexponential total weight and $`o(N)`$ queries and clauses per check cannot justify an inverse-polynomial claim. Negative leaves count even if not reached on any solving input.

One concrete use concerns a proposed coupling for the conditional planting in [Basu, Lin and Manohar, version 1, Theorem 3.1](https://arxiv.org/pdf/2611.08114v1#page=12). Suppose the directional subset is known from the supports, the signs on it are claimed to equal the true corresponding signs times independent noises of known positive mean, and the claimed mean times the expected selected fraction is inverse polynomial. The resulting **first moment** would already be positive. If its comparison with the known noise mean is verified on each tape by the affine trees above, the bound applies. This includes input-dependent changes of tapes **only when** the measure identity after the changes is valid on the whole cube or the discrepancy is itself included in the verified checks. No claim that every true planting has such a verification is used here. The supplied observation law and fixed-support refutation in that theorem do not give this coupling.

## What the obstruction costs on an easy input

Take no independent payload and use the known real setting $`x_0`$ of the switch block. The construction can even reverse the old polarities so $`x_0=0`$, leaving all estimates intact. The public score inside the reduction is the first proposed sign corrected by the first affine reading of $`x_0`$. For this family $`D(w)={\bf1}_{w=x_0}`$ by uniformity of the first row. Thus $`D(x_0)=D(x_0)^2=1`$, although the signed table at switch one gives both moments zero. Direct evaluation and verification need no identity like (1). There is always an identity at exponential cost. For each word other than $`x_0`$, multiply one of its violated clauses by the negative of that singleton indicator and sum. This gives $`D-1`$ at cost at most $`2^n-1`$, with each individual Fourier coefficient of magnitude at most one if the terms are kept separate. The lower bound and this upper bound agree in exponential order for this easy case. The proof charge measures total coefficient mass. Running time and coefficient bit length can have very different scales. In particular the fixed-degree theorem for rows all closed under minimum or all closed under maximum in [Mastrolilli, version 1, Theorem 1.1](https://arxiv.org/pdf/2609.37929v1#page=6) provides no bound of the required kind here.

The [finite check](../experiments/averaging_a_planted_address_over_all_the_old_words.py) at `ee61e9a14` uses the four-vertex complete graph with a subdivision, pin and switch, without the asymptotic majority lift. At switch one the two halves have opposite settings and the pin is one. Put mass $`(1+\sum_i \chi_i)/64`$ on each of the $`64`$ edge settings, where $`\chi_i`$ is the sign of the parity check at original vertex $i$. This sums to one, gives zero on each of the $`38`$ old violation indicators and gives negative mass $`-1/2`$ in total. A singleton can have mass $`-1/64`$. This is a small signed example, not a positive measure on the active branch.

All $`1024`$ draws of one share on $`512`$ words gave the predicted delta function. The signed mean and independent square were both zero, the reused square one. The five-row reduced print at address one passed both true words on $`552240`$ sites and $`2242277`$ clauses with packed endpoint change $`163`$. Its public high-map test is [the prior finite check](one-direction-of-a-plant-on-the-other-genuine-address-rows.md#a-public-control-that-does-use-the-auxiliary-answers). This one print estimates no success probability. The separate list control uses diagonal one and off-diagonal $`-1/(K-1)`$ on $`4096`$ indices, with $`K=8`$. Every principal block of size at most $K$ is positive semidefinite. Equal normalized weights give $`-73/512`$, tending to $`-1/7`$ with more indices. So one cannot discard the diagonal correction in passing from a list premise alone to the dense bound. A clean signed archive reproduced all outputs with `--print`. Lean 4.19 checked the averaging step at trust zero with the standard three axioms.

Consequently the calculation excludes some proofs that an observed public statistic witnesses a plant. Even on the examples above, it does **not** exclude the statistic or verified direct search. The unrestricted genuine-pair comparison remains open.
