# All forced masks on one public bucket

December 16, 2026 · Family 947 · `MISS` · r1861.

The [common program comparison](what-changes-when-all-opposite-collisions-share-one-program.md) allowed polynomially many enumerable selector positions. Two changes are possible together. The adverse test needs **no changes at all to the bucket**. In the reverse direction one can cover **exponentially many possible requests**, including all nonlinear tag masks, from one parallel list.

Work on the [actual public trial](one-witness-from-the-average-over-forced-histories.md#one-activated-input) with proper source, signed trial rows, public pins, and all preprocessing paid. Use uniform polynomial menus of deterministic readers as in the parent. A collision for one reader consists of two forced requests with opposite true answers and equal replies. Different readers may collide at different pairs. They can even see the preceding true replies when answering each successive question.

The following are equivalent.

1. The vector of answers to every batch of SAT instances can be included in a polynomial list computed deterministically in polynomial time.
2. One polynomial menu covers each single source with width zero. For each such source one member answers *every* forced mask correctly, on both signs.
3. For any fixed nonnegative $k$, such a menu exists when allowing up to $k$ arbitrary extra affine equations on the old names, plus an arbitrary tag mask. All these choices are covered by the **same** member for this source. One may also include any polynomially many fixed initial equations common to the requests, in a format where their list is recoverable from each request. The member can classify both arms exactly, including empty and flexible buckets.
4. Some polynomial menu avoids simultaneous collisions on all sufficiently large sources, even just for tests of logarithmic length on distinct raw masks with the same sign, no affine tests, and balanced true labels. Here the menu must cover all such tests, with every fixed constant in the length bound.

The member in the second and third guarantees need not be identified. In the last guarantee the successful member can depend on the whole test, and can also simply invert every answer on that test. The easy implications go from 3 to 2 to 4.

## Parallel questions for all masks

For 1 to 3 let $W$ be the old words satisfying the source and the fixed common conditions. Let $E(x)$ be the original binary tag of dimension $D$ with constant coordinate one. Use all coordinates of

```math
\Phi(x)=\left(E_j(x)\prod_{i\in A}x_i\right)_{j,A},\qquad
1\le j\le D,\quad A\subseteq [n],\quad |A|\le k .
```

The coordinate count $`L=D\sum_{i=0}^k\binom{n}{i}`$ is polynomial for fixed $k$. A test consisting of rows $`\ell_1,\ldots,\ell_s`$ with $`s\le k`$, sign $z$, mask $h$ and required answer $b$ has indicator over the binary field

```math
\left(1+b+z+h\cdot E(x)\right)
\prod_{j=1}^s(1+\ell_j(x)).
```

This is a linear functional of the displayed lift, by expanding and using $`x_i^2=x_i`$. The constant tag coordinate handles the scalar terms. Thus an arm is feasible exactly when its functional is nonzero somewhere on the space spanned by $`\Phi(W)`$. It suffices to test the functional on a basis. Both the span and the basis may contain vectors with no witness preimage.

For every guessed rank $`r=0,\ldots,L`$ ask in parallel for existence of $r$ words in $W$ with independent lifts. Also ask for each bit of their reduced row echelon matrix whether such a choice exists with that bit one. Use a fixed column convention and pad to $L$ rows. These are polynomially many ordinary SAT questions, each with polynomial work on the supplied words. In a true answer vector take the largest feasible rank. There all choices span the same space. Its echelon matrix is unique, so the affirmative entries give exactly the required matrix. This includes rank zero. No consistency across the separate witness certificates is needed. Taking coordinatewise existential answers about unprocessed words instead is unsafe. The words with integer labels 3, 5 and 6 on three bits have even parity, while the union of their ones has odd parity.

By 1 some entry in the polynomial list gives that true answer vector. Use one reader per list index and a default on malformed entries. The questions to the enumerator depend only on the common source and initial conditions. Hence one **fixed** index covers every subsequent query, however chosen. The readers need no feedback. This gives the result even if feasible answers are to be reported on both sides rather than choosing just one on a forced input.

For a public common set of $u$ affine generators, all extra equations can be on those generators. In this case replace $n$ by $u$ in the sum defining $L$. Dependencies and tautologies in the new tests can be reduced first. If $`u=O(\log n)`$ one may keep every subset. The expansion can then be done by successively multiplying by each affine factor in an array indexed by subsets. This observation requires the same public generators in every request. An undisclosed common matrix with a different damaged row in each trial is outside this argument.

## No new affine rows in the adverse test

For 4 to 1 take the batch, its proposed census and the witnesses for positive indicators from the [parent](what-changes-when-all-opposite-collisions-share-one-program.md#one-public-header). Make the batch and census constants in the proper source. At the correct census the bits $x$ of the indicators are forced to the SAT answer vector $v$. No uniqueness is needed for the other names. Wrong counts may even give unsatisfiable sources. We simulate the capped readers on those sources too. Reserve distinct old positions forced zero, one per question, to make the masks distinct. This costs only polynomial padding. One can reserve the full input length bound for such positions before determining the menu size.

Take $G$ readers. For even length $t$ and at most $r$ mistakes in either orientation put

```math
U=2^t,\qquad B=\binom{t}{t/2},\qquad
\lambda=B/U,\qquad V=\sum_{i=0}^r\binom ti,\qquad 2GV\lt B .
```

For exact collisions take $r=0$. A sufficiently large constant times the logarithm of padded input length gives a strict gap, since $G$ is polynomial. More generally take $`0\le r\lt t/2`$ at any logarithmic even length meeting the inequality. All size bounds are uniform as in the parent. Choose a positive inverse-polynomial $`\epsilon\le1`$ and a polynomial field order $Q$ a power of two at least

```math
\max\{U,8nU/(\lambda\epsilon)^2\},
```

where here $n$ bounds the encoded batch length. Let $`P_x`$ have the bits of $x$ as coefficients in this field. Draw $`a,b,c`$ independently uniformly. The first $t$ binary coordinates of

```math
bP_x(a)+c
```

are **affine functions of the indicator bits**. At position $j$ use the corresponding raw mask, with the constant in the first tag coordinate and one additional bit at the designated zero name. Keep the body, the field tag, the sign, the zero width and every hash row unchanged. No field arithmetic by the source and no selector or response gates are necessary. The field for coding the batch need not be the tag field. The reader can inspect the mask or even the seed directly.

At the true census all requests are forced. With a fixed sign of zero the labels over uniform seeds are exactly uniform on $U$ words. A known complementary sign just relabels them. For each seed enumerate the set $A$ of **balanced** words on which a menu member makes at most $r$ errors in some orientation, simulating the previous labels as proposed by the word. The first differing label changes the corresponding error bit. This gives $`|A|\le2GV`$ by injectivity, including feedback.

Let $H$ be the true covered fraction conditional on the true labels being balanced. The [centered gain calculation](what-changes-when-all-opposite-collisions-share-one-program.md) applies with all $U$ bins uniform. Its average score at the true field value is exactly

```math
\lambda H-\mathbb E[|A|]/U
=\lambda\left(H-\mathbb E[|A|]/B\right).
```

The expectation in the baseline uses **all seeds**. Conditioning the orthogonality argument itself on the unknown balance event would lose the pairwise independence. The proof computes $A$ without knowing whether the seed has true balanced labels.

If $`H\ge\mathbb E[|A|]/B+\epsilon`$, apply the parent's interpolation with gain $`\lambda\epsilon`$ and alphabet size $U$. All costs remain polynomial, including all counts, all $`Q^3`$ seeds and at most $`UGt`$ reader calls per seed. The union over counts includes the true vector. In particular 4 gives $H=1$ at the true count, since absence of a collision on a balanced test implies agreement or total inversion. Take $`\epsilon=1/(2B)`$ and handle finitely many exceptional lengths by direct search. This proves 1.

Conversely, if 1 fails, for every menu there are arbitrarily large batch sizes and a source at the correct count with a proportion at least

```math
1-\mathbb E[|A|]/B-\epsilon \ \ge\ 1-2GV/B-\epsilon
```

of the **balanced seeds** defeating all readers. This uses only polynomially many generated seed triples and counts them with multiplicity. It gives no density estimate on uniform masks from the full tag space.

## What fails when the number of rows grows

The linear representation itself can need large dimension. On $m$ free names take all choices of $k$ names pinned to one and a constant correct answer. Restrict the possible old words to the submatrix indexed by the weight-$k$ assignments. A query accepts exactly its own index in that submatrix. Thus the indicator matrix has rank at least $`\binom mk`$. The same example works with a proper positive triple on three separate spare names, fixed true in the submatrix. At $`k=\lceil\log_2 m\rceil`$ this excludes polynomial dimension for linear evaluation of these indicators, including representations other than the monomials.

The public reader sees a single positive clause here. Try setting each of its names true in turn, solve the received affine equations by elimination, and read the actual tag on any recovered word. This answers every forced history in polynomial time even with unboundedly many rows. The rank obstruction is to the linear representation alone. It gives no adverse input against this reader.

## Comparisons and checks

Grant [Jansen and Pieterse, version three, Theorem 5](https://arxiv.org/pdf/1606.03233v3#page=6) for low-degree Boolean polynomial sparsification by a matrix basis. Here the enormous implicit side consists of witnesses, and the common advice index must supply a space before any new equation arrives. The rank guesses and parallel SAT questions pay for that step under 1. Searches included representative families, polynomial kernelization, parallel queries and affine hulls. The [original affine hull control](adaptive-mask-identities-and-small-witness-fibers.md) explains why a forced parity reply alone cannot be decoded as a certificate. The [parallel answer vector equivalence and references](what-changes-when-all-opposite-collisions-share-one-program.md#what-this-locates) still apply. No unconditional exclusion of polynomial lists, proof of `MISS` or change to either class objective follows. Priority is open.

[ParallelBucketAnswers](../lean/ParallelBucketAnswers.lean) at `5e2bea542` verifies the common-space census for any property of the subspace and the feasibility test given the indicator identity. Lean 4.19.0 at trust zero reports `propext`, `Classical.choice` and `Quot.sound` only. The polynomial expansion, physical compilation, costs and use of the earlier interpolation are handwritten.

[Signed check](../experiments/all_masks_after_one_parallel_sat_list.py) at `ae62603eb` exhausts all subsets of the three-bit cube. There were 1,045 true-rank independent certificates and 8,192 arm tests. The smaller proposed ranks gave 870 different-span cases. On the six-name census print the correct count has two extensions. Across 4,096 public triples, 1,536 have balanced labels. A two-reader table covers them all. Dropping the first pattern when one specified mask bit is absent leaves 768 covered. At the correct count the finite interpolator keeps masks 3 and 5 in the first run but only 3 in the second. Mask 5 is the truth. The second coverage falls below the baseline of two thirds. This small field tests the arithmetic directly, outside the asymptotic parameter bound.

At all four counts the printed width stayed zero. Both signs and 384 complete signed returns passed with 2,087 lifted names. On the separate seven-name positive-clause print, the ranks of the three evaluation matrices for zero, one and two additional rows were 61, 108 and 112. On 4,921 tests, 855 were dead, 1,859 forced and 2,207 flexible. One genuinely higher-power mask forced one on 28 survivors before complementing the sign. Both signed arms on representatives gave 176 complete checks.

```sh
python3 -B experiments/all_masks_after_one_parallel_sat_list.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/ParallelBucketAnswers.lean)
```
