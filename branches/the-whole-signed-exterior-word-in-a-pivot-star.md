# The distribution of all signed exterior bits in a pivot star

Fix positive integers $a,b$ and put $d=a+b$. Order the $a$ positive and $b$ negative rows around each pivot. An exterior assignment gives each star a word of $2d$ signed literal truth values on distinct variable names. For every fixed $`\epsilon>0`$ there is a deterministic polynomial-time reduction from SAT with the following guarantees.

* On YES, some exterior assignment makes all pairs in the positive group opposite, or all pairs in the negative group opposite, at each star. The choice of group can vary between stars.
* On NO, for **every** exterior assignment, its empirical distribution of complete signed words across the stars is within $`\epsilon`$ in total variation of uniform on $`\{0,1\}^{2d}`$.

This strengthens the scalar loss conclusion of the [unequal-star reduction](unequal-pivot-stars-from-the-folded-three-query-test.md). It uses that reduction’s signed-query correlation estimate and the equal-multiplicity complement pairs in its finite printer. Austrin and Håstad formulated the underlying comparison for arbitrary objectives on satisfiable instances. [Håstad, JACM 48 (2001), §6](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf#page=37) · [Austrin and Håstad, *On the Usefulness of Predicates*, §§2 and 4](https://www.csc.kth.se/~johanh/useless.pdf)

## From one corner to the full word

Remove sign surplus in whole exterior-complement pairs. The two list lengths before trimming are even, and the collision test retains or removes partners together. Fix any assignment on the exterior copies. Conditional on one old pivot $v$ and sign $`\sigma`$, sample a row and independent copy indices for its two positions. Pair this draw with the complement row at the same indices. The ordered names agree and both literal signs reverse. Thus the pair law, in order $00,01,10,11$, is
```math
(q_{v,\sigma},\;1/2-q_{v,\sigma},\;1/2-q_{v,\sigma},\;q_{v,\sigma}).
```

Its distance to uniform is $`2|q_{v,\sigma}-1/4|`$. The signed-query estimate bounds $`\sum_v w_v(|q_{v,+}-1/4|+|q_{v,-}-1/4|)`$ by $2D$ for every copy assignment, where $D$ can be made arbitrarily small. Here $`w_v`$ is proportional to the retained list length of either sign at $v$.

Before conditioning on distinct indices, all $d$ draws at $v$ are independent. Couple each pair to a uniform pair. A union bound averaged over $v$ makes the full-word distance at most $`4\max(a,b)D`$. The same bound holds with the old pivot label retained, against a reference distribution that draws $v$ with weights $`w_v`$ and an independent uniform word. Conditioning the indices on distinctness changes the law by at most $`\binom{2d}{2}/K`$. The integer repetitions give each $v$ between 1 and $`1+\tau`$ times its target mass before normalization. This changes total variation by at most $`\tau`$. Choose $`D,\tau`$ sufficiently small and $K$ sufficiently large for the sum to be below $`\epsilon`$. Enumerating the tuples with their multiplicities gives exactly the empirical distribution of the printed stars. The optional label is the **old** pivot before the tuple is drawn. Each fresh output pivot identifies one particular tuple.

For an honest proof, every row whose pivot literal is false has opposite exterior answers. At the satisfying label, step 4 of the three-query test forces the two right values to be negatives. Assigning copies coherently preserves this property for the entire active group through deletion, injections and integer repetition.

## Scores on the same signed instance

On NO the empirical average of every $`F:\{0,1\}^{2d}\to[0,1]`$ lies within $`\epsilon`$ of its fair average, simultaneously for every score and exterior assignment. This includes a score obtained by minimizing over the two values of a fresh pivot. The ordinary loss gives the sharp threshold $`\mathbb E\min(X,Y)/d`$ for independent $`X\sim\mathrm{Bin}(a,1/4)`$ and $`Y\sim\mathrm{Bin}(b,1/4)`$.

A different score checks the YES property itself. Its fair acceptance probability is $`2^{-a}+2^{-b}-2^{-d}`$. For two rows of each sign, the eight-bit predicate therefore has perfect completeness versus acceptance at most $`7/16+\epsilon`$. The distribution bound supplies the same NO instances for every bounded score on those eight bits. Constructing a passing word on every reduced YES by a uniform quantum algorithm remains open.

The finite checker compares named row draws with the four-atom law, measures the product distance over complete words, and evaluates the opposition predicate and optimized clause loss against their independent fair formulas. [Exact checker](../experiments/check_whole_signed_exterior_words.py)
