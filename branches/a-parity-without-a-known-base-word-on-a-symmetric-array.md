# A parity without a known base word on a symmetric array

December 16, 2026. Family 947, BIAS. The [trigger rule](one-printed-parity-from-the-rank-of-the-trigger-products.md) exploits a known reset. Here neither assignment is anchored. The public data reveal where to place received bits in a symmetric binary array $X$ of side $`m\ge 2`$. Names can be complemented independently. The two hidden words give a difference array $D$ of rank $r$, with nonzero diagonal $d$. Only the array positions are needed. The same rule works with **any known affine expressions** for the entries.

* If the rank is odd and logarithmic in the formula length, one parity of the received names has inverse polynomial excess over half. Neither the rank nor the diagonal is supplied.
* Allowing even one possible **even** rank gives a sharp drop for a chooser given only the chart. Its best worst-case excess, allowing even arbitrary Boolean cuts on the array, is $`1/(2(2^m-1))`$. This game leaves all arrays with the stated difference possible. In particular, its upper bound does not cover a chooser exploiting the other clauses or the common private bits in the examples below.

## Public choice

Put $`Q=2^m`$. For uniform binary vectors $`a,b`$ use the following linear function of the received entries, with any resulting constant dropped.
```math
           C(X)=a^\top Xb+(a+b)^\top\mathrm{diag}(X).
```
The mean product of the two output signs is the expectation of $`(-1)^{C(D)}`$. First draw the vectors independently, allowing all pairs. Summation over $b$ kills terms unless $`Da=d`$. Grant [Aliabadi, v4, Proposition 2.1 and Theorem 2.2](https://arxiv.org/pdf/2605.11056v4#page=2). There are $`2^{m-r}`$ such choices of $a$, and for every one, $`a^\top d=r\bmod 2`$. Thus the mean product is $`(-1/2)^r`$. The choice beats a fair cut at odd rank and falls below it at even rank.

For the exact comparison take the two vectors uniformly **subject to linear independence**. The three excluded subspaces $`a=0,\ b=0,\ a=b`$ each have sign sum zero since $d$ is nonzero. The origin has sign one and is counted three times. Hence the new mean is
```math
             M_r=\frac{Q^2(-1/2)^r+2}{(Q-1)(Q-2)}.
```
For a fixed fair-bit clock, on an excluded pair use a fresh uniform parity of the entire received word. This gives mean $`((Q-1)(Q-2)/Q^2) M_r`$, since the two words are distinct. For odd rank the actual excess is $`2^{-1-r}-1/Q^2`$. Linear independence can also be sampled exactly by rejection at constant expected cost. For an even rank the alternative rule chooses a uniform nonzero parity on the diagonal. It gives mean $`-1/(Q-1)`$. A zero draw can again be replaced by a full fair cut at the cost of the omitted mass.

## Actual clauses

The [numbered experiment](../experiments/reading_a_parity_without_an_anchored_public_word.py) receives just the number of positions, proper signed clauses and coins. It locates the array before choosing the parity. Here is a family on which the location step is proved. The structural and rank hypotheses are promises. Recognizing the locations alone proves neither the rank nor the number of satisfying words.

Use one arbitrary private unique word that supplies distinct literals $`b_i,d_i`$ for the base and difference at all cells $i$ of the upper triangle including the diagonal. Allow padding to a private position distinct from both inputs of a binary clause. The example uses disjoint eight-bit instances with one word each. The desired bits come from signs of their literals. No assignment or signs mapping the private words to a field array enter the chooser.

For a position $`t_i`$ impose $`d_i=0\Rightarrow t_i=b_i`$ by the two direct proper triples. At each unordered pair of cells compute $`c=b_i+b_j`$ and $`e=d_i d_j`$ with the usual full XOR and AND clauses. The guards $`e\land\neg c`$ and $`e\land c`$ require equality and inequality of $`t_i,t_j`$ respectively. Each needs two ternary implications. When the cells share a matrix index, the two implications for a given guard share its output. When they are disjoint compute the same guard twice, once for each implication. Only the $`t_i`$ positions can vary. Their words are the base and its translate by $D$, since every pair of active cells agrees on whether to change. At least one active cell is necessary. All private and gate positions get equality copies. Expand every binary clause by both signs of an unused third position, allowing reuse on other clauses. Finally arbitrarily rename, complement and reorder.

Resolve only twins differing on one literal. Every common position now appears in a binary row via a copy. No varying **candidate position** $`t_i`$ does. The inactive clauses on a cell differ on two literals, as do both implications sharing a pair guard. Other clauses using these cells have distinct scopes. No such triple is removed by subsumption in the experiment. For the inactive clause this also uses that the original private source has no binary consequence by twin resolution on its two private inputs, as in the disjoint full-scope examples. It is enough to require this syntactically or to use fresh copies of the inputs. The two-cell triples survive because any binary subclause would touch a candidate.

Thus we can find the candidates and detect adjacency by whether just two guard names each occur twice on their pair, as opposed to four occurring once. Diagonal cells have degree $`m-1`$, others have degree $`2m-2`$. The diagonal admits any order and each remaining cell meets exactly the two corresponding diagonal positions. Check the whole pattern and otherwise use a fair cut. The construction and the recognizer take polynomial time. Signs disappear from the difference.

The checks used seven separately scrambled instances. At side eight both inputs have 6,860 positions and 32,830 clauses. At rank three, 36,480 of the 64,770 ordered independent pairs separate. At rank four only 30,336 do. At side twelve and rank five, 8,644,608 of 16,764,930 do on 33,266 positions and 158,831 clauses. Both complete words passed every signed clause, the recovered charts agreed up to one permutation, and the two smaller sides also used direct enumeration of the returned parities. The large counts sum the actual affine function of $b$ at each $a$ after excluding the dependent draws.

## The best cut when only the array layout is known

Fix $`m,r`$. Allow arbitrary base arrays and every symmetric $D$ of rank $r$ with nonzero diagonal. Sample both uniformly and independently. For a fixed Boolean cut write its sign as a Fourier expansion on the upper triangular bits. Averaging its sign product on the two words over the base leaves a convex combination of the character means at $D$, weighted by squared Fourier coefficients. This also bounds any random choice independent of the base and $D$. We will show the minimum of those means is
```math
        \begin{cases}
         M_r & r\ \mathrm{odd},\\[0pt]
         -1/(Q-1)& r\ \mathrm{even}.
        \end{cases}
```
The two choices above give exactly those values on every allowed input. Thus they attain the minimax value. For an unknown rank in a nonempty subset of odd ranks, use its largest rank for the upper bound. If any even rank is allowed, diagonal sampling is optimal for the entire set.

The eigenvalues themselves are known. Grant [Schmidt, Algebraic Combinatorics 3 (2020), Propositions 2.2–2.4, equations (10)–(11), Theorems 3.1 and 3.2 and Proposition 3.3](https://www.numdam.org/item/ALCO_2020__3_1_161_0.pdf#page=7). Use field order two. His type $`-1`$ on the symmetric side in even rank is the **nonalternating** orbit. The character is classified by its dual quadratic form. In particular the sign of the OR of two independent forms corresponds to quadratic rank two and type $`-1`$, represented in two variables by $`x^2+xy+y^2`$. Compare also [Brouwer, Cioabă, Ihringer and McGinnis, Section 8](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/proof_yjctb3143-seywvx.pdf#page=28) on least eigenvalues for alternating forms. The comparison here selects extrema in the symmetric scheme and prices their choices on the formula. Priority is open.

Write $`F_j^n(t)`$ for the character sum over alternating matrices of dimension $n$ and rank $`2j`$ at a character of polar rank $`2t`$. Its absolute value is at most $`F_j^n(0)`$. Use zero for out-of-range ranks, and one for rank zero at a valid argument, including dimension zero. We give the details to distinguish the two orientations of the character tables.

### Odd rank

Let $`r=2u+1`$. Use the unnormalized sums over the symmetric orbit in Theorem 3.1. At quadratic rank $`2s+1`$ and at positive even quadratic rank $`2s`$ of type $`\tau`$ they are respectively
```math
 \begin{aligned}
        &-4^u F_u^{m-1}(s),\\[0pt]
        &4^u\left[-F_u^{m-1}(s-1)+
                 \tau\,2^{m-s} F_u^{m-2}(s-1)\right].
 \end{aligned}
```
Both are minimized jointly at $`s=1,\tau=-1`$ in the second line, by the absolute bound and $`2^{m-s}\le Q/2`$ there. The trivial character has mean one. Our independent-pair parity is precisely this minimum character up to congruence. On $`vv^\top`$ it takes the OR of $`a^\top v,b^\top v`$. Uniform independent pairs form one orbit, so its normalized mean is the computed $`M_r`$.

### Two alternating estimates

For $`2j\le n`$ and $`j\ge1`$ one has
```math
      (2^{n-j}-1) F_j^n(t)\ge -F_j^n(0).
```
Choose a $j$-dimensional binary subspace of the field of order $`2^{n-j}`$. Restrict multiplication by each field element to this subspace. In two rectangular off-diagonal blocks put the resulting matrix and its transpose, with zero square diagonal blocks. Every pair of distinct arrays differs at rank $`2j`$. Apply a uniform invertible congruence to the whole collection. The sum of character signs on it has nonnegative expected square. The off-diagonal terms all have mean $`F_j^n(t)/F_j^n(0)`$ by transitivity, proving the bound.

Here are the recurrences used below. Put $`x=2^s,\ y=Q/4`$ and suppose $`1\le u\le m/2,\ 1\le s\le m/2`$. Abbreviate $`R=F_s^{m-2}(u-1),\ P=F_{s-1}^{m-2}(u-1)`$. Then
```math
 \begin{aligned}
      F_s^{m-1}(u-1)&=x^2R+(y-x^2/4)P,\\[0pt]
      F_s^m(u)&=x^2R-(x^2/4)P.
 \end{aligned}
```
Indeed border an alternating matrix with a first column $v$ below a zero and the matching row. Rank is unchanged if $v$ belongs to the old image and increases by two otherwise. This follows by eliminating the nondegenerate part and testing the remaining linear functional on the radical. For the first identity choose the added direction in the radical of the polar character. Count the column choices at the two possible old ranks. For the second choose the character with first coordinate paired to the second. The sign on the column is now its first bit as a character. Its sum over the old image vanishes unless the corresponding basis vector lies in the old kernel, in which case the sum is the size of the image. The sum on the complement is its negative. Deleting that zero row and column gives the displayed second formula.

### Even rank

Let $`r=2u`$. Use Theorem 3.2, averaging the character over its orbit at a fixed symmetric difference. The two ways of averaging agree by invariance, or by the conversion preceding that theorem. For quadratic rank $`2s+1`$ the normalized result is
```math
         -\frac{F_s^{m-1}(u-1)}{(Q-1) F_s^{m-1}(0)}
         \ \ge\ -\frac{1}{Q-1}.
```
The lower bound is attained at zero index $s$, that is, a nonzero diagonal character.

For positive even quadratic rank $`2s`$ of type $`\tau\in\{1,-1\}`$, write $`W=F_s^m(0)`$. The mean is
```math
   \frac{x F_s^{m-1}(u-1)+\tau F_s^m(u)}{(x+\tau) W}
      =\frac{x^2R+wP}{W},\qquad
   c=y-x^2/4,\qquad
   w=c-\frac{\tau y}{x+\tau}.
```
At $`s=1`$ the two cases are the OR and the product on two independent forms. The OR gives a positive mean. For the product use $`a^\top X b`$. Before excluding dependent pairs the total sign sum is $`Q^2/2^r`$. The dependent pairs contribute $`2Q-2`$ since the diagonal is nonzero. The remaining total is at least $`-(Q-2)`$, as needed.

Now assume $`x\ge4`$. At $`m=2s`$ one has $`R=0`$ and $`|w|\le y/(x-1)`$. By the count of alternating matrices in Proposition 2.4,
```math
     W=y(Q/2-1) F_{s-1}^{m-2}(0).
```
Since $`(Q/2-1)/(Q-1)\ge1/(x-1)`$ for $`Q=x^2\ge16`$, the absolute bound suffices.

For $`m\ge2s+1`$ put $`T=Q/x^2-1`$. Use Proposition 2.4 again, or count matrices having a prescribed nonzero vector in their radical by transitivity, to get
```math
       \frac{TW}{Q-1}=F_s^{m-1}(0)
                  =x^2 F_s^{m-2}(0)+c F_{s-1}^{m-2}(0).
```
The two clique factors in dimension $`m-2`$ are $`U=y/x-1`$ for $R$ and $`V=2y/x-1`$ for $P$. If the first rank is impossible the first sum and its count are both zero. We have $`0\lt T\le U`$ since $`x\ge4`$. Also $`c\ge y/2`$, so $`0\le w\le 2c`$, giving $`Tw\le cV`$. Apply the two clique inequalities to the negative terms only. This gives
```math
        T(x^2R+wP)\ge -x^2 F_s^{m-2}(0)-cF_{s-1}^{m-2}(0).
```
Division proves the required bound. There is no restriction to small ranks in this calculation.

## Replay and remaining step

[CharactersAcrossAnAlternatingClique](../lean/CharactersAcrossAnAlternatingClique.lean) checks the square argument after specifying the two pair sums and the last weighted transfer. The matrix counts, class identification, clause construction and minimax proof otherwise remain handwritten. The [spectrum check](../experiments/comparing_all_masks_on_symmetric_binary_differences.py) compares all 73,383 character types including trivial ones through side 52, and independently computes every individual character by a binary transform through side six. The separate signed tests and the following commands passed on an archive at `84b3104be`. Lean 4.19 at trust zero reported only `propext`, `Classical.choice` and `Quot.sound`.

```sh
python3 -B experiments/reading_a_parity_without_an_anchored_public_word.py
python3 -B experiments/comparing_all_masks_on_symmetric_binary_differences.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/CharactersAcrossAnAlternatingClique.lean
```

For example, storing all products of an unknown word and translating to another independent word gives the sum of two rank-one matrices, of rank two. Merely displaying the product array does not supply the needed odd rank. An all-input [corrected-cut algorithm](two-public-words-with-a-local-correction-to-the-cut.md) would still need to get information from the actual constraints. No complexity class conclusion follows.
