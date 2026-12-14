# A selector on either side of the centered public cut

The [quarter-budget reader](recovering-a-selector-from-a-quarter-of-the-public-chains-with-misses.md#list-decode-the-centered-observation) at `50d9c28a` needs a field list on every Boolean fiber. Its two original positive controls used the fast top-score rule. In a different test at the maximum permitted message length, both fibers force [the multiplicity fallback](../experiments/finding_a_selector_in_centered_point_fibers.py) at `6b67c85a`. A single weight-preserving exchange changes the correct list. The same polynomial must survive interpolation on **both** sides, so a test of root recovery alone would miss the change.

This verifies a step used after the public counts have been obtained. Producing the counts for every satisfiable formula remains open. The [extension to general legal tensors](recovering-a-sat-selection-with-a-fixed-fraction-of-missed-chains.md) needs its own argument that some fiber meets this test.

## Price the actual fallback

Let $q$ be the field order, $`2\le L\le q/64`$ the binary message length and $n=q^2$. Write $m$ for the number of ones in a Boolean fiber $F$, $s=m/n$ and $M=m(n-m)$. Skip both constant fibers as in the reader. For binary polynomial coefficients $v$ write $`P_v`$ for the polynomial over the outer field. The published integer scores are

```math
 C(a,y)=\sum_h (m-nF(a,h))(-1)^{h(y)},\qquad
 T(v)=\sum_a C(a,P_v(a)).
```

All $q$ binary forms appear at each $a$, including zero and all forms at a polynomial root. The threshold is $`500T(v)\ge 63n\sqrt M`$. This fixes the sign before a squared comparison. Walsh orthogonality gives $`\sum C^2=qnM`$.

At scale $S$, give $(a,y)$ multiplicity $`r=\max(0,\lfloor SC(a,y)/(qn)\rfloor-1)`$. The sum along a passing polynomial is at least $`63S\sqrt M/(500q)-2q`$. The integer limit $d$ in the algorithm is the largest integer strictly below this quantity, because the code subtracts one **before** division and square root. Thus the true sum exceeds $d$ even at equality in the correlation test. For every positive $r$, the product $r(r+1)$ is at most the square of the unrounded score. In particular the number of derivative conditions $K$ satisfies

```math
   2K\le S^2 M/q^3 .
```

The reader is guaranteed to exit already at $S=2048q$, half the terminal scale. This power of two occurs in the actual loop. At this scale $`qK\le 2097152 M`$. Also $`M\ge q^2-1`$, and the next integer above the strict limit gives

```math
  129024^2 M\le 500^2(d+2q+1)^2 .
```

Here $d$ is positive already by $`q\ge128`$ and the lower bound on $M$. Use $`32(2q+1)^2\le130M`$ and $`128(d+e)^2\le129d^2+16512e^2`$ at $e=2q+1$. These imply $`65536M\lt d^2`$. Put $w=L-1$ and $`h=\lfloor d/w\rfloor`$. There are $A$ monomials of weight at most $d$, where

```math
       2wA=w(h+1)(2d+2-wh)>d^2\ge 2wK .
```

The first strict inequality holds because both factors exceed $d$. The last uses $`64w\le q`$. This prices the linear system also when no binary word qualifies. The scale and degree are polynomial in $q$. Even at a failed proposal the successful degree search is bounded by $O(q^2)$, with $O(q^4)$ monomials and constraints. The ordinary dense kernel computation and coefficient lifting therefore have polynomial cost. Here we grant the [original substitution and root argument](recovering-a-selector-from-a-quarter-of-the-public-chains-with-misses.md#list-decode-the-centered-observation), including the bound by root multiplicity on the coefficient tree. The archived [Hasse substitution](../lean/HasseCurveSubstitution.lean) concerns vanishing on a curve. It supplies no rounding budget.

[CenteredSelector](../lean/CenteredSelector.lean) at `f9ddc100` checks the lower variance, the squared comparison and the strict monomial surplus. The input to `room` includes the charge bound and the exact monomial formula. Walsh orthogonality, the loop reaching this power of two, interpolation and the implementation remain paper or executable checks. With Lean 4.19.0 at trust zero, `variance` and `margin` report `propext` and `Quot.sound`. The declaration `room` additionally reports `Classical.choice`.

## Exercise the reader with actual binary fibers

[Independent replay](../experiments/check_the_soft_list_at_the_public_chain_threshold.py) at `d5f118c5` uses $q=256$ and $L=4$. It computes each of the sixteen candidate scores on the full 65,536 bits by direct dot products, before comparing with the Walsh calculation. It tests both constant inputs too.

* Begin with $`1-h_0`$ in every row. In rows 0 and 1 respectively exchange 11 and 12 selected pairs of entries whose form indices are $4j,4j+1$. The fixed seed gives multiplicity one at symbol 3 in row 0, then two at 3 and one at each of 21 and 23 in row 1. A repeated symbol proves that the shortcut failed. The unmodified reader solves all six derivative conditions at degree four and returns the empty list.
* For the boundary use $P(X)=X+X^2$. Its roots are 0 and 1. On rows 2 through 33 take $F(a,h)=h(P(a))$. Elsewhere take $1-h(t)$ with $t=1$ unless $P(a)=1$, in which case take $t=2$. These rows have zero score at the target, including both roots. In row 34 reverse 16 or 17 entries of each polarity that disagree with the target, in order of the form index. The two inputs differ in two positions. The exact values of $T/n$ are 4128 and 4130, on opposite sides of $`63\cdot32768/500=4128.768`$.

The second test prices 16,068 and 16,040 conditions at upper degree 520. To avoid allocating the dense matrices, the test replaces only the polynomial construction. It takes the strongest symbol in each of the four highest-multiplicity rows and interpolates a polynomial $`P_*`$ of degree at most three. It receives no target. Take $R$ to be the largest multiplicity along $`P_*`$ rounded up to a power of two, and $`u_a`$ the highest multiplicity off $`P_*`$ at $a$, with empty maximum zero. Use the trial polynomial

```math
          (Y+P_*(X))^R\prod_a(X+a)^{u_a}.
```

On the graph of $`P_*`$ the first factor supplies the required order. At every other site the second factor suffices. This shortcut is valid only after checking the weighted degree against the actual limit. When that check fails, the original solver remains available. The replay verifies every translated coefficient of low total degree separately. Both degrees equal 103. The published root extraction gives only $P$ on each input. The final filter returns the empty list and the singleton respectively, agreeing with direct enumeration. These are scalar tests. They do not assert the two fibers came from one globally realizable count vector.

Run from the repository root.

```sh
python3 -B experiments/check_the_soft_list_at_the_public_chain_threshold.py
lean --trust=0 -DwarningAsError=true lean/CenteredSelector.lean
```
