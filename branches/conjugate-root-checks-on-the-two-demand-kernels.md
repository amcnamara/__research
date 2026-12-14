# Checking both demand kernels by conjugate roots

The [quadratic norm construction](deterministic-common-zeros-with-polynomial-check-support.md) passes both checks. Even after the largest permitted common prefix is changed, the scaled array has at least **39 simultaneous zeros** whenever both old scalars are zero. At the first production size the bound is 15,118,270,463. Counting the terms of the character sum on the omitted subfield separately gives this small improvement.

## One coordinate system for both fields

Put $`Q=2^{20a}`$ with $`a\ge1`$, $`F=\mathbb F_Q`$, $`E=\mathbb F_{Q^2}`$. Pair each $`y\in E\setminus F`$ with $`y^Q`$. At row $`x\in A\subseteq F`$ the coordinate before taking logarithms is

```math
 f_y(x)=(x+y)(x+y^Q)=(x+y)^{Q+1}.
```

It is nonzero. This indexes each monic irreducible quadratic over $F$ exactly once by a pair, giving $`B=Q(Q-1)/2`$ coordinates. Take logs relative to a generator $g$ of $`F^*`$ and reduce this same table $G$ at three and five. A character sending $g$ to $`\exp(2\pi i/15)`$ exists since $`15\mid Q-1`$. Its norm lift has order exactly fifteen, already witnessed on $`F^*`$ where the norm is squaring.

For row coefficients $u,v$ at three and five let $Z$ count simultaneous zeros. Sum the characters over all frequency pairs $s,t$ and all $`y\in E\setminus F`$. Each simultaneous zero contributes thirty, with the factor two from conjugation. Every other coordinate contributes zero. At a fixed frequency pair use the polynomial

```math
 \prod_{x\in A:e_x\ne0}(Y+x)^{e_x},
 \qquad e_x=(5su_x+3tv_x)\bmod 15 .
```

If all exponents vanish the contribution is $`Q(Q-1)`$. This includes the origin and may include other frequencies. Otherwise, with $r$ active roots, each multiplicity lies between one and fourteen. The polynomial cannot be a fifteenth power even when the exponents have a common divisor with fifteen. The [multiplicative Weil estimate, Theorem 5](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35) bounds the full sum over $E$ by $`(r-1)Q`$ in absolute value. Exactly $r$ subfield terms are zero. Removing the subfield therefore costs at most $`Q-r`$, giving $`r(Q-1)`$ overall. Consequently

```math
 30Z\ge (Q-1)(Q-14|A|).
```

At either single prime $q$, every nonzero frequency for a nonzero vector has an active root. Inserting a phase to test any one output gives frequency at most $`(1+(q-1)|A|/Q)/q`$ as a fraction of coordinates.

For the original $`A=\{x^{32}+x:x\in F\}`$ the kernel of this additive map is the subfield of size 32. Thus $`|A|=Q/32`$. The one-prime fraction is below half, so the constant and all rows remain independent on any tail longer than half. Write $`W=B/100`$, integral since $`Q\equiv1\bmod25`$ and $`8\mid Q`$. Each arm can use its own reserve of length $`W-|A|`$ or one larger. Even their union is contained in the first $`W+1`$ positions. The common-zero bound exceeds that union. For old nullity $h$ on $d$ blocks the first $h$ shorter reserves and the remaining longer ones give dimension $`h+h(W-1)+(d-h)W=dW`$, since each reserve pays one zero-sum condition. The old scalar is uniquely read from each tail. This verifies the input to the [graph projection](a-common-zero-after-reindexing-the-two-demand-systems.md) even when the two primes have different old nullities.

## Support of every check

Take a nonzero block of any check from the row span, of weight $t$. Independent row additions on the block force its coefficients $`w_f`$ to annihilate $G$. Choose the nonzero coefficients as integers from one through $`q-1`$. The character of order $q$ on $F$ is identically one on the values of

```math
 \prod_{f:w_f\ne0} f(X^{32}+X)^{w_f}.
```

The inner derivative is one, the quadratics are separable, and different quadratics have disjoint root sets. Thus there are exactly $`64t`$ distinct roots, all outside $F$ and all of multiplicities prime to $q$. The same estimate now on $F$ gives $`Q\le (64t-1)\sqrt Q`$. For $`N=dB`$ and $`Q\ge d^c`$, this yields $`64t\gt \sqrt Q\ge N^{c/(4c+2)}`$ since $`N^c\le Q^{2c+1}`$. No independence between the two checks or any sampling assumption is used.

## Direct finite checks

The [independent replay](../experiments/checking_conjugate_columns_of_the_public_demand_array.py) represents $`y=a+bu`$ with $`u^2+u=c`$ and absolute trace of $c$ equal to one. The conjugate is $`a+b+bu`$. Select the smaller first coordinate in binary order. Compute the norm by $`a(a+b)+cb^2`$, with $a$ shifted by the row input. Raising to $`(Q-1)/15`$ and matching against fifteen powers gives the log residue without a full discrete log table. The replay checks conjugation by squaring and all norm frequencies before comparing to the producer.

* At $`Q=16`$ the additive image has eight rows. On the first four rows, 80 of 50,625 coefficient pairs miss every common zero. Deleting the first column leaves 80, deleting forty gives 368. This is outside the sufficient parameter range. The character diagnostic on the 50,624 nonconstant exponent vectors uses floating point only to compare sums. The zero counts are integers.
* At $`Q=256`$ the scaled test uses rows zero through fourteen and omits the last forty of 32,640 columns. Moving zero and projectively repeated columns to the reserve costs 161 positions at three and 28 at five, with four shared. Both arrays agree entry by entry with the published generator. On rows $`0,6,14`$ all 3,375 pairs give at least 2,074 holes before the reserve and 2,051 after either reserve. For **all fifteen rows** the proven bound gives at least $`255(256-14\cdot15)/30=391`$ before any losses. At least 39 survive forty omissions and 312 reserved positions. The original estimate gives 384 before and 32 after.
* A dual word of weight at most two vanishes on a reserve of length 311 or 312 since there it must be constant. Neither tail has zero or proportional columns. The coefficients $`(1,1,-2)`$ give weight three on zero-based indices $`(312,1406,22054)`$ at three and $`(315,1407,2225)`$ at five. Each relation also kills the constant and all reserve corrections. Replacing the last coefficient by minus one fails both tests.
* At $`Q=2^{20}`$ the replay checks the primitive element and all 32,768 row points. The original bound gives 20,615,808,069 simultaneous zeros and the sharper bound gives 20,615,823,360. Subtracting the largest common allowance of 5,497,552,897 leaves 15,118,255,172 and 15,118,270,463 respectively. Every nonzero check has weight at least seventeen. The production matrices and their SAT prints were not materialized.

## A different row set at the same field sizes

Here is a separate algebraic comparison. It requires changing the row set, adjusting both reserve lengths to the new row count and checking annihilation against the new table. The columns, field sizes and projection argument are unchanged. It improves the support constant to $`35t\gt\sqrt Q`$ while leaving the exponent as before.

For even $a$ we have $`17\mid Q-1`$. Use $`A=\{x^{17}:x\in F\}`$ of size $`(Q+16)/17`$. Each $`f(X^{17})`$ has 34 simple roots since zero is never a root. The support argument gives $`34t\gt\sqrt Q`$.

For odd $a$ we have $`17\mid Q+1`$. Take $`\theta\in E`$ with $`\bar\theta=\theta^Q=\theta+1`$, available by surjectivity of trace. The fractional linear map $`M(X)=(X+\theta)/(X+\bar\theta)`$ identifies the projective line over $F$ bijectively with the norm-one group by conjugation and equal cardinalities. Use a [Rédei map, Definition 2.1](https://arxiv.org/pdf/2103.08128#page=2) given by

```math
 R=M^{-1}(M(X)^{17})=\frac{P}{D},\qquad
 P=\bar\theta(X+\theta)^{17}+\theta(X+\bar\theta)^{17},\qquad
 D=(X+\theta)^{17}+(X+\bar\theta)^{17}.
```

Both coefficient lists are fixed by conjugation. The coprime polynomials have degrees seventeen and sixteen and are monic. Take $A$ to be the finite images, of size $`(Q+1)/17-1`$. The fiber over infinity has seventeen distinct points including infinity because $`M(\infty)=1`$, so all sixteen finite poles lie in $F$.

For $`f=X^2+bX+c`$ put $`\widehat f=P^2+bPD+cD^2`$. Its roots avoid the poles and are disjoint across columns. Except for the pair $`\theta,\bar\theta`$ the fibers are simple, by conjugation to the seventeenth power. Those two exceptional values are fixed with multiplicity seventeen, still prime to three and five. Let $`0\le r\lt q`$ represent $`-2\sum_f w_f\bmod q`$. Apply the character estimate to

```math
 D^r\prod_{f:w_f\ne0}\widehat f^{w_f}.
```

This is monic and has a root of multiplicity nonzero modulo $q$ on every selected column. Off the poles the character equals one by the annihilator test and the choice of $r$. At a pole it is zero if $`r\ne0`$ and otherwise one since every $`\widehat f`$ there equals $`P^2`$ and $`q\mid 2\sum_f w_f`$. There are at most $`34t+16`$ distinct roots, so

```math
 Q-16\le (34t+15)\sqrt Q .
```

Integrality gives $`34t\ge\sqrt Q-15`$. Since $`\sqrt Q\ge1024`$, this implies $`t\ge30`$ and the stated strict bound.

In both cases $`|A|\le(Q+16)/17`$. The simultaneous-zero lower bound is at least $`(Q-1)(3Q-224)/510`$, greater than $`W+1`$ for every size used here. The one-prime output fractions remain below one half and the new reserve lengths are positive. At the first size this version uses 61,680 rows. This comparison is a proof about altered tables. It adds no compiler or physical replay and makes no assertion of equal multiplicities for old covers.
