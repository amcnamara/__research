# How the forced sign varies with the active affine constants

December 16, 2026. QBIAS, family 947. This test applies **directly to a returned sign**. There is no witness extraction, no requirement to report a candidate or an acceptance flag, and no restriction on the workspace. The hash matrix, the mask and the polarity can all affect the choice of the starting state and of the entire circuit.

Use the [original activation and force law](one-witness-from-the-average-over-forced-histories.md#one-activated-input). For a test take $k$ disjoint triples of literals. Impose exactly one true literal per triple by the five proper clauses forbidding the other patterns. The signs and names may be arbitrary. A source word is easy to get. We need the correct answer at the **supplied** history.

Hold everything except the active right side $b$ fixed. Write the mean response at $b$ as $`\langle\psi,F(b)\psi\rangle`$, for a unit vector independent of $b$ and an observable of norm at most one. For example $`F(b)=C_b^* Z C_b`$ for a reversible implementation with measured answer sign $Z$. Include purification, any control state, discarded outcomes and the real inverse. We give the test even more freedom by allowing arbitrary $F$ at fixed external data, without a time charge in the lower bound. Define the ordered derivative

```math
 (\partial_c F)(b)=F(b+c)F(b)^*.
```

Say it has degree at most $r$ here if **every** iterated derivative of length $r$ is a constant contraction as a function of $b$. At zero this requires $F$ itself constant. Only translations of the active constants are tested. This is a property of a representation of the response, independent of how many gates implement it.

**Necessary condition.** Suppose this degree bound holds uniformly at each size. To have inverse-polynomial absolute correlation conditional on forcing on these products, one needs

```math
                  2^r=\Omega(k/\log k).                           \qquad (1)
```

For example, at $`k=2^{22}`$ the conditional correlation in absolute value is below $`2^{-67}`$ for $`r=8`$. This is an arithmetic bound for that size. No circuit on millions of triples was simulated.

The result includes arbitrary mixtures selected independently of $b$ after seeing the other public fields. For a fixed circuit receiving $b$ in basis inputs, absorb the initial write into the observable, $`F(b)=X^b O X^b`$, where $`X^b`$ toggles those inputs. Membership of $O$ in level $r$ of the Clifford hierarchy suffices for the derivative condition, even on an arbitrarily large joint system. Each derivative then conjugates the corresponding group commutator by the same toggle. Grant [Bu, Gu and Jaffe, version 2, Definition 18 and Proposition 22](https://arxiv.org/pdf/2508.15908v2#page=9). For a circuit $C$ with $`O=C^* Z C`$ one must check the **observable** or use the hierarchy condition on $`C^*`$ to send the Pauli into the level below. A large degree can be inexpensive. There is no unrestricted circuit lower bound here.

## Prepared state and trace

The standard scalar comparison is [Viola and Wigderson, Lemma 2.3](https://theoryofcomputing.org/articles/v004a007/v004a007.pdf#page=10). The [quantum direct inequality, Theorem 8](https://arxiv.org/pdf/2508.15908v2#page=6) uses normalized Hilbert–Schmidt overlap. [Jamneshan and Ünal, Theorem 2.1](https://arxiv.org/pdf/2606.16862#page=7) relates that uniformity norm to a matrix-valued functional. We need a particular initial vector, with translations on only some wires. A small exception in normalized trace can cover the whole actual input. We give the operator calculation.

For a real function $g$ of the active constants define $`M_0(g)=|\mathbb E g|^2`$ and $`M_{j+1}(g)=\mathbb E_c M_j(\partial_c g)`$. Thus $`M_r`$ is the usual $`2^{r+1}`$-th power of the Gowers norm of order $`r+1`$. Expanding gives the average of the product of $g$ on a random affine cube of dimension $`r+1`$, including repetitions. All its coefficients, constant and linear, are independently uniform.

For $F$ as above and $`L=2^{r+1}`$,

```math
             \|\mathbb E_b g(b)F(b)\|_{\rm op}^{L}\le M_r(g).
             \qquad (2)
```

At zero this is immediate. At a step put $`A=\mathbb E_b g(b)F(b)`$. Then

```math
 \|A\|^2=\|AA^*\|
  \le\mathbb E_c\|\mathbb E_b (\partial_c g)(b)(\partial_c F)(b)\| .
```

The order of factors follows by writing the two points as $`b+c,b`$. Apply convexity of the remaining dyadic power and induct. [ForcedSignOrbit.bound](../lean/ForcedSignOrbit.lean) checks (2) for a normed algebra with the C-star identity, including the reindexing and order of the derivatives.

## The actual mask moment

Write $`S\subseteq\mathbb F_2^n`$ for the original solution set, $`W=|S|\gt0`$, $H$ for the $m$ active coefficient rows, $`Q=2^m`$ and $`\mu=W/Q`$. Keep the tag $`E(x)=(1,x,x^3,\ldots,x^{2t-1})`$ and $`t=\max(3,\lceil\log_2(n+1)\rceil^2-1)`$ of the activation. At uniform mask $h$ and polarity $z$, let $`g(b)`$ be zero on unforced questions, and $`(-1)^{z+h\cdot E(x)}`$ at a forced right side, for any $`x\in S`$ in the bucket $`Hx=b`$. This function is used in the proof only. Define

```math
 \mathcal E=\Pr_{x,y,w\ \mathrm{uniform\ in}\ S}[x+y+w\in S].
```

Use independent draws. In particular $`\mathcal E\ge1/W`$. For $`r\ge1`$, **any** $S$ and $`M\ge\max(1,\mu)`$,

```math
           \mathbb E_{H,h} M_r(g)
          \le L/Q+\mathcal E\,\exp(M L).                       \qquad (3)
```

There is no rank promise and no premise on how the circuit depends on $h$ or $H$. Only $g$ enters the right side of (2).

Here is the count. Index the cube by $`v\in\mathbb F_2^{r+1}`$, with right sides $`b+C v`$ for independently uniform $`b,C`$. The chance of a repeated vertex is at most $`(L-1)/Q`$ by a union bound on the nonzero kernel vectors of $C$. Suppose now all the buckets are distinct and nonempty. At each vertex pick a representative. The mask must annihilate the span of all pair differences of tags within each bucket. Its signed product averages to zero unless the sum of the representative tags lies in the sum of those difference spaces. Indeed this is one character restricted to the common annihilator. The polarity cancels since $L$ is even.

For a nonzero average we therefore have odd subsets at **every** vertex with total tag sum zero. Take the representatives and toggle the chosen pairs. Because $`E(x)`$ includes $x$ linearly, all chosen $x$'s sum to zero. So do their appended vectors $`(1,v)`$, since all vertices occur oddly and $`r+1\ge2`$. For this proof of (3) take $`r\ge1`$. For $`r=0`$ we may always use $`r=1`$ instead.

A smallest dependent subfamily of the augmented rows $`(x,1,v)`$ has even size $`l\ge4`$, consists of distinct words, and has rank $`l-1`$. For these particular words and vertices the equations $`Hx=b+Cv`$ cost exactly $`Q^{-(l-1)}`$ over $`H,b,C`$, without conditioning on no repetitions. Count ordered choices, then divide by $`l!`$. There are at most $`L^l`$ vertex choices. At most $`\mathcal E W^{l-1}`$ word choices sum to zero. In fact for $`l\ge4`$ even and $`\phi(a)=\mathbb E_{x\in S}(-1)^{a\cdot x}`$, the return probability for $l$ independent draws is $`\mathbb E_a\phi(a)^l\le\mathbb E_a\phi(a)^4=\mathcal E/W`$. This count can include coincidences but we apply the rank probability only to the minimal, distinct configurations. Summing gives

```math
 \mathcal E \sum_{l\ge4} \frac{L^l\mu^{l-1}}{l!}
 \le\mathcal E\,\frac{\exp(M L)}{M}.
```

This proves (3) in the stated positive-degree range. Counting all possible linear dependence spaces would cost exponentially in the square of the tuple length. One minimal relation is enough.

## Avoiding a polynomial loss at wide buckets

We need the first-moment estimate on the *small* buckets even at widths where the **mean** load is large. Grant the [second and fourth moment tests in the archive](recovering-in-the-requested-one-hot-bucket.md). [Linear Hashing Is Poissonesque, Theorem 4](https://arxiv.org/pdf/2610.34750#page=5) controls all buckets of an arbitrary set above mean load of order $`\log Q`$. On the product below $`\log Q`$ may be linear in $k$, and we need just one random bucket already at logarithmic load in $k$, with much smaller failure probability. Here low additive energy gives this change of scale.

Let $`1\le j\le t`$ be an integer. When $`\mu\ge16j`$, the forcing probability conditional on the width is at most

```math
            2^{1-j}
           + 2e^j(2j)!\left(\frac4{j\mu}\right)^j
           + 2^{j^2+6j}\mathcal E .                             \qquad (4)
```

Let $X$ count the survivors, and $Y$ be binomial with $W$ trials of rate $`1/Q`$. For $`1\le l\le2j`$ expand their raw moments over ordered tuples with repetitions. If the distinct augmented words $`(x,1)`$ are independent then their joint probabilities agree, including on repeated tuples. Otherwise, for tuple rank $a$, the actual joint probability is $`Q^{-a}`$, which dominates the independent value.

Choose $a$ positions spanning the rest. There are at most $`2^{a(l-a)}`$ lists of coefficient vectors. Some nonbasis word distinct from all basis words has to be an odd sum of at least three of them, by its last coordinate. Fix one such coefficient from the list. Counting freely even dependent choices at the basis positions, the chance that this odd sum belongs to $S$ is at most $`\mathcal E`$ by the same even-moment calculation. Thus

```math
 0\le \mathbb E X^l-\mathbb E Y^l
 \le \mathcal E\sum_{a=1}^l {l\choose a}2^{a(l-a)}\mu^a
 \le 2^{l+l^2/4}\mathcal E\,\mu^l .
```

The difference in centered moments at order $`2j`$ in absolute value is at most $`2^{j^2+4j}\mathcal E\mu^{2j}`$ by expansion. At $`s=\sqrt{j/\mu}\le1`$, both signs of the binomial exponential moment satisfy

```math
 \mathbb E\exp(\pm s(Y-\mu))
 \le \exp(\mu(\exp(\pm s)-1\mp s))\le e^j .
```

Take the term at order $`2j`$ in the sum of the two exponentials, and use the centered comparison at cutoff $`\mu/2`$ by Markov. This gives the last two terms of (4) for the lower tail. On its complement $`X\ge j`$. Any $j$ distinct tags are linearly independent by the [odd power sum argument](one-witness-from-the-average-over-forced-histories.md#every-point-of-a-small-affine-hull). More explicitly an XOR zero on at most $`2t`$ distinct words forces all power sums from zero through $`2t-1`$ to vanish, by squaring and the initial coordinate. The Vandermonde matrix rules that out. Agreement on just $j$ words has mask probability $`2^{1-j}`$. This proves (4).

## The hierarchy price

On the one-hot product $`n=3k`$, $`W=3^k`$ and $`\mathcal E=(7/9)^k`$ by counting 21 additive quadruples per letter. Let $`a=\ln(9/7)`$. Suppose along a subsequence $`L=o(k/\ln k)`$ and set

```math
             j=\min\left(t,\left\lfloor \frac{ak}{32L}\right\rfloor\right).
```

Then $`j/\ln k\to\infty`$ and $`j=O(\ln^2 k)`$. Above mean load $`16j`$, (4) is smaller than any inverse polynomial. For its middle term use Stirling or $`(2j)!\le (2j)^{2j}\exp(-2j+O(\log j))`$. At other widths take $`M=16j`$ in (3). The bound is $`\exp(-\Omega(k))`$ since $`L/Q\le16Lj/3^k`$.

Apply (2) **before** averaging over the external fields. By concavity the contribution in absolute value at a small-load width is at most $`\exp(-\Omega(k/L))`$. This includes a mask-dependent choice of the circuit. The large-load estimate uses only the true response magnitude bound one. Average over the actual width distribution and divide by the [forcing probability](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced), at least $`3/(32q)`$ for $`q=2^{\lceil\log_2(n+2)\rceil}`$. The conditional advantage in sign units is negligible, contradicting the required inverse polynomial. This proves (1). The same proof works for any source family with $`-\ln\mathcal E=\Omega(n)`$, replacing $`ak`$ by a linear lower bound there and using $`W\ge1/\mathcal E`$.

For the numerical claim use $`j=96,\ L=512,\ q=2^{24}`$. On small loads $`L/Q+\mathcal E\exp(16jL)\le 2\cdot2^{-117L}`$ using $`2(7/9)^3\lt1`$ and $`e\lt11/4\lt2^{3/2}`$. On large loads the last two terms of (4) are each below $`2^{-115}`$ by direct integer comparison. Even adding these two bounds after taking the $L$-th root on the small-load side, the conditional result is below $`2^{-67}`$.

There is also a gate consequence. At small loads one may express the expectation as a linear combination of degree-bounded responses and multiply the estimate by the sum of absolute coefficients. For a unitary Clifford and T circuit reading the public constants on basis wires, pulling one measured Pauli back through a Clifford permutes Paulis up to signs. Each T or inverse T splits one Pauli into at most two with absolute sum at most $`\sqrt2`$. Each Pauli has degree at most one here. With $`o(k)`$ such gates uniformly, (2) and (3) at $`L=4`$ still give exponentially small contribution at these loads. Use $`j=t`$ and (4) on the other widths with the original output. Inverse-polynomial signed advantage requires $`\Omega(k)`$ T gates in this model. Any computation using $b$, including ordinary nonlinear preprocessing of the trial, must be included. No corresponding lower bound on circuits chosen *after* a free nonlinear read of $b$ follows.

## Distinctions and tests

* **Prepared input.** In the [replay](../experiments/measuring_the_forced_sign_on_affine_cubes_of_right_sides.py), a genuine three-block mask makes all eight right sides forced and realizes a negative sign only at the all-ones input. An order-two Clifford reflection with noncommuting translates gives norm $`0.559016994`$ to the displayed precision and its optimizing input attains that value. The third cube moment is $`11/32`$. On a spectator of dimension $`65536`$, apply a diagonal lookup of the exact sign controlled on spectator zero only, multiplying the answer Pauli. It has perfect correlation on the initialized spectator and normalized squared Hilbert–Schmidt distance $`1/131072`$ from the constant answer observable. Enlarging that spectator makes the distance arbitrarily small. A normalized trace approximation cannot be substituted in (2).
* **Mask dependence.** At two blocks the replay enumerates all 512 sign patterns on the nine words and checks the actual moments through dimension four, allowing empty, mixed and repeated vertices. It separately checks 32, 1,024 and 32,768 matrix and constant settings at widths one through three. The first excess over the independent factorial moment occurs at order four. At five triples a five-dimensional cube has 31 singleton buckets and one double. One choice of representatives forms an affine flat. The actual tag rank there is 31, rising to 32 on adding the extra word. The signed mask moment is $`1/2`$. The checks of the extra word use both trial signs at 19,197 names. Dropping dependent cubes is unsafe.
* **Dependence on the source.** If the solution set is an explicitly recoverable affine flat, elimination at the supplied rows gives an affine choice $`x=L b+u`$ on attainable $b$, which can be extended to all $b$ before computing the answer. No test for attainable $b$ is needed in the response. This covers, for instance, disjoint signed triples requiring all three literal values equal. Frobenius is linear, so each power $`x^i`$ has Boolean degree at most the binary weight of $i$. The answer has degree $`O(\log t)=O(\log\log n)`$ in the right side, and its sign has constant multiplicative differences at that order. Reversible elimination, field computation, conditional sign and full inverse are polynomial, even on empty buckets. The signed correlation on forced histories is one. Here $`\mathcal E=1`$.

The first two comparisons are finite controls. The operator estimate has a [Lean proof](../lean/ForcedSignOrbit.lean), and the combinatorial estimates and activation transfer have the arguments above. What remains missing is a usable high-degree operation on the public clauses, or another unrestricted construction. This is a restriction on the proposed sign computation. Neither class objective follows.
