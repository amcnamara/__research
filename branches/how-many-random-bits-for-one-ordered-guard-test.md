# How many random bits for one ordered guard test?

The [ordered search](one-affine-guard-per-bit-with-logarithmically-many-readouts.md) can use $`m-\log_2 m+O(1)`$ fair bits for one target on $m$ flags, with miss probability at most $`1/4`$ on every feasible input and no false witness. This uses field elements of $`O(m+1)`$ bits. An alternative with logarithmic field degree uses $`(1+\varepsilon)m+o(m)`$ random bits for any fixed positive $`\varepsilon`$. Both keep the order supplied and change only the activities in the group products.

The first bound has an exact optimality statement **for all Boolean tests** under one field evaluation with activities chosen independently of the test. The class includes arbitrarily long sums of products on free flags. How few bits suffice for a short list of affine readouts on ordered guards remains open.

## A direct count from the enabled flags

Number the flags from zero in their supplied order. Each guard $`g_i`$ is affine on later flags. A word $x$ may place a one only on the enabled set $`E(x)=\{i:g_i(x)=1\}`$. For the linear part $B$ of the readouts absorb the constants into the target $t$. Write $`P_t`$ for the binary multilinear response in the activities $T$. An independent expression for it is

```math
 P_t(T)=\sum_{\substack{x\ \mathrm{legal}\\ Bx=t}}\ \prod_{i\in E(x)}(1+x_i+T_i).
```

Indeed the Boolean controls $z$ give $`x_i=z_i g_i(x)`$ in descending order. Every legal word fixes the controls on exactly its enabled set. Its summand is the indicator of that whole control subcube on Boolean arguments. These subcubes are disjoint, so a nonempty fiber always gives a nonzero polynomial. The degree is at most the largest enabled count in the fiber. By multilinear uniqueness the sum agrees with the product interpolation at [fa897b21f](../experiments/one_guard_readouts_by_binary_group_products.py) for every field specialization, including cancellations.

To check a backtrace, restrict this sum to words with the current suffix and drop all factors at that suffix. At an enabled bit, the current value interpolates the two restricted sums at zero and one. If nonzero, choose zero when its restricted sum is nonzero and one otherwise. Disabled bits can only be zero. This establishes every physical choice without dividing by an activity, even when the activity is zero or one. The final residual is one and the actual outputs equal the target. The same argument works for the sum of any number of products of truth indicators sharing the same activities. The Boolean target then means odd parity of the products.

For independent uniform activities in a field of size $q$, a nonzero multilinear response of total degree $D$ survives with probability at least $`(1-1/q)^D`$. Split off a variable in a top monomial. Its leading coefficient survives with probability at least $`(1-1/q)^{D-1}`$ by induction, and then just one value kills the polynomial. Constants give the base case. Require the first flag to be one, let each flag read its successor and enable the last unconditionally. Only the all-ones word contributes and the product of all activities attains the bound. Uniform marginals alone fail. Two free bits with required parity one give $`T_0+T_1`$, so copying an activity loses both legal words on every draw.

## Logarithmic field degree

Partition the $m$ controls into consecutive blocks of lengths $`b_j`$ at most $b$, all full except possibly the last. In each block use the successive squares of a fresh uniform field element, starting with the element itself. Each squarefree monomial gets its own exponent tuple, since each exponent records a subset in binary. The total degree is at most

```math
 H=\sum_j(2^{b_j}-1).
```

Take the least power of two $`q\ge\max(2,4H)`$. The probability of a zero is at most $`H/q`$. Indeed, taking a leading coefficient of degree $u$ in one variable leaves total degree at most $`H-u`$ in the others, and a surviving coefficient permits at most $u$ roots in the chosen variable. This argument iterates. The bit cost is $`\lceil m/b\rceil\log_2 q`$. With $`b=\max(1,\lceil(\log_2 m)/\varepsilon\rceil)`$ for positive $m$, the field degree is at most $`b+\log_2\lceil m/b\rceil+3`$, giving the stated cost. The polynomial search for a binary irreducible by trial division in the original implementation still applies for fixed $`\varepsilon`$. With no flags no draw is needed.

## One seed in a larger field

Choose a nonnegative integer $a$ to request failure at most $`2^{-2-a}`$ per attainable target. Set $d$ to the least power of two at least $`2(m+a)+6`$, and set

```math
 w=\left\lfloor\frac{2^m-1}{d}\right\rfloor,\qquad
 r=\begin{cases}0&w=0,\\[0pt]\lceil\log_2 w\rceil+2+a&w\gt0,\end{cases}
 \qquad L=2^r .
```

Choose uniformly from $L$ elements of $`\mathbb F_{2^d}`$ on distinct full Frobenius orbits, via the construction below. At element $u$ take $`T_i=u^{2^i}`$. By the binary mask argument above each nonzero response becomes a nonzero univariate binary polynomial of degree at most $`2^m-1`$. If an element is a root, so are all its successive squares. At most $w$ of the $L$ seeds can fail. For fixed $a$ the draw takes the claimed number $r$ of fair bits. At $`w=0`$ one deterministic point works, including the empty system. With $`a=k`$ one forward calculation retains all attainable outputs of $k$ bits simultaneously except with probability at most $`1/4`$, by the union bound. Absent outputs always stay absent. A zero on a particular trial is inconclusive in general.

### Constructing the field and points

Use a tower starting at the binary field with $`\beta_1=1`$. From degree $h$, adjoin $Z$ and specify the next element by

```math
 Z^2+Z=\beta_h,\qquad\beta_{2h}=Z\beta_h .
```

Inductively $`\beta_h`$ has absolute trace one. The left side has trace zero on the old field, so the equation is irreducible there. The other conjugate is $`Z+1`$, hence the relative trace of the new element is $`\beta_h`$, proving the induction. In low and high halves an element is $`A+BZ`$. Multiplying by $`C+DZ`$ gives halves $`AC+\beta_h BD`$ and $`(A+B)(C+D)+AC`$, costing four half-size products and linear bit work. The high basis bit represents the chosen trace-one element throughout.

Let $`\sigma`$ denote squaring. The successive $d$ conjugates of $`\beta_d`$ form a binary basis. To see this put $`N=1+\sigma`$ on the binary vector space. Since $d$ is a power of two,

```math
 N^d=0,\qquad N^{d-1}\beta_d=\sum_{j=0}^{d-1}\sigma^j\beta_d=1.
```

The sum identity follows by dividing $`(1+X)^d=1+X^d`$ by $`1+X`$ as polynomials. In a dependence among the first $d$ powers of $N$ applied to $`\beta_d`$, take the smallest participating exponent $i$ and apply $`N^{d-1-i}`$ to contradict the displayed equality. Passing to the conjugates is a triangular change of basis.

In this basis $`\sigma`$ acts by cyclic rotation. Write the normal coordinates high bit first as

```math
 1\,0^{d-r-2}\,1\,s,\qquad s\in\{0,1\}^{r}.
```

Here $`d-r-2\gt r`$, using $`r\le m+2+a`$. There is exactly one longest cyclic gap of zeros, so any rotation giving another string in the list must match its initial one to the initial one. Thus the rotation is trivial and the seeds coincide. This gives exactly $d$ disjoint points per seed, with no rejection sampling.

The [implementation](../experiments/a_short_fair_clock_for_ordered_guard_syndromes.py) sets up the tower, generates the normal basis, forms the chosen point and computes the activities by squaring. It uses $`O(d^2)`$ bit work per multiplication with the elementary recursion above, and $`O((d+m)d^2)`$ bit work for setup and activities. A joint forward pass and one descending witness still take $`O((1+m+E)4^k)`$ field operations after parsing, where $E$ counts dependencies. Each additional witness pays its own descent. No table of all seeds is built. The [earlier orbit argument](testing-rigidity-of-paired-affine-observations-on-growing-cubic-charts.md) used distinct orbits to separate slopes on a given field. Here we need a uniform choice of many full orbits and a field construction that avoids an exponential [scan of moduli](../experiments/artin_schreier_interfaces.py).

## Exact limitation of this model

Consider all Boolean predicates on $m$ free flags, represented by arbitrary binary sums of squarefree monomials, each a product of at most $m$ affine tests. Allow any fixed list of $L$ tuples of activities in a binary field of degree $d$, one per equally likely tape value. The list is independent of the predicate. The procedure tests the multilinear response once and stops on a zero.

Every seed imposes at most $d$ homogeneous binary linear constraints for vanishing of the response on the $`2^m`$ coefficients. Requiring vanishing on any $`\min(w,L)`$ seeds still leaves a nonzero coefficient vector. Its Boolean predicate is nonzero by interpolation, so it has a witness and the procedure misses with probability at least $`\min(1,w/L)`$. The orbit construction attains this guarantee exactly. For those points, a particular worst test comes from multiplying the monic linear factors for all conjugates of the first $w$ points. The factors are permuted by Frobenius, so the coefficients are binary. Replace each exponent by the corresponding squarefree monomial. This witness to sharpness can have an exponentially long description in $m$. The argument does not give a lower bound for systems with just logarithmically many readouts, for predicate-dependent seeds, or for methods using other information about the test.

## Signed checks

Run `python3 -B experiments/check_all_ordered_syndromes_by_summing_enabled_flag_words.py` at `46cf16a98`. The [checker](../experiments/check_all_ordered_syndromes_by_summing_enabled_flag_words.py) uses a fixed four-element multiplication table and sums directly from legal words, independently of the group convolution and its reverse updates.

| Ordered guard lists | Linear output lists | Targets | Attainable | Nonzero evaluations and checked backtraces |
|---|---|---:|---:|---:|
| All 64 on three bits | All 64 ordered pairs | 16,384 | 9,415 | 408,448 |
| All 1,024 on four bits | Masks 5, 10 and 15 | 8,192 | 3,312 | 507,904 |

Both rows run through every tuple of field activities. The forced chains at the original field size returned the unique word on $`3/4`$, $`49/64`$ and $`3375/4096`$ of all tuples through three flags. Repeating one activity in the two-bit parity test failed on all eight draws. The large-field tests checked trace, basis rank, all orbit positions and all seeds on two reconvergent lists through ten flags, with direct monomial comparisons and dependent readouts. At eight flags, degree 32 and five random bits, the 99-term annihilator of degree 224 lost exactly seven of the 32 seeds. The remaining 25 yielded checked words. On a 192-flag chain the three implementations consumed 1,920, 360 and 185 bits respectively on the tested tape. These checks cover a supplied order and word verification. Recovering an unknown order and solving arbitrary SAT remain separate questions.
