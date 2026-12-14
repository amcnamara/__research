# A paired syndrome row at exact physical weights

Use the [public default on the order-20 regular matrix](one-row-of-a-paired-prism-address-with-a-public-short-lift.md) at `56538e61`. All weights below count physical bits, including the two cores, long chains, free pairs and pad. Write $t=N/8$. The new distribution is uniform on **distinct** first addresses

```math
 I_{a,b}(\sigma)=\{Mx:\ |x|=a,\ \exists y,\ |y|=b,\ My=Mx+\sigma\}.
```

A public word $`v_0`$ of weight $`j_0\lt t`$ gives the shift $`\sigma=Mv_0`$. Both prescribed values of the protected bit are permitted. Put $`\epsilon=|\sigma|\bmod 2`$.

**Claim.** At every integer $`\lceil j_0/2\rceil\le r\le t`$, take $`(a,b)=(r,r-\epsilon)`$. One can give an address and both representatives publicly. Nevertheless the designated original row has mean $1/2+o(1)$ on NO and at most $37/128+o(1)$ on YES. Sampling even this row within $1/10$ in total variation in polynomial time on the generated family is equivalent to SAT in RP or BQP in the corresponding model. The conclusion holds uniformly in the specified radius, including the smallest one. The full address has the same transfer.

The opposite parity leaves no pair. Even some feasible weights lose the signal completely. For $`(a,b)=(j_0+1,1)`$ the row mean tends to zero on both sides.

## Which shifts are odd?

The three ones per column give $`|Mz|\equiv |z|\pmod2`$. Thus the sum of the requested weights must have the parity of the shift. On the actual growing matrix, [`ExactRegular.ones`](../experiments/regular_three_check_amplification_of_binary_tensor_triples.py) puts the target on both copies of the core. Every other check has zero right hand side. Consequently **both** protected signs give even shifts and use $(t,t)$ at the outer radius. The weight parity of the 40-site comparator depends on its protected sign.

To obtain the odd case on the very same growing matrix, toggle the first circulant site of the public word and XOR its column into the shift. The circulant is disjoint and has positive length. Each original short construction used a zero pad, so its known lift gains one, still below $t$. Projecting any admissible displacement to the core still gives the identical normalized target and every charge on a tested triple remains the same. The protected coordinate is untouched. The kernel is unchanged. This gives $(t,t-1)$ with either protected sign. The argument below covers the original and the modified right hand sides.

For the promised pair set $x$ on $`\lceil j_0/2\rceil`$ support sites of $`v_0`$ and $`r-\lceil j_0/2\rceil`$ sites off its support, using the first available indices. The remaining columns suffice since $`j_0\le2r`$ and $`2r\le N`$. Set $`y=x+v_0`$. The weights are exactly $`r,r-\epsilon`$ and the observed shift row is zero. The zero address of the old ball test need not supply this example.

## Cost of the central layer

Fix any displacement $v$ with $`Mv=\sigma`$ and $`j=|v|\le2r`$. Its parity is $`\epsilon`$. Writing $i$ for the ones of $x$ on its support and $h$ for the ones outside, the two endpoint weights are $i+h,j-i+h$. The prescribed weights force

```math
 i=\lceil j/2\rceil,\qquad h=r-\lceil j/2\rceil,\qquad
 L_r(j)=\binom{j}{i}\binom{N-j}{h}.
```

Among all exact endpoint weights at most $r$, this term is maximal. The first factor is central, and every admissible outside count is at most $`h\le(N-j)/2`$. Thus the whole two-ball count for this displacement is at most $`(r+1)^2 L_r(j)`$.

Set $D$ to the minimum weight with syndrome $`\sigma`$, and $`b_0`$ to the physical nullity. In the registered family $`b_0=o(N)`$. With binary entropy in bits, put

```math
 u_j=\frac{r-j/2}{N-j},\qquad C_j=j+(N-j)h_2(u_j).
```

On one minimum displacement, [the rounding estimate at `79b02328`](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#exponential-rate-with-finite-errors) gives $`L_r(D)\ge 2^{C_D}/(N+1)^3`$. Indeed the lower term there splits the support in the opposite orientation at odd weight, with the same two binomial coefficients. There is a loss at most $N+1$ per coefficient by the binomial mode bound and a further factor $N+1$ to round the outside count down by half. At $D=2r$ there is no outside cost. At most $`2^{b_0}`$ representatives map to one address, giving

```math
 |I_{r,r-\epsilon}(\sigma)|\ \ge\ 2^{C_D-b_0}/(N+1)^3.
```

This uses the full matrix. Collapsing two identical columns to a single parity site can change exact weight by two.

## The named check at the smallest and largest radii

Use [the independent entropy comparison, equation (1)](one-entropy-budget-for-a-paired-row-with-many-short-lifts.md#fix-the-bias-using-the-minimum-displacement) at `2b848d3a`. It is enough that $`D\le2r`$, even though the original public word could be heavier than $r$.

Choose a uniform distinct first address and any compatible $X,Y$ of the required weights. Write $V=X+Y$ and $`J=|V|`$. Because $X$ determines the first address and $V$ has at most $`2^{b_0}`$ possible values, the preceding central count gives

```math
 H(X\mid V)\ge C_D-A,\qquad A=2b_0+3\log_2(N+1).
```

For each $v$, let $`\mu_v`$ have independent fair bits on its support and common bias $`u=u_D`$ elsewhere. If $D=2r$, every feasible displacement has weight $D$ and every compatible $X$ is zero off its support. Its probability under $`\mu_v`$ is exactly $`2^{-D}`$. In particular the expected conditional divergence in bits is at most $A$, and $J-D$ vanishes.

Otherwise $`0\lt u\le1/8`$. There are at most $r-J/2$ ones outside the support. The surprise calculation in the cited equation gives

```math
 -\log_2 \mu_V(X)\le C_D-\kappa(J-D),\qquad
 \kappa=-1-\tfrac12\log_2(u(1-u))>1/2.
```

Taking the expectation and subtracting conditional entropy gives a bound covering both cases,

```math
 \mathbb E_V D_{\rm KL}^{(2)}(P_{X\mid V}\parallel\mu_V)+\tfrac12\mathbb E(J-D)\le A .
```

There are $m=kw$ disjoint measured triples with $`m/N\to1/1027`$. On NO every admissible displacement has mode one by the absent-label bound of the parent, since $`2r\le2t`$. On YES a genuine alternative gives $`D\le(e+o(1))N`$, with $`e=(1024/1027)(649/2^{20})`$. Even with the modified pad, mode one costs at least $2kw$. Hence $`\Delta=2kw-D`$ is linear and positive on YES and the probability of this mode for the chosen pair is at most $`2A/\Delta`$.

The reference makes the $m$ parities independent. Each triple of $v$ in mode one is $110$, giving reference parity mean $f(v)=1/2$. In mode zero the triple is $000$, giving $`f(v)=(1-(1-2u)^3)/2\le37/128`$. By [the single-test divergence bound](one-entropy-budget-for-a-paired-row-with-many-short-lifts.md#a-single-original-test), the sum of the expected squared discrepancies between conditional row means and $f(V)$ is at most $A/2$. Thus the expected empirical mean differs from $`\mathbb E f(V)`$ by at most $`\sqrt{A/(2m)}=o(1)`$. No symmetry of the chosen lifts is used.

Exchange the sites of any two observed triples coordinate for coordinate. The permutation preserves each individual weight and fixes the kernel pointwise and the displayed shift word, including the extra pad site when used. Hence the [induced exchange](../lean/PairedPrismRowSymmetry.lean) permutes the **exact** ordered address set with each arm in its own shell. The first observed row has the same mean as the empirical average. This proves the claim. With $1/256$ tolerance on the asymptotic means and $1/10$ further sampling error, the threshold $101/256$ has margin at least $1/640$ on each side.

For the decision reduction choose any of these computable radii, use the displayed pair, repeat the row test independently and pad away the fixed initial range. A classical bounded-error decision gives RP by choosing an extension at each variable with amplified accuracy and checking the final assignment. Quantum decision gives BQP. For sufficiency, [the projected sampler](one-batch-for-distinct-paired-syndromes-under-rare-pins.md#hash-the-outputs-and-verify-the-lifts) applies to the two literal weight equalities in the witness predicate. Its exact expected-time version can be truncated at twenty times its mean bound for a polynomial clock and variation error at most $1/20$. There is no assumption that a ball decoder recovers the prescribed weights.

## Positive but unbalanced weights

Take $`(j_0+1,1)`$, which is legal for large instances. For every site $i$ off the support of $`v_0`$, use $`y=e_i`$ and $`x=v_0+e_i`$. A column occurs at most three times since each of its rows has only three incidences. Thus at least $`(N-j_0)/3`$ distinct first addresses occur. The observed shift bit is zero. To light the first row the singleton $y$ must lie at one of just three positions. Consequently the marginal on either side is at most $`9/(N-j_0)`$, even allowing every possible alternative lift. This defeats this row test for these weights. It does not bound information elsewhere in the address.

## Finite checks

[Exact enumeration](../experiments/check_one_paired_syndrome_row_on_exact_weight_shells.py), `99e0e444`. Use both unchanged 40-site matrices and both public words from `e3702bc1`. Each row below gives the fraction with the first observed bit set, with unreduced counts.

| Source | Mark | Weights | Distinct addresses | Ordered word pairs |
|---|---|---|---|---|
| NO | 0 | 5, 5 | 27,436 / 43,962 | 33,970 / 54,060 |
| YES | 0 | 5, 5 | 57,870 / 176,750 | 82,820 / 244,530 |
| NO | 1 | 5, 4 | 3,569 / 6,115 | 4,157 / 7,105 |
| YES | 1 | 5, 4 | 6,936 / 26,679 | 10,169 / 36,365 |
| NO | 0 | 5, 1 | 3 / 39 | 3 / 42 |
| YES | 0 | 5, 1 | 3 / 39 | 6 / 78 |

All 14 balanced tests from the smallest admissible radius through five retain a $1/10$ margin at the small threshold $9/20$. The check reversing the second endpoint's parity gives an empty set each time. The script also checks maximality of 3,290 central counts through length 160. No uniform draw on a large SAT image was assumed or generated.

[Lean check](../lean/AlignedPairedPrismShell.lean), `49c760bd`. The declarations `fill` and `central` construct the public pair. Applying `boundary_parity` to the transpose gives `parity`. Reusing `wellDefined` gives `exchange` at two prescribed weights. In a fresh directory compile `ShortParityBoundary`, `ShortParityCriterion`, `ShortParityTernaryRadius`, `PairedReachedSyndromes`, `PairedPrismRowSymmetry` and `AlignedPairedPrismShell` in order, using each corresponding `.lean` file and `LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o Name.olean Name.lean`. Lean 4.19.0 reported `propext` and `Quot.sound` for all four, and `Classical.choice` additionally for `parity`. The entropy, rate and sampling conclusions are mathematical arguments.
