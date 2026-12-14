# How many weighted translations does one quadric pin require?

**Every affine cut of the following binary quadric has exactly one side with degree-preserving extensions.** For that side the least possible degree of the translation weights is $r$. Every explicit list needs at least $`2(2^r-1)`$ distinct shifts. There is a short operator specifying weights of the optimal degree. The other side has an extension defect of $`2^r`$ at degree $r$ alone.

Take $`r\ge1`$, and work in the Boolean ring over the binary field. The equation on $`2r+2`$ bits is

```math
 a Z+Q(X,Y)=1,\qquad Q(X,Y)=\sum_{i=1}^r X_iY_i.
```

The result applies also after arbitrary invertible affine changes. This is a cost of the explicit [weighted restriction certificate](keeping-the-degree-when-a-public-bit-has-several-repairs.md#the-moment-test) of `bf5436c84`. One solution to the displayed equation is immediate. The argument places no restriction on choosing a word directly, pinning a whole block or using a different certificate. The two derivations of the same upper operator by 0321 and this independent review are counted once.

## The precise extension condition

Call the desired child the target and the other child the source. Use common tail coordinates $x$. For each distinct translation $v$ let $`w_v(x)`$ be its parity weight. A participating shift must send each source solution to a target solution. On the **whole tail cube** impose

```math
 m_\varnothing=1,\qquad
 m_S(x)=\sum_v w_v(x)\prod_{j\in S}v_j,\qquad
 \deg m_S\le |S|-1\quad(S\ne\varnothing).
```

For $`Tg(x)=\sum_v w_v(x)g(x+v)`$, these identities are equivalent to $`T1=1`$ and $`\deg(Tg+g)\le d-1`$ for every $g$ of degree at most $`d\ge1`$. Expand a shifted monomial. For the converse solve for its full moment after removing the proper-subset terms by induction. Thus a target vanishing polynomial extends at the same degree by adding the source indicator times $`Tg+g`$. It agrees everywhere on the target slice. The parent proves the converse existence with unrestricted weights by filtered bases. The size of the explicit certificate is the issue here.

## A lower bound even with all shifts allowed

Target $a=1$, so the source has $Q=1$ and free $Z$. Write $`v=(p,q,c)`$ in the $X,Y,Z$ order. A shift on a source solution must kill the mismatch

```math
 D_v=Z+c+\sum_i (X_i q_i+Y_i p_i+p_i q_i).
```

For $`A\subseteq [r]`$ write $`X_A=\prod_{i\in A}X_i`$, likewise for $`p_A`$, and use brackets for a square-free coefficient. For every **proper** $A$ set

```math
 f_A=[Z]\sum_v w_v p_A D_v,\qquad
 B(A,i)=[Z X_{A\setminus\{i\}}]\sum_v w_v p_A q_i \quad(i\in A).
```

In the first expression take the coefficient of $Z$ as a polynomial in the remaining variables. Define $B$ also at the full set. By the moments $`\deg f_A\le |A|`$. Indeed terms before extracting $Z$ involve at most two extra shift coordinates, or one extra coordinate and one variable, or $Z$ times the original moment. This also covers the empty set by mass one.

We have $`Q f_A=0`$ because both values of $Z$ are allowed when $Q=1$. Choose $`j\notin A`$. In this product the coefficient at $`X_{A\cup\{j\}} Y_j`$ is exactly $`[X_A] f_A`$. Only pair $j$ contributes, and the degree bound prevents either of its variables from already being present. Hence

```math
 0=[X_A] f_A
 ={\bf1}_{A=\varnothing}+\sum_{i\in A}B(A,i)
       +\sum_{i\notin A} B(A\cup\{i\},i).
```

Here $Z$ supplies the initial unit only for the empty set. The term $c$ has insufficient degree and $`Y_i p_i`$ introduces a forbidden variable. The $`X_i q_i`$ terms supply precisely the first sum, since their moments have degree at most $`|A|`$. The $`p_i q_i`$ terms reach the required degree only for $`i\notin A`$. Summing over all proper subsets cancels every internal edge twice and forces

```math
 \sum_i B([r],i)=1.
```

At least one weight of degree at least $r$ therefore has $p$ all ones and $`q\ne0`$.

For any invertible binary matrix $U$, use $`X'=UX`$, $`Y'=U^{-\mathsf T}Y`$. The translation directions transform linearly and all moment bounds persist by expansion. Taking $U$ sending a chosen nonzero $u$ to the all-ones vector shows that **each** $p=u$ must occur among weights of degree at least $r$. If all such shifts there have the same $q=y$, first replace $Y$ by $`Y+SX+\mathop{\mathrm{diag}}\nolimits(S)`$, with $S$ symmetric and $Su=y$. One choice for $`l^{\mathsf T}u=1`$ is

```math
 S=yl^{\mathsf T}+ly^{\mathsf T}+(y^{\mathsf T}u)ll^{\mathsf T}.
```

This preserves $Q$ by Boolean reduction, but every one of those shifts now has zero second direction, even after applying $U$. This contradicts the full-set sum. Thus at least two high-degree weights with distinct second directions are needed per nonzero first direction.

## A matching degree construction using ordered pairs

Let $`U_i=X_iY_i`$. On pair $i$ take the function basis $`1,U_i,1+X_i,1+Y_i`$. Let $`P_i`$ project onto the last two entries and $`D_i`$ send $`U_i`$ to one and the other three entries to zero. Equivalently, $`P_i`$ on a good pair (product zero) sums the values at the two other good pairs and returns zero on 11. $`D_i`$ sums the four values. Define

```math
 H=\sum_{i=1}^r P_1\cdots P_{i-1} D_i,\qquad
 P=P_1\cdots P_r,\qquad T=I+ZH.
```

Both $P$ and $H$ act on the pair variables only. Each projection preserves the degree filtration. Each $`D_i`$ lowers degree by two. Hence $T$ preserves the leading degree and has the required moments.

On the subspace with prescribed last-two basis choices at some positions and span of $`1,U_i`$ elsewhere, $`I+H`$ toggles the first remaining $`U_i`$ to $`1+U_i`$ by substitution. Multiplication by $Q$ on this subspace sees only the remaining positions. Thus $`I+H`$ exchanges the two parity sectors there. If there are no remaining positions, multiplication by $Q$ is zero. In particular $`Q(I+H)Q=0`$ as operators. For source $Q=1$ and $Z=1$, this says the output row of $T$ can use only points with $Q=0$ (test individual point indicators). For $Z=0$ identity suffices. This gives the required target $`Z+Q=1`$. In the equivalent construction of 0321 shift $Z$ by one throughout and use $`I+(1+Z)H`$ on the shifted input function. The extra translation also preserves leading degree.

For shifts of one pair by the first bit, second bit and both, $`P_i`$ has respective weights $`1+Y_i,1+X_i,X_i+Y_i`$ and no stationary term. This gives degree at most $r$ for every weight of $T$. The pair shifts have nonzero entries along a prefix of arbitrary length followed by zeros. Each occurs. For a nonempty prefix of length $k$, the weight includes $Z$ times the earlier $k-1$ factors and, if $`k\lt r`$, one plus the factor of the last shift. These factors on separate pairs are nonzero functions. The empty prefix gets $`1+Z`$. The total is $`(3^{r+1}-1)/2`$. This proves optimal **degree** and exponential order of list size. The exact minimum list size is not determined.

A recurrence using the first pair gives $`H=D_1+P_1 H_{\mathrm{tail}}`$. This is a linear-size operator description. On a monomial of fixed degree $d$, a nonzero term needs one variable at each earlier pair and two at the pivot, so only the first $d-1$ positions can contribute. Expanding the result costs polynomial time at fixed $d$ including scanning the input. An arbitrary truth table can still have exponential size.

## The opposite side and changes of coordinates

Target $a=0$ requires $Q=1$. Write a vanishing tail polynomial of degree at most $d$ as $`f_0+Z f_1`$. Both $`Qf_i=0`$. On the other side $`Z=1+Q`$ its value is $`f_0+f_1`$. It extends at degree $d$ precisely if that value has a representative of degree at most $d-1$ on the other side, since the difference must be $a$ times such a polynomial. The $`f_1`$ term already qualifies.

Writing $Q$ also for multiplication, the same basis gives $`QH+HQ=I+P+H`$. On any subspace with a remaining pair, toggling that pair conjugates $Q$ to $`I+Q`$. On the all-projected subspace $`Q=H=0`$ and $P=I$. Therefore

```math
 f_0=(1+Q) H f_0+P f_0.
```

The first term equals $`Z H f_0`$ on the other side and costs at most $d-1$ degrees. The second is zero for $`d\lt r`$ and has degree at most $r$ otherwise. At $d=r$ all $`2^r`$ products choosing one of $`1+X_i,1+Y_i`$ per pair vanish on $Q=1$. They are independent modulo lower degree on $a=1$. Set the unchosen variable in every pair to zero and $Z=1$. Only the chosen product retains degree $r$ on the resulting cube. This proves the exact defect and rules out even an unrestricted weighted certificate for this side.

For an arbitrary affine cut write its nonzero linear part as the polar pairing with a nonzero vector $v$ for the full quadratic $F=aZ+Q$. Denote the pairing by $b$. Each affine involution

```math
 x\longmapsto x+(b(x,u)+F(u)+1)u
```

preserves $F$, since the change is the product of a bit and its complement. The linear part carries $s$ to $t$ for $u=s+t$ when $`b(s,t)=1`$. Two distinct nonzero orthogonal vectors have an intermediate vector paired to one with both, by nondegeneracy. Thus at most two steps carry the normal of $a$ to $v$ by the linear parts, preserving the polar pairing and possibly exchanging the two slice names. In adapted coordinates the tail maps of an affine chart have identical linear parts and can differ by a constant translation. This just relabels shifts by an affine bijection and composes weights with an affine bijection. Moment degrees persist, including constant terms contributed by mass one. This proves the claim for every first cut.

## Static products after two choices

The [independent checker](../experiments/check_static_rows_after_two_weighted_pins.py) at `f57d36737` and `9d79e526b` works with truth vectors on every point. For rows $R$ with zeros $Y$ let $`P_d`$ be the space of polynomials of degree at most $d$ and $`M=M_{d+e}(R)`$ the [static products](extending-public-evaluation-spaces-with-two-extra-degrees.md#the-interface-and-the-degree-bound) at allowance $e$, charging degrees before multiplication. The deficit is

```math
 \dim(P_d+M)-\dim M-\dim(P_d|_Y).
```

Indeed the last term is the rank of evaluations, and all products vanish on $Y$. This compares the full dual with static products, independently of the translation solver. A separate quantity, the extension defect, equals $`\dim(P_d|_Y)-\dim(P_d|_B)-\dim(P_{d-1}|_A)`$ for target $B$ and source $A$, by the parent restriction identity. Vanishing of the latter defect transports a valid parent allowance. The converse can fail.

* With six bits the 28 solutions split 16 and 12. On the smaller side the extension defect is four at degree **two**. This is the corrected indexing of `91e24a79`. The parent misses eight cubic dimensions with only one extra degree. With two, all deficits vanish, also after writing the five tail bits as a new word XOR its one-place right shift XOR 11 (integer mask) and pinning its new low bit either way.
* For two six-bit blocks add $`(1+a_1)(1+a_2)=0`$. Use a fresh invertible affine chart at each restriction. All seven nodes have zero static deficit throughout degrees one through dimension plus one at allowance two. Taking ones in order gives 640, 448 and 256 solutions with no extension defect. Taking zero first gives 192 solutions and extension defects $`1,14,59,108,59,14,1`$ starting at degree one. Two zeros give the empty set. The local weighted repair setting a flag to one leaves the other block unchanged and clears the link.
* On seven bits the two examples `adverse` and `missing_second` give the exact quadratic rows and the weights. In each case the parent meets allowance two and degree-three saturation adds no low row on either parent or adverse child. Every nonzero shift weight passes the pointwise test and the static source-indicator test at degree six. The ten weights on the first example sum to one but fail a first moment. Taking zero gives 8 of 24 words and leaves one missing linear dimension and three missing dimensions through degree two. The 29 weights on the second sum to one and have constant first moments. They fail an affine second moment. Taking zero gives 14 of 36 words and leaves two missing dimensions through degree two. Allowance three repairs both adverse children. These examples pass the stated **weakened** tests and fail the full moment test.

Run the checker with Python 3.11 or later. It also verifies all proper-subset and top identities and both upper conventions through $r=5$ with at most 364 shifts. The [supplied elimination](../experiments/weighting_translations_across_public_quadratic_pins.py) at `a2409d18c` agrees on the minimum degrees for $r=2,3$. All 666 oriented cuts in dimensions four, six and eight give the claimed profiles.

[Lean 4.19](../lean/WeightedPairPin.lean) at `23731b18c` checks two steps. `WeightedPairPin.diagonal_cancels` proves cancellation for any same-odd input and output lists, using `propext`. `WeightedPairPin.transfer` proves the boundary parity at the top from the incident parities on an odd enumeration of every vertex, using `propext` and `Quot.sound`. Use the subsets as vertices, including the full set, and retain each edge of coefficient one. The coefficient extraction, coordinate argument and cost bounds remain on paper. Run `lean --trust=0 -DwarningAsError=true WeightedPairPin.lean` inside `lean/`.
