# The missing top degree on two public copies

December 15, 2026. Family 947, BIAS, r1855. The [unsigned clock comparison](when-an-unsigned-public-time-signal-gives-the-answer.md) has a restricted positive example using a change in the dimension through degree one. Here that exact clock fails on the **product pair**, even though both signed choices are tested. The same obstruction applies to many more rank observations. Grant [the filtered calculations and field argument](when-both-public-trials-have-the-same-ranks.md) on the individual factor. No proof-size hypothesis is used.

## The source and alignment

Use the preceding construction with a unique payload and the growing power of two $r$. Write $`n_0=128r^2`$. Add $`r-1`$ more positions forced to zero by proper clauses on those positions alone, by padding each pin in both polarities of two other positions. This keeps the independent-cell argument unchanged. Set

```math
 a=n_0+r-1,\qquad N=2a+1.
```

Let $F$ denote that proper source on $a$ positions. Add one free bit $u$ and all the products $`y_i=ux_i`$ by the proper AND truth tables. The two words are exactly $`(x,0,0^a)`$ and $`(x,1,x)`$. This is the very same transformation used for the timing test.

Use the **outer** public law at $N$, including the products. Take its tag parameter $t$ and put

```math
 s=\lfloor\log_2(2t)\rfloor,\quad
 B=\lfloor r/(s+2)\rfloor,\quad L=\lfloor B/5\rfloor .
```

After substitution of $`u=j,\ y=jx`$, $`j=0,1`$, each random affine row becomes a uniform affine row in either copy. Its two restrictions are even independent, since the coefficients on the product positions and $u$ add a second unrestricted row. Independence between the two **mask** restrictions will not be used.

On the first $r$ positions of $x$ the two linear parts of the embeddings into the outer field have the form $`v\mapsto\lambda_j v`$ for $`v\in K=\mathbb F_{2^r}`$ and nonzero scalars $`\lambda_j`$. Indeed the duplicate block starts at zero-based position $`a+1`$, a multiple of $r$. A consecutive aligned block is a scalar copy of the subfield. The first scalar is one. The second is one plus the basis element starting the duplicate block. The second embedding also has a fixed translation from the free bit.

The symbols at degree $s$ are unaffected by that translation. The power of an affine function is a product of the Frobenius iterates indicated by the exponent bits, and using any constant in the top weight lowers the degree. Scaling multiplies the trace functional of exponent $k$ by $`\lambda_j^k`$ before restriction to $K$. Each critical functional is therefore uniform separately. The probability that at least one critical coefficient vanishes is at most $`2^{1-r}`$. Apply the [exterior depth bound](when-both-public-trials-have-the-same-ranks.md#exterior-depth-of-the-symbol) on both sides, with the two row distance tests. Outside probability $`2^{-\Omega(r)}`$ the separate rank calculations work for every width $`m\le L`$, all affine right sides and both signs.

## What equality of the two projections would miss

Keep the ordinary cap $D$ and cumulative dimensions from [the multiplication test](a-signed-public-answer-without-knowing-the-selector.md#the-spaces-to-split). Let $`3\le D\le L`$ before the answer. For the answer substituted into the product coordinates take $`s\le D\le L`$. Write $`a_j(d)`$ for the cumulative dimension in copy $j$ through degree $d$ at that cap, with its restricted equations. Write $`p(d)`$ for the same quantity with the two copies still joined by the unassigned $u$ and product gates.

On the comparison event the constant survives in each separate projection. Let $`I=C_D(F)`$ on the old variables before hashing, and

```math
 I_{<}= I\cap P_{\le D-1},\qquad
 J=I_{<}+\sum_i x_i I_{<},\qquad h=\dim(I/J),
```

where $P$ denotes squarefree polynomials. The first two terms defining $J$ are spaces, and multiplication includes Boolean reduction. The exact result is

```math
 \begin{aligned}
 p(0)&=1,\\[0pt]
 p(d)&=a_0(d)+a_1(d) &&(1\le d\lt D),\\[0pt]
 p(D)&=a_0(D)+a_1(D)+h+\nu .
 \end{aligned}
```

Here $`\nu=1`$ just when the answer equation is included at $`D=s`$, zero otherwise. Also $`h=0`$ when $`D\gt3`$. At the exact degree of a new input relation, splitting it into the two copies need not be free.

### Positive degree separates the names

First quotient by only the AND tables. Every multilinear polynomial projects to a pair by substituting $`u=0,1`$ with $`y_i=ux_i`$. A constant common unit costs degree zero. The two separate units cost one and are $`1+u,u`$. For any nonempty squarefree monomial $`x_S`$ and $`i\in S`$, representatives on the two sides are

```math
 x_S+y_i x_{S\setminus\{i\}},\qquad
 y_i x_{S\setminus\{i\}} .
```

They cost just $`|S|`$. The two reductions are complete at every cap at least three. The tables give $`ux_i=y_i,\ uy_i=x_i y_i=y_i`$. Multiplying each of the first equations by another letter yields $`y_i x_j=x_i y_j=y_i y_j`$, using $`uy_j=y_j`$. Derive these quadratic equalities at cap three **first**, then multiply the reduced equalities into monomials through cap $D$. Thus the chosen position $i$ is immaterial. Every monomial reduces to these representatives or their sum, and the projections prove independence. The same reductions show that a single-side relation of positive degree strictly below the cap may be multiplied by any original letter on that side. An isolated constant uses its degree-one representative.

### Why the defect stays at the top

The degree-capped relation space $J$ is closed. Every relation in it of degree below $D$ belongs to $`I_{<}`$. The space $I$ is generated by $J$ and the original input equations of degree exactly $D$, since the latter span with $J$ is already closed by the same observation. The extra quotient kernel $`I/J`$ lives only in the top degree.

In the actual paired system all the lower relations $`I_{<}`$ can first be derived on $x$, then multiplied by $`u`$ and $`1+u`$. Thus $J$ can be imposed separately on both sides. The missing top equations initially give only their **diagonal** copy. Similarly, any additional equation of degree below $D$ on the pair can be multiplied by the two unit representatives before reduction, hence imposed separately with its restricted values.

To see why this bookkeeping remains valid after hashing, temporarily use $J$ in each single copy instead of $I$. There is a surjection onto the old quotient, an isomorphism below degree $D$. For a new leading symbol of degree $`b\ge1`$, exactness at source degrees through $`D-b`$ lifts across this surjection. Indeed a cycle projects to a cycle, hence to a boundary, and the preimage and the equality lift in degrees strictly below $D$. Use the [strict image calculation](when-both-public-trials-have-the-same-ranks.md#two-strictness-arguments) in both spaces. Their series difference is

```math
 \frac{hX^D}{1+X^b}=hX^D\pmod {X^{D+1}}.
```

The images of the original $h$ classes still account for that entire difference. More explicitly, the quotient map after imposing the equation is still onto and the old kernel maps onto its kernel, since every multiplier in the smaller quotient lifts at the same degree. Thus no part of the old top kernel is lost or moves into lower degree. Repeat for each row and any mask included below cap.

Consequently after imposing these separate relations the diagonal copy still has dimension $h$ at the top, out of two copies each of dimension $h$. If the mask itself is at cap, impose its one simultaneous relation last. In either projection this has nonzero top symbol even modulo the old kernel, by exactness at degree zero and survival of the constant. Thus it contributes one further top equation where separate projections imposed two. No nonzero combination of the outstanding diagonal and mask relations can become eligible for another multiplication. This proves closure and the displayed formula. In particular it is incorrect in general to start by charging the sum of the two fully restricted dimensions.

## What fails on these clocks

Consider a timer using only the supplied source, width, independent coins and those rank profiles, possibly at many caps and both signs. The profiles are determined by the width and source on the comparison event, including the correction at the top. The [weighted gate transfer](when-both-public-trials-have-the-same-ranks.md#cost-of-the-actual-public-gates) also applies at $`3(s+1)\le D\le L`$. The cap-three **row dimension** pulse of the positive test belongs here. The time to eliminate an actual input-dependent sequence of sparse pivots need not itself be a function of the profiles.

Given forcing, the exceptional probability including larger widths is $`\rho=2^{-\Omega(L)}`$, since there are just two words and the force probability is at least $`3/(32q)`$. Disclose also the exceptional indicator in the information calculation. On the ordinary event the time law is independent of the hidden record at a fixed width. On the exception the record has at most $`2q`$ bits. Therefore

```math
 I(T;Y\mid m,G)\le h_2(\rho)+2q\rho .
```

This estimate allows even very long exceptional runtimes. The unsigned timing hypothesis is still open for computations using the rest of the data. This estimate does not apply to the second example pulse based on the actual coefficients of a reduced mask polynomial, or to every possible observation of a raw elimination.

## Boundary control

The [replay](../experiments/top_degree_cost_of_duplicate_public_bits.py) uses the earlier six-position cells. On a pair with two such cells and one affine restriction, the combined cap-three dimension is $`442`$ versus $`420`$ from separate closures. Adding a legal seventh-power mask gives $`441`$ versus $`418`$. Both right sides in each projection and both mask signs were checked. The defects are precisely the $`22`$ distinct top input relations, then those relations and one mask. This is a direct finite calculation, outside the growing depth estimate.

In contrast, with one cell and row code $`10\,584`$ or the opposite right side, the joined closure has dimensions $`(1,12,32,41)`$ in both cases. Each restricted calculation resolves the cell, giving summed profiles either all twos or all zeros. Without exactness the defect need not stay at the top. At cap four the positive degrees again agree with the summed projections and the constant is shared. None of these arguments excludes other uses of a public SAT verifier.
