# The cost of recognizing a genuine affine origin

December 14, 2026. Family 947. Take the [fixed-polar family](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision) at `7d533d184`. I distinguish two decisions, and a search problem.

* **Recognition.** Given arbitrary binary quadratic coefficient rows, is their span the image of a legal family member under some invertible affine change of the input? This is NP-complete. It remains so if a public zero is also supplied and checked.
* **Ordinary witness.** Given legal equations, find a common zero if one exists. The anchored cubic reader retains its previous guarantee. On the second reduction below an explicit witness is free on both sides.
* **Origin search.** Given legal equations, return a physical point where all the variables of some valid hidden chart read zero. Such a point violates the anchor. Even with the supplied witness, a polynomial algorithm on the legal promise would find witnesses of arbitrary satisfiable three-CNFs. The same holds for the weaker task of returning just the old reading of an origin in the public basis of the previous reader.

The [previous six-choice algorithm](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md#recover-the-triple-supports-even-without-a-width-bound) gives equivalent clauses. Recovering an actual hidden origin is a stronger requirement on its output. These results give no lower bound against all search methods.

## Source and operation

Grant the derivative and affine recovery results at `7d533d184` and triangular tensor at `2a03d436d`. I searched the archive and public literature for affine-origin recovery, recognition of a quadratic public map, multivariate quadratic equivalence, polynomial isomorphism with two secrets and tensor orbit membership. The first distinction changed the proposed test. A pairwise comparison with a given central system leaves open recognition of a union over unknown activations. See the problem definition in Macario-Rat, Plût and Gilbert, [IACR preprint 2013/799, page 2](https://eprint.iacr.org/2013/799.pdf#page=2), and Grochow and Qiao, [2019 v1, page 22](https://arxiv.org/pdf/1907.00309v1#page=22), for the homogeneous matrix-space setting. The latter preprint was [split for publication](https://arxiv.org/abs/1907.00309). I use the two-input formulation only. No classification of polynomial isomorphism follows here. Grant also Joux and Mora, [2025, Proposition 5](https://link.springer.com/article/10.1007/s10623-025-01717-6), on hardness of solving regular quadratic systems. Restricting the weight of the solution in prescribed blocks differs from certifying this presentation even after a solution is known. The searches and later variants did not supply this recognition step. Priority remains open.

The source problem is [Karp 1972, problem 11](https://www2.seas.gwu.edu/~simhaweb/champalg/tsp/papers/KarpOriginal.pdf#page=13). Use three distinct variables per clause. Remove tautologies and duplicate literals, then extend any short clause using all assignments of signs to enough fresh variables to reach length three. This preserves satisfiability and costs at most eight clauses per original clause. Remove repeated clauses.

## An enlarged family for testing the promise

Use $n$ old bits, $`p=\binom n2`$ pairs, $`t=\binom n3`$ triples and $`N=3+n+p+9t`$ physical bits. The equations are $`ab+1`$, $ra$, products of $r$ with each old bit and each pair and triple output, the defining equations $`y_{ij}+x_i x_j`$ and $`z_{ijk}+y_{ij}x_k`$ for increasing indices, and one row per signed corner $C$ on each triple. Inactive rows are $`rw_C`$. For an active corner write $`g_C`$ for its falsifying indicator and $`L_C`$ for its linearization using $a$ as one. For the comparison allow its row to be

```math
 rw_C + L_C + \lambda_C(a+h),\qquad h=1+r .\qquad (1)
```

All operations are over $`\mathbb F_2`$. A legal presentation has every $`\lambda_C=0`$. In either presentation the anchor and $ra$ force $`a=b=1`$ and $`r=0`$ at every public solution. Thus varying the corrections in (1) preserves the **entire physical zero set**, with all slack choices.

On the enlarged family a genuine legal presentation exists exactly when there is an old word $u$ with

```math
 g_C(u)=g_C(0)+\lambda_C\qquad\text{for every active } C .\qquad (2)
```

In any fixed enlarged chart these are precisely the old readings of all legal origins. The proof must exclude every possible competing chart on the same public coefficient list.

## Necessity under all chart changes

The [derivative gap](recovering-the-activated-cubic-system-from-one-hidden-map.md#the-center-and-the-active-slice) recovers the linear part of $r$. Projecting the polars to its kernel recovers the whole star subspace. Neither step uses linear terms. Even on (1), the restricted star has rank $`N-2`$ at $`r=1`$ since each slack contributes an independent coordinate. At $`r=0`$ the image lies in the affine span generated by one, $a$, the old bits, pair outputs and triple outputs, of rank at most $`2+n+p+t\lt N-2`$. The correct slice is therefore intrinsic.

Contract the star polars at a direction that moves $r$, and adjoin the linear part of $r$. The annihilator is the line moving only $b$ in the hidden chart. Call its nonzero element $d$. Contracting all row polars at $d$ has a one-dimensional image, the linear part of $a$. Its kernel $K$ is precisely the span of every row except the anchor. This reads a **subspace** of the supplied equations and survives arbitrary invertible output mixing and redundant generators.

The offset of $a$ is fixed as well. The previous structural filter removes the slack rows before using the linear terms of the pair and triple definitions. The two-plane and exact anchor are unchanged, so the offset is the one giving $`a=1`$ on a completed structural reading. Thus every genuine hidden origin must have

```math
 r=0,\qquad a=0,\qquad f=0\quad(f\in K).\qquad (3)
```

Evaluating (3) in the presented enlarged chart enforces every pair and triple definition. The old reading $u$ then gives $`L_C=g_C(u)+g_C(0)`$ because $a$ now reads zero. Equation (1) proves (2). No hypothesis about the competing chart's ordering, choice of signed list, or use of the free coordinates was required.

## Sufficiency on the whole map

Write $`M_\emptyset=h`$ and let $`M_S`$ be the old bit, pair output or triple output indexed by a nonempty subset $S$ of size at most three. For a proposed reading $u$, transform each nonempty $S$ by

```math
 M'_S=\sum_{T\subseteq S} M_T\prod_{i\in S\setminus T} u_i .
```

Keep $`a,b,r`$ fixed. Translate the signs on each triple by the three corresponding bits of $u$, permuting its eight slacks at the same time. This input transformation is invertible and affine since the $u$ bits are constants and the displayed change is triangular with unit diagonal.

The transformation must work even on points violating the definitions. For $`rM'_S`$ the terms containing $h$ drop out since $`rh=0`$. The other terms are old star rows. For the structural rows abbreviate $`x=x_i`$, $`y=x_j`$, $`z=x_k`$, write $`U,V,W`$ for the respective shift bits, and write $`X,Y,Z`$ for the shifted coordinates. Let $`P,Q,R`$ denote the separate pair variables for the three pairs in lexicographic order and $D$ the triple variable. Direct expansion using $`h^2=h`$ gives

```math
 \begin{aligned}
 P'+XY &= P+xy+r(Uy+Vx),\\[0pt]
 D'+P'Z &= D+Pz+U(R+yz)+V(Q+xz)\\[0pt]
 &\quad{}+r(WP+UWy+VWx+UVz).
 \end{aligned}
```

For the corner row let the unshifted three factors be $`x+s,y+t',z+p'`$, with constant product $`g_C(0)`$. Linearizing their product after shifting the coordinates and signs gives

```math
 L'_{C+u}= L_C + (g_C(u)+g_C(0))(a+h) .
```

Indeed the square-free substitutions translate the product exactly with $h$ supplying the constant. Replacing that formal constant by $a$ contributes the difference of its two coefficients. These identities are polynomial identities in the physical coordinates with Boolean reduction. By (2) the legal activated row at the translated corner equals (1) exactly, and the inactive rows simply permute. Every new generator is in the old span. Both dimensions equal $`N-1+p+t`$ by independent quadratic terms. Hence the spans agree.

Moreover every point of (3) can itself be a **full** chart origin. Its old reading $u$ gives the preceding translation. As all pair and triple outputs at that point are genuine products, the translated nonempty outputs vanish. To zero any remaining $b$ use $`b\mapsto b+1+a`$ which preserves $`ab+1`$. To zero any remaining slack, add $h$ to that slack. This preserves its row. Thus (3) characterizes the full origins on the enlarged family, with exactly $`2^{8t+1}`$ points per valid old reading.

## Read the changed constants without knowing a chart

The [receiver](../experiments/origins_of_a_mixed_activation_map.py) at `caf7df67e` uses the earlier filter on $K$ before restricting to the surviving slice. Its result is the span of just the pair and triple definitions. By linear algebra choose a direction $v$ that preserves $r$ and the recovered old covectors, toggles $a$ and preserves all those definitions as functions. For the last condition annihilate their polar supports and solve the remaining linear equations $`f(v)+f(0)=0`$ on that radical. Existence follows from the hidden direction changing only $a$.

Let $A$ denote a basis of the affine star restrictions on the chosen slice and let $`s(z)`$ be the earlier structural section of a public old reading $z$, with $`a=b=1`$. Compute the syndrome $`\delta=A(v)+A(0)`$. The earlier witness equations are $`A(s(z))=0`$. The origin equations instead are

```math
 A(s(z))=\delta .
```

Every candidate lifts as $`s(z)+v`$ and is checked against (3). Any other complete origin with reading $z$ has the same products and the same $a$ as this lift. The remaining coordinates $b$ and the slack do not affect these star restrictions. This proves exactness. The syndrome uses the same basis as the actual measured cubics. If any dependence among the anchored functions has inconsistent right sides, the shifted span contains one. An algorithm that discards those dependencies first can lose the obstruction.

The [window reader](../experiments/reading_a_physical_activation_origin_with_short_windows.py) uses the same first-plane trials as `2a03d436d` and changes only the constant column. Whenever the original signed clauses have logarithmic interval width, every shifted individual equation is still local, so these lists still generate by short windows. This gives polynomial-time decision and an actual physical origin on the enlarged promise. Wider lists can decline. For arbitrary inputs, (3) is only a necessary test for a map that reaches the corresponding recovered spaces. The verifier `certifies` instead checks a full proposed chart.

## Two reductions

For recognition on arbitrary lists, membership in NP follows by supplying $N$ affine coordinates with invertible linear parts and a bit per possible activation. Rebuild the legal rows, reduce Boolean squares, and compare the two binary spans by elimination. The number of canonical rows and coordinates is cubic in $n$. Even explicit dense quadratic rows cost only $`O(n^9)`$ bits for the canonical list. Adding an explicit public word and verifying every row on it is also polynomial.

**All activated masks avoid zero in the legal charts.** In (1) set $`\lambda_C=g_C(0)`$ on the active corners of an arbitrary input formula. This amounts to using $h$ for every constant. Equation (2) is exactly the original satisfiability problem. On YES, translating by a solution yields a chart whose signed corners all avoid zero. In fact this holds in every legal chart because the origin readings coincide with witness readings in the recovered quotient. In a legal chart a forbidden zero corner would preclude that coincidence. On NO, necessity excludes every chart. This proves NP-completeness even if the certificate must avoid zero corners. A procedure promised legal inputs that produces origins finds satisfying assignments on YES by reading the old positions of the reduction. A polynomial time cap and a check of the assignment handle all other inputs for a decision reduction.

**Give a witness for free.** Add three distinct fresh bits $`g,p_0,q_0`$. For each signed source clause $`\ell_1\lor\ell_2\lor\ell_3`$ add the two clauses

```math
 (\neg g\lor\ell_1\lor u_{\ell_1}),\qquad (\neg u_{\ell_1}\lor\ell_2\lor\ell_3).
```

Use one fresh helper per distinct signed first literal. Sharing it is sound. At $`g=1`$ a false first literal forces that helper true, requiring every associated remaining pair. A true first literal permits setting its helper false. Add the single marker clause excluding $`(g,p_0,q_0)=(1,0,0)`$. All these forbidden corners are nonzero. Activate exactly them. The uncorrected version is legal for every input. In the second version change only the marker correction to one. The origin must now **hit** the marker corner, so $`g=1`$, and miss every other corner. By (2), a legal presentation exists exactly for a satisfiable source. Reading the old source coordinates of any origin gives a source assignment.

The two versions have identical ordinary solutions. In particular the point with $`a=b=1`$ and all other coordinates zero is a public solution supplied by the reduction on either answer. The legal chart obtained by translating on YES has a single activated zero corner, the marker. This proves NP-completeness with the given public solution, and hardness of finding an origin on legal inputs even with that assistance. The first reduction has a different promise. With **both** a legal zero-avoiding chart and a supplied solution, the recovered reading of that solution already qualifies and the toggle above gives an origin.

All conclusions persist after an arbitrary common invertible affine input change and invertible row mixing. A public input change can be uncomputed by the reduction. For a reader returning only old readings, use its public section to convert a reading to a point of (3). The search reductions ask for a solution of the source on every satisfiable input. They make no assertion that a legal-input algorithm must itself recognize invalid inputs.

## Checks and scope

The [physical controls](../experiments/check_the_affine_origin_on_a_guarded_activation_map.py) at `caf7df67e` use random affine input bases, repeated and redundant rows, and mixed outputs. All 6,561 three-bit choices of absent, wanted zero and wanted one at the eight positions gave 52,488 translation tests. Exactly 1,279 lists were legal. All 2,048 successful old readings gave verified full origin certificates. For four bits the two ordinary controls gave no legal reading versus old eleven, which reads as twelve in the recovered basis.

For the guarded comparison the old three-bit input forbids patterns zero through six or zero through seven. Grouping first literals uses two helpers. Each file has 543 variables and 626 independent rows plus three redundant rows. The same explicitly supplied physical solution passed all four files. The code also checked the completions for all 256 old readings in each pair. The proof above covers every slack assignment.

| Forbidden source patterns | Old origin readings before and after | Two anchored ranks and joint rank | Unanchored joint rank |
| --- | ---: | ---: | ---: |
| Zero through six | 43 to 1 | 10, 10, 10 | 11 |
| Zero through seven | 32 to 0 | 11, 11, 11 | 12 |

The first test comparing the two ordered bases failed. The two bases need not be identical. The correct invariant is equality of their anchored **spans** and a change of the affine span before fixing $a$. The short-window test passed sixteen comparisons from four to seven bits, including legal presentations with no public solution. A fourth raw equation dependent after anchoring produced an inconsistent fourth right side. The separate distant single clause declined at width three.

The [Lean identities](../lean/TranslatedActivationOrigin.lean) at `fc083c545` passed Lean 4.19.0 with Mathlib `c44e0c8ee`, trust zero and warnings as errors. `star` has no axioms. `pair`, `triple`, `shifted` and `guarded` use `propext` and `Quot.sound`. The first four identities are written over commutative rings with subtraction, and `guarded` checks the exact binary triple identity. The recognition reduction and coordinate interpretation are mathematical arguments above. This identifies a cost of demanding full physical information. Finding a solution without such information is still available on the established promises. Neither class objective changes.
