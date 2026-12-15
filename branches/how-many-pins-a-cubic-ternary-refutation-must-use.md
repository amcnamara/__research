# How many pins a cubic ternary refutation must use

December 15, 2026. Family 947.

On either [minimum forbidden list](when-every-shorter-list-of-ternary-readings-extends.md#the-two-minimal-forbidden-subsets), **every request is necessary, yet the minimum proof degree stays three on the native options and four on the printed clauses**. The same degrees are necessary and sufficient to derive the exclusion of zero at column ten when its request is withheld. Both remaining colours then extend.

| Original clauses | Requests in either minimum list | Earlier requests for direct deduction | Necessary additional clauses in the refutation |
| ---: | ---: | ---: | ---: |
| 28,440 | 105 | 104 | 420 |
| 50,760 | 225 | 224 | 900 |

Here additional clauses are only the four clauses per requested unit, each group with two private pads. Each proof uses original link options. The degree is formal polynomial-calculus degree over $`\mathbb F_3`$, including all multiplications before cancellation. The count concerns how many **distinct input axioms** from the request list are used. The underlying signed formula and Boolean axioms are also available.

[Degree certificates](../experiments/deriving_the_last_option_in_a_minimal_ternary_list.py) · [Every single deletion on the signed examples](../experiments/checking_every_indispensable_clause_on_a_ternary_strip.py) · [Lean obstruction](../lean/QuadraticSpanInPolynomialCalculus.lean)

## General cyclic comparison

Grant [the ordered chart and witness reader](when-every-shorter-list-of-ternary-readings-extends.md#a-table-after-retaining-the-matching). The distinction between resolution width and length is familiar from the [width characterization of Atserias and Dalmau](https://doi.org/10.1016/j.jcss.2007.06.025). [Atserias and Ochremiak, v2, Lemma 7](https://arxiv.org/pdf/1711.07320v2#page=21) permits a linear degree overhead under specific bounded monomial substitutions. Here an incoming sum can be a consequence of a long list. We derive it explicitly.

For arbitrary targets on the **full alternating matching**, every rejection by the cyclic table has degree at most six in both presentations. Allowing $a$ additional unspecified matching positions gives the bound $`6+a`$. The sparse argument below improves this even when many positions are unspecified.

Use the actual centred departure values in a frame with two negative links $g,h$. If $S$ is the sum of original offsets, summing conservation gives $`g+h=-S`$ in departure notation. Thus the [rejoined arrivals](three-prescribed-ternary-values-without-a-common-centre.md#rejoin-with-offsets) are affine equalities in the old readings. Converting them to indicator equalities costs at most two by squaring. Each scalar is a linear combination of original indicators, with $`x^3=x`$ available at three. The [square product](one-ternary-product-or-a-split-at-six-crossing-links.md#the-interior-square-and-its-replacement) of the arrival and departure differences costs at most three.

First assume one value of $g$ and one at each additional hole. The value of $h$ follows. Inconsistent supplied values are detected linearly in scalar coordinates. The remaining columns lie on disjoint cycles. For each cycle try a starting horizontal pair. At a column let $`x,y`$ enter before their offsets $`u,v`$. Let $p$ be the lower vertical arrival, $q$ the upper vertical departure, $d$ the middle offset and $`X,Y`$ the outgoing horizontals. Then

```math
 s=x+y,\quad s'=X+Y=s+u+v+d+p-q,\quad b=x+u+p-X .
```

Here $b$ is the middle departure. Under the starting pair, all horizontal sums are constants by propagation at degree one from the available scalar equations. Reject a discrepancy at the wrap. Substitute $`y=s-x`$, $`Y=s'-X`$ and the middle equation into the two square products. The resulting rows are

```math
 (x+u-p)(x+u+p+X)=0,\qquad
 (s+x+X+v-u-p-d)(s'-X-q)=0.
```

For an excluded transition $`(x,X)=(i,j)`$ at fixed sum, one of these products has nonzero value. In the first row multiply by $`[x=i]`$ and use $`x[x=i]=i[x=i]`$ to lower the product. This reduction uses at most one affine multiple of a quadratic. Multiply the resulting quadratic by $`[X=j]`$ and reduce again. The second row works in reverse order. This proves $`[x=i][X=j]=0`$ at three. The check covers all 6,561 tuples of constants and readings.

Now propagate unattainable lower colours by multiplying their successor indicator by the predecessor total. Every summand vanishes by a forbidden pair or an already excluded predecessor. If the cycle cannot close, this excludes the starting colour. Together with the final sum check this tests both coordinates. After fixing the vertical data, a failed instance has at least one cycle with no successful start, since different cycles now have independent free links.

To discharge a trit assumption, [weight each of its three refutations by the corresponding option](deriving-the-forbidden-option-with-only-the-first-colour-fixed.md#removing-the-second-trial), then sum. This costs one degree per trit. The two initial horizontals and one reversed departure account for three, with one more per hole. The choice of failed cycle may depend on the vertical values, so discharge its starting pair first. With the [degree-four native imports](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md#the-fourth-degree-suffices-on-every-table), the same bound holds on the signed clauses. For fixed $a$ the calculations take polynomial work. A reader declining to recognize a chart gives no refutation.

## The two minimum lists

Use odd $`m\ge3`$, even $`r\ge26`$, and

```math
 T=rm+1,\quad L=2T,\quad n=2L,\quad k=2m-1,\quad h_0=T+r+2.
```

As in [the long cycle](when-every-shorter-list-of-ternary-readings-extends.md#one-long-cycle), $`q_j`$ is the short top departure of column $j$ and $`p_j=q_{j-h_0}`$ with indices modulo $L$. The two reversed readings satisfy $`q_5+q_6=0`$. Ordinary columns have offsets $`M=(1,2,0)`$ in order $`u,v,d`$. Columns zero and one have zero offsets. Columns $T$ and $`T+1`$ have $`(0,0,2)`$ and $`(0,0,1)`$. Let

```math
 I=\big(\{L-1\}\cup[0,T-r-1]\cup[T+1,L-r-1]\big)\setminus\{5,6\}.
```

Set each requested departure to zero on $I$ and at **one** of $`T-1,T`$. Each of the two lists has $`L-2r-1`$ requests. With $`r=m+25`$ this approaches half the number of sites, with growing grid width.

Write $`F_i`$ for the outgoing horizontal sum. Use two three-column sections $`W=(-1,0,1)`$ and $`Z=(T-1,T,T+1)`$. A preceding ordinary column matters. For example the two zero-offset columns alone allow all three sums. In $W$ all prescribed vertical arguments are zero. In $Z$ all lower arguments and the last upper argument are zero. Exactly one of the other upper arguments is left free. These facts still hold when column ten is unpinned.

The three-column calculation gives $`F_1=0`$. Telescoping, without fixing either reversal, gives

```math
\begin{aligned}
 F_{T+1}-F_1
 &=\sum_{j=2}^{T+1}(q_{j-h_0}-q_j)\\[0pt]
 &=\sum_{j=T+2}^{L-r-1}q_j-\sum_{j=2}^{T-r-1}q_j
 =-q_{10}.
\end{aligned}
```

The two special shifts sum to zero. Both potentially free exceptional top positions cancel, as do positions five and six by their known sum. In particular none of the other omitted pins has been imported.

### The trial and the direct answer

Use an initial sum and four successive lower horizontal readings in the two products per column above. Add a sixth trit for the free departure in $Z$. The checker `local` uses the trit field equations and formal elimination, multiplying each new pivot of degree at most two by every variable until closed or refuted. The order eliminates higher degree first. Thus every lower-degree combination is available for reuse. In $W$ the successive dimensions are 11, 41, 45, 48, 52, 53 of 56. The output sum belongs to this span. In $Z$ adding the zero output sum from the failed trial yields one at rank 68 of 84 when $`q_{T-1}`$ is free and 76 when $`q_T`$ is free.

For **direct deduction** omit the output constraint as well as the request at ten. Keep the genuine indicator variables of $Z$. In each square let $`x',h'`$ be the two raw arrivals, $`z,V`$ the raw departures and $w$ the first internal departure with shift one. Write each as a vector of indicators in label order and use $P$ for cyclic increment. The three other internal vectors and remaining label equation are

```math
 u'=\mathbf1-z-w,\qquad f=\mathbf1-x'-Pw,\qquad
 l=\mathbf1-V-f,\qquad h'+u'+l=\mathbf1 .
```

The raw vertical arrival adds one to the centred value, and the raw vertical departure adds two. The checker `direct` eliminates these totals and the zeroth indicator of every link. It includes collisions within each link and at each vertex label. All replacements are affine, so quadratic products transfer using the eliminated equations within cap two. In 2,925 cubic columns the dynamic ranks are 98, 2,090, 2,888, 2,910 or 98, 2,090, 2,898, 2,915, 2,915 respectively. Both spans contain $`F_{T+1}^2-1`$. Therefore $`q_{10}^2=1`$, which directly excludes its zero option.

## A quadratic obstruction at every length

Strengthen either trial by assigning **all** matching departures zero, including the reversals. This is permitted for the lower bound since a proof before restriction would still apply. We give an affine image of all option bits for which no quadratic proof reaches one.

Represent a trit with first and second moments $`a,B`$ by the three affine forms

```math
 H(a,B)=(1-B,-B-a,a-B).
```

Use one common variable $t$ and a block of four independent variables $`A_i,R_i,S_i,D_i`$ per column. Do not impose that the moments are genuine squares in this substitution. The sum after column $i$ is $`t_i=t+\sum_{j=0}^i(u_j+v_j+d_j)`$, with cyclic closure. The bottom and top horizontal outputs and middle departure in centred coordinates receive

```math
 H(A_i,R_i),\qquad H(t_i-A_i,S_i),\qquad
 H(A_{i-1}+u_i-A_i,D_i).
```

Shift indicator vectors at the actual arrivals and for the raw vertical labels. To assign the internal links use the preceding vector equations. Set $`r'=z+V-x'-h'`$ and take

```math
 w_1=\begin{cases}1-z_1&\text{bottom},\\[0pt]1-x'_2&\text{top},\end{cases}
 \qquad w=(w_1+r'_1,w_1,w_1-r'_2).
```

Indeed $`Pw-w=r'`$ and $w$ sums to one by scalar conservation in raw coordinates. This construction sets the option colliding with the fixed vertical label to zero. Every linear axiom is satisfied as an identity. For any total-one triple all pair products lie in the span of its three Boolean rows by adding and subtracting the identities for the products of each entry with the sum of the other two. Two is invertible.

It remains to inspect the images of the Boolean rows $`v^2-v`$. In column order use the three displayed output vectors, then the four internal vectors $`w,u',f,l`$ in the bottom and then top square. The fixed vertical vectors have zero Boolean rows. Retain the following zero-based positions out of 33.

```math
 0,1,2,3,4,5,6,7,8,9,11,12,15,17,21,23,24,25,27 .
```

* In any two consecutive columns these 38 rows have rank 38, unchanged by appending every row of the second column. This includes the lower terms.
* Keep only quadratic monomials on blocks $`i-1,i,i+1`$ and $t$, deleting $`t^2`$. Only columns $`i-1,i,i+1,i+2`$ contribute. The projected rank is 51 and drops to 32 upon deleting the 19 retained rows of column $i$. Hence all their coefficients can be recovered from the projected combination.

The function `check` verifies these numbers by elimination. The four-column windows see at most one exceptional pair, with uniform ordinary neighbours. The two neighbouring columns used by a full row depend only on their local offsets and the incoming shift of the common sum. That shift is zero except between $T$ and $`T+1`$. Thus $`T=6`$ already exhibits all 11 window types, including the wrap. Discarding the pure common square in the second test is essential for locality.

Together the tests give a spanning family whose coefficients are readable from quadratic terms alone. Its span contains no nonzero affine polynomial. Any multiplication at cap two therefore has zero image as its parent has degree at most one. This prevents even a dynamic refutation. [FormalAffinePC.noRefutationByQuadraticRecovery](../lean/QuadraticSpanInPolynomialCalculus.lean) proves this step given the affine image and linear recovery. The finite ranks and substitution are Python and mathematical checks.

On the printed files, the fixed links form a matching. Each pure row meets at most one. The [alternating third-difference proof](the-degree-of-a-missing-pair-at-arbitrary-ternary-distance.md#back-to-the-original-clauses) applies to any number of these pins. After fixing them, each dropped exterior majority clause on another link is isolated by varying its three majority bits with that link's rare bits zero and all other unfixed rare bits one. There remains a live rare bit in every pure row because those rows have three distinct links. This rules out cap three. Importing the native rows at four gives the upper bound. Either direct deduction at smaller degree would give a cheaper trial refutation by adding the contrary unit.

## What the signed checks count

By the [deletion argument](when-every-shorter-list-of-ternary-readings-extends.md#the-two-minimal-forbidden-subsets), omitting any request in a minimum list admits a witness. Each unit represented by four ternary clauses has a private pad pair. A witness violating that unit can make any chosen three of its clauses true by choosing the pad values. Hence all four clauses of each required unit must occur. Conversely the four violations sum to the unit equation. For direct deduction subtract one unit or four clauses from the corresponding necessary counts, since removing any other request permits the tested zero.

| Clauses | First signing at column ten in trit order | Second signing in trit order |
| ---: | --- | --- |
| 28,440 | $-16129$, $-4699$, $-5645$ | $-16161$, $13548$, $-8122$ |
| 50,760 | $-22603$, $11758$, $-18380$ | $-19967$, $-9668$, $-12155$ |

Under either minimum list minus ten, the first entry fails and **both** others work. Under the longer all-zero list minus ten only the middle one works. For the shorter premise list the second alternative uses $`q_{10}=2`$ and the free member of $`\{q_{T-1},q_T\}`$ equal to one. Set every other matching value to zero. The two changed arrivals are at $`T+r+12`$ and $`r+1`$ or $`r+2`$. The [period identity](../lean/CyclicTernaryStrip.lean) $`M^4=M^2`$ shortens ordinary runs of length at least two to two or three. All varying gaps have fixed parity and length at least two, since $T$ is odd and $r$ even with $`r\ge26`$. Thus the successful closed products computed by `compress` at the smallest size cover the whole family.

Run both linked Python files with assertions enabled. The signed replay checks every deletion witness on all original clauses, matches the requested bits, and checks all four pad assignments for the omitted request. For the formal lemma, with Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, put a clean directory first on `LEAN_PATH`, copy the four sources there and run

```sh
for f in DegreeOfAnEditedHallLine AffineSubstitutionInPolynomialCalculus QuadraticProofInvariantAfterAnchoringATernaryLink QuadraticSpanInPolynomialCalculus
do
  lean --trust=0 -DwarningAsError=true -o "$f.olean" "$f.lean" || exit 1
done
```

`#print axioms FormalAffinePC.noRefutationByQuadraticRecovery` reported `propext`, `Classical.choice` and `Quot.sound`. Large necessary input support alone therefore cannot force large proof degree here. This comparison gives no bound for arbitrary signed formulas or unrestricted computation.
