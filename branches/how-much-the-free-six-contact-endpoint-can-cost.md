# How much the free six-contact endpoint can cost

The [six-contact reader](six-contacts-with-an-untouched-closed-prism-endpoint.md) passes an independent joint-count check. On its assumptions the same draw has two-name total variation below $0.249555$. I grant the parent's local vacancy polygons, the physical floor multiplicity and the signed tap and heat arguments. Here I check the columns used to price a repeated key and bound the width by reducing to two rows. The sharpness examples live in the polygon relaxation. Actual prism inputs may have smaller width.

## Signed inputs with repeated contacts

Take the closed cycle on $`0,\ldots,7`$ with edge $01$ at the marked ordinary triangle. Use three paths with contacts in the displayed orders. In each of the two 864-label inputs, the [independent checker](../experiments/check_repeated_keys_at_the_free_six_contact_prism_endpoint.py) enumerates actual covers. In each consecutive nine labels the first two coordinate sets are disjoint from all other blocks. Try all six permutations there, rejecting a repeated color. Exact cover on the block names and remaining colors retains the original label indices, including any equal color sets. Check all three sets of 288 names on each answer.

| Paths | Neither occupied | Only 0 | Only 1 | Vacancy | Deduplicate keys by mask | Charge vacancy twice |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 12, 34, 566 | 90 | 50 | 28 | 15/28 | 72/137 | 15/43 |
| 23, 45, 677 | 66 | 52 | 50 | 11/28 | 55/137 | 11/39 |

Both signs are literal label indices in each received array. Index $9(48+24)$ reports joint vacancy and the next reports its complement. In each case the path positions actually occupied are empty or all of one of the first two paths together with any suffix of the third. This gives nine keys. Because the last site is repeated, two pairs of keys share masks. For each key I separately enumerate all 256 closed subsets, forbidding adjacent selections and contact collisions. The three sector counts agree key by key.

Let $A,B,C$ count simultaneous vacancy, only $v$ occupied and only $w$ occupied respectively. Choose untouched $v$ first. For deletion mask $F$ the table's free weight is $c=A+B$, the vacancy fraction is $x=A/c$ and the other odds are $y=C/A$. Thus $cx=A$ and $c(1+xy)=A+B+C$, including $C=0$ when $w$ is deleted. Adding the two vacancy counts $A+B$ and $A+C$ would charge $A$ twice. Exact counts check the intermediate weight products and the outward square roots relative to the common geometric mean. For each order of the endpoints the two extrema over all $2^9$ separate key choices of lower or upper weights equal the prefix extrema after mask compression. This tests 8,192 choices over both bounds, inputs, signs and endpoint orders. When just one endpoint is untouched it is always the free one.

## Two rows suffice to price the spread

Keep the notation $`[p,q]`$ for the free fraction and $`[l,u]`$ for the other odds. Put $a=1+ql$, $b=1+pu$, $H=q/a$, $L=p/b$. For the upper list of weights $m$ and the lower list $n$, rescale to arrange $`1\le m_i/n_i\le K`$. The [parent's spread bound](six-contacts-with-an-untouched-closed-prism-endpoint.md#weight-uncertainty) gives $K=1.6311^5$ with at most five contacts besides $w$, and $1.6311^6$ with six. Only the first case allows the extra vertex $(l,u)=(0,0)$.

A vacancy or odds row may first be widened to its polygon frontier. Increasing $q$ or $u$ and decreasing $p$ or $l$ can only enlarge the width, since both quotients stay at most one and $`l,u\le1`$. On the frontiers split each row into the product of the two vertex mixtures, scaling both of its weights by the same mixing coefficients. This preserves both quotients exactly because $q,a,p,b$ are separately affine in the two endpoint pairs. The checker even permits all 21 product corners in the odds calculation.

Fix the achieved upper quotient $r$ and the ratios $`s_i=m_i/n_i`$ on these rows. Normalize the lower denominator to one. Minimize the lower numerator on nonnegative $n$ subject to

```math
 \sum_i n_i b_i=1,\qquad
 \sum_i n_i s_i(q_i-r a_i)=0.
```

Three or more positive columns admit a nonzero dependence. It has both signs by the first equation. Move in a direction that does not increase the lower numerator until a column vanishes. Iteration leaves at most two. This argument relaxes any other restrictions on the weights.

A single row costs $H-L$. Order two rows $i,j$ by $`H_i\ge H_j`$. If $`L_i\le L_j`$, row $i$ alone is at least as bad. A tie in the upper values likewise needs only one row. Otherwise for fixed lower denominator odds $`z=n_i b_i/(n_j b_j)`$ the largest upper quotient takes $`s_i/s_j=K`$. Put

```math
 \lambda=K\frac{a_i b_j}{a_j b_i},\qquad
 d=H_i-H_j,\quad e=L_i-L_j.
```

The width is $`H_j-L_j+d\lambda z/(1+\lambda z)-ez/(1+z)`$. To verify a cap $W$, set $`c=W-H_j+L_j`$. After clearing denominators the required polynomial is

```math
 c+[c(1+\lambda)-d\lambda+e]z+\lambda(W-H_i+L_i)z^2.
```

Its constant and leading terms are nonnegative by the single-row tests. If the middle coefficient is negative, check that the discriminant is nonpositive. The rational checker at `55e63884` gives the following caps, each within $`10^{-8}`$ of an explicit mixture from below.

| Outside contacts | Rows | Ordered pairs tested | Upper cap | Witness indices and odds |
| --- | ---: | ---: | ---: | --- |
| At most five | 88 | 3,128 | 0.49910891 | 65, 37 with $2746/37843$ |
| Six | 84 | 2,822 | 0.49712663 | 63, 36 with $3349/62585$ |

Indices start at zero in the product order of `XC` then `YC`, appending forced odds to `YC` when allowed. With $`b_{\rm coin}\ge24`$ bits the midpoint, dyadic rounding and thermal error together are bounded by $`0.49910891/2+2^{1-b_{\rm coin}}<0.249555`$. A fair first tap and the signed XOR carry this bound to the pair. The comparison covers the received labels. It requires no new microscopic print and gives no full-word sampler.

Run `python3 experiments/check_repeated_keys_at_the_free_six_contact_prism_endpoint.py` with NetworkX. The comparison uses the endpoint rules of `25c17c29` and `b67f7e44`.
