# A private neighbor on each side of two remote prism hubs

Family 947. Work on the [calibrated numbered prism](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) with one surviving shore. The supplied data are the physical frame, pins, pair measurements and two untouched names. Use the [rotation weights](when-a-two-route-prism-marker-needs-no-completion-count.md) as before. The relevant event, up to a received inversion, is joint vacancy of the ends $x,y$ of a conflict between active unit sites. The common ground multiplicity cancels. All unit sites in the recovered simple conflict graph have degree at most six apart from two nonadjacent units $z,t$ of larger arbitrary degree. Neither is adjacent to either end. Discounted sites have activity at most $1/2$ and unrestricted degree. This time
```math
 N(z)=C\cup\{p\},\qquad N(t)=C\cup\{q\},\qquad p\ne q,\qquad p,q\notin C.
```
The private sites $p,q$ may be adjacent. Let $K$ count **unit** sites in $C$.

**Result.** A classical polynomial-time draw of the signed pair has total variation below $1/4$ in any of the following cases.

* Either private site is discounted.
* Both are units and at least one has degree at most five.
* Both are units and $K=0$ or $`K\ge 7`$.
* Both have degree six and the root incidences pass the finite check below. This covers 3,629 of 3,801 total patterns including the previous row.

The [reader](../experiments/reading_two_private_sites_on_remote_prism_hubs.py) also checks the actual interval before returning. The uniform question for the remaining 172 patterns stays open. A width certificate can be inconclusive even on a graph that the reader serves. The count comparison [using five private contacts on each side](pricing-two-remote-units-with-overlapping-neighborhoods-at-the-prism-pair.md) does not establish an obstruction here.

## The dependence that survives erasing an edge

Delete both hubs and write $E$ for vacancy of $C$ and $P,Q$ for vacancy of $p,q$. The weight multiplier for a configuration is
```math
 1+\mathbf 1_E(\mathbf 1_P+\mathbf 1_Q+\mathbf 1_{P\cap Q}).
```
The last term counts two occupied hubs. Even conditional on $E$ and a specified marker outcome, the two private vacancies can be dependent. For the four weights $a,b,c,d$ in order of occupation $00,10,01,11$, using the product of the conditional marginals would replace $a$ by $(a+b)(a+c)/(a+b+c+d)$. The true minus proposed mass is $(ad-bc)/(a+b+c+d)$. Apply this check to each marker bin and then use one denominator for the two bins.

In the [signed test](../experiments/check_opposite_private_prism_sites.py), start with the [twelve shared switches](../experiments/two_remote_switches_at_a_numbered_prism_pair.py) on identical arms. Each end touches five outside units. Both hubs initially see all ten and twelve shared discounts. Three further discounts touch the ten units. Delete the incidence of $t$ to the first unit on the first arm and the incidence of $z$ to the corresponding unit on the second arm. These are $p,q$. The four variants add their edge, leave it erased, add a unit with those two neighbors, or detach the first private site from its arm and its three discounts and link it to a shared discount. Use both signs for each variant.

| Variant | Cells | Probability before inversion | Product minus true, rounded | Earlier midpoint error | New certified error below |
|---|---|---|---|---|---|
| Edge | 99 | $3275668195/3568689833$ | $`-8.2295\cdot10^{-7}`$ | .27260 | .23267 |
| Erased | 98 | $4364059363/4657081001$ | $`-9.1847\cdot10^{-7}`$ | .28414 | .22120 |
| Extra common neighbor of the private sites | 100 | $2731439843/2956404265$ | $`-5.7903\cdot10^{-7}`$ | .27862 | .23246 |
| Detached | 95 | $3645274661/4019972335$ | 0 | .27120 | .21496 |

For example, on the 99 cells the four hub sectors, with columns for the event false and true, have integer weights
```math
 \begin{pmatrix}
 292292550&3275270883\\[0pt]
 253952&143360\\[0pt]
 253952&143360\\[0pt]
 221184&110592
 \end{pmatrix}.
```
For the erased variant the two private tables under $E$ in the base sector are $(221184,32768,32768,0)$ and $(110592,32768,32768,32768)$. Their determinants have opposite signs. Detaching gives zero determinants in both bins. The dependence invalidates an exact identity. Its small numerical effect in this control is separate from the large error of the earlier midpoint.

The checker obtains the rotation tables from the signed triples on each calibrated input. It verifies the scalar, active weights, graph isomorphism, marker, hub degrees and identities of the private sites by differences of recovered neighborhoods. It fixes the two marks, two hubs, two private sites and three further discounts. The remaining sites form an independent set, so their available multiplicities multiply. The older private-site reader rejects unequal neighborhoods of this form, and pendant and twin pruning stalls. The new reader reaches height two in at most 56 visits and exercises 4,096 ordered-pair draws per input. The test starts at calibrated signed programs and leaves regeneration of the physical clause prints out of scope.

## A conditional vacancy instead of a product of marginals

Use the [one-private-site recursion](charging-one-private-neighbor-of-two-nonadjacent-remote-prism-sites.md) and its notation. For odds at either mark delete the opposite mark. The probability before inversion is $`1/(1+R_x+R_y)`$. Remove a unit parent, take the ordered product of child vacancies with earlier children deleted and use $1/(1+R)$ at each child. Stop discounts at odds $`[0,1/2]`$ and ordinary units at $`[1/32,1]`$ at height zero. Every unit visited has lost an incident edge. While both hubs are present, take the ordinary children first, then a single group of common unit children $D$ and any private unit children. A recursive deletion does not change the caller except for removal of that child. Thus all common and private units survive to the group. With only one hub live, group its unit neighbors last and apply the usual single-hub bounds $A,2A/(1+A)$ to their vacancy $A$ with that hub deleted. With no live hub, use ordinary recursion.

Suppose first that both private sites are units and the final group consists of $p$ and $D$. The same step works if $q$ is already vacant.

* Compute $Y$, the vacancy of $p$ with $z$ removed and $t$ still present. This is a one-hub recursion with at most one private unit among the neighbors of $t$.
* With both hubs deleted and $p$ vacant, compute $B$, the vacancy of $D$. Write $s$ for the conditional probability of $E$ with the same restrictions and $D$ vacant. The empty group has $B=1$.
* Let $e$ be the probability of $Q$ given $P,E$ with both hubs deleted. It is one if $q$ was deleted earlier. No independence is assumed.

Let $T$ be the mass with only $t$ restored. Let $u$ be the mass of $P$ and vacancy of $D$ with both hubs deleted. Then $YT=u/B+u s e$. Restoring $z$ adds $us(1+e)$ to $T$. The desired numerator is $u(1+s+2se)$, so the factor is
```math
 F(Y,B,s,e)=\frac{YB(1+s+2se)}{1+Bse+YBs(1+e)}.
```
All quantities are nonnegative and the denominators here are positive. In particular
```math
 YB\ \le\ F(Y,B,s,e)\ \le\ H(Y,B,s)
 =\frac{YB(1+3s)}{1+Bs+2YBs}.
```
In the first comparison the remaining factor is $(1-YB)+e((1-B)+(1-YB))$. In the second the numerator difference is $YBs(1-e)(2(1-B)+B(1-Y)(1-s))$. Use upper inputs in $H$ by the earlier monotonicity lemma. [Lean](../lean/PrivateSitesAcrossTwoPrismHubs.lean) verifies the restoration identity and comparisons, and the determinant identity for the product error.

When both private sites are children, take the first alone with $D$ temporarily empty, still charging every remaining common unit in $s$. Delete that private site. Take the second together with $D$ and $e=1$. Multiply these **successive** intervals. Run both private orders and intersect them.

For a nonempty group containing only common units, let $B$ be its vacancy with both hubs deleted and $s$ the conditional probability of $E$ given the group vacant. The factor is
```math
 G_{s h}(B)=\frac{B(1+sh)}{1+Bsh},\qquad
 h=\Pr(P\mid E)+\Pr(Q\mid E)+\Pr(P\cap Q\mid E).
```
Here all probabilities use the law without hubs. Erasure of occupied neighbors bounds the vacancy of a unit with at most $k$ remaining neighbors by $`b_k=2^k/(1+2^k)`$. For remaining private degrees bounded by $k,l$, the joint term is at most $`b_k b_l`$ since the second bound holds also given the first vacancy. Use $B$ below and $G$ above with $`h\le (1+b_k)(1+b_l)-1`$. Bound $s$ throughout by successive vacancy conditioning on at most ten remaining common units, ignoring discounts. Use $16/17$ for four available ordinary incidences, $8/9$ for three and $4/5$ for at most two. When no group member occurs the factor is one.

If $q$ is discounted, ignore its private edge for **computing the bounds**. A common-only group still has $`h\le 1+2b_k`$ when $p$ is a unit. For a group with $p$, the upper bound sets $e=1$. In computing $Y$ a discounted $q$ always stops, and the remaining hub's upper tilt is at most one. These are the same bounds as in the one-private-site proof. If both are discounted, omit both private edges and use the [independent-twin bound](conditioning-on-two-nonadjacent-remote-twins-at-the-prism-pair.md) with multiplier three. The implementation keeps the original hub identities even if both reduced degrees drop to six.

## Which inputs get a uniform certificate

The [integer check](../experiments/pricing_two_private_sites_on_remote_prism_hubs.py) uses the [previous power inequalities](charging-one-private-neighbor-of-two-nonadjacent-remote-prism-sites.md#two-exponents-for-one-group). For endpoints $L,U$ of a vacancy or a product of vacancies keep upper bounds on $`U/L^{i/Q_0}`$ for $`1\le i\lt Q_0`$. These bounds multiply for successive intervals. The parent conversion bounds $`(1+U)^{i/Q_0}/(1+L)`$. Use the earlier maximum for $G$ and two-exponent estimate for $H$ without change. All caps use the $`2^{-31}`$ grid and integer comparisons. Floating point selects exponents and suggests caps.

For a single-member group with no common children, the private tilt is $`G_{2r/(1+r)}`$ if $`s\le r`$. In odds this divides the lower endpoint by $1+2r/(1+r)$. Use this adjustment before the parent conversion when child inputs are available. The private child has lost its owner and parent, leaving at most four slots, so the adjusted lower odds are at least $1/32$. At height zero apply $G$ directly. A singleton common group at a root uses the analogous division by $`1+rh_{\max}\le4`$, with at most three ordinary slots. In particular all calls to the ordinary parent conversion respect its terminal odds floor.

For unit private sites, the table of products of up to five ordinary children keeps two counts.

* $m$ common units may still have four ordinary incidences, the remaining $K-m$ have at most three. For $`K\ge10`$ drop this distinction and treat every common contact as having the full budget.
* $f$ private units may still have five ordinary incidences, the other $2-f$ have at most four. A known degree at most five already saves one ordinary incidence.

For a unit child, let $i,j$ count common children of full and reduced budget and $u,v$ count private children of full and reduced budget. The choices satisfy
```math
 i\le m,\quad j\le K-m,\quad u\le f,\quad v\le 2-f,\quad i+j+u+v\le5.
```
When the unit is removed its ordinary children and its later siblings receive the same reduced state $(m-i,f-u)$. This charges the loss of an incidence even if another branch encounters a surviving site. The child list at the next smaller height gets at most $5-i-j-u-v$ ordinary slots. The siblings use one fewer slot at the current height. Taking a maximum permits an immediate discount stop with unchanged state. A missing slot can be padded with a factor one. At height zero each slot permits a terminal unit or a stopped discount.

The final group uses $i$ three-slot and $j$ two-slot contacts after the hubs are gone. With $`F_0=16/17`$ and $`F_1=8/9`$, the cap on the remaining common vacancy is
```math
 r=F_0^{m-i} F_1^{K-m-j}.
```
For the first of two private children multiply this by $`F_1^i(4/5)^j`$, since the common children are still present but have lost this parent. The first private child can use a full-budget member whenever one is present, as both orders are evaluated. In the long-list case set $j=0$, allow $i$ up to the slot limit and use $`F_0^{10-i}`$ for the remaining group and $`F_0^{10}`$ for the first private child. The reader scans the remaining common units up to ten in each case. The one-hub input to $Y$ has four or three slots according to the private budget. Throughout that recursion, an ordinary unit can have up to five children, and the single hub group can contain at most one four-slot contact and otherwise three-slot contacts. The four-slot contact covers the opposite private site. All subproblems after the last hub is removed use ordinary powers.

At the roots take $a,b$ common units meeting respectively only the first or only the second end, and $c$ meeting both. Let $`X,Y_0`$ be the two-bit masks of adjacent private units at the two ends. Put the larger mask first, allowing both orders for ties. Use bit zero for a possible full-budget private unit and bit one for a reduced unit if there is one. The enumeration uses
```math
 a+b+c\le K,\qquad a+c+|X|\le5,\qquad b+c+|Y_0|\le5
```
with Hamming weights. A site touching the opposite root has already lost that incidence. Thus the first group uses $a$ full and $c$ reduced common members, and the private members in $X$ except that any also in $`Y_0`$ are already reduced. The ordinary list sees both roots removed. For the long list the ordinary list keeps no state on prior common incidences. Each root group still charges a contact shared with the opposite end with only two ordinary child slots. For $`K\ge10`$, $`r=F_0^{10-a-c}`$ is valid regardless of the number of full-budget contacts farther away.

At root height 29, combine the two arms using the [two-intercept bound](../lean/SpacedPrismFlags.lean) from the one-contact calculation. The table uses $`Q_0=48`$ with two full budgets. A second check with $`Q_0=96`$ starts with at most one full private budget for $`1\le K\le6`$. A pattern passes if the returned rational width is below $.49999$.

| Common units | Root patterns | Inconclusive with two full budgets | Inconclusive with at most one |
|---|---:|---:|---:|
| 0 | 10 | 0 | 0 |
| 1 | 40 | 9 | 0 |
| 2 | 100 | 17 | 0 |
| 3 | 200 | 31 | 0 |
| 4 | 326 | 51 | 0 |
| 5 | 432 | 55 | 0 |
| 6 | 498 | 12 | 0 |
| 7 | 534 | 0 | 0 |
| 8 | 550 | 0 | 0 |
| 9 | 555 | 0 | 0 |
| At least 10 | 556 | 0 | 0 |

**Any common or private unit touching both marks suffices.** To see this, retain the keys in the coarse table. For 174 of its 175 inconclusive keys, $c=0$. The sole other key is $`(K,a,b,c,X,Y_0)=(1,0,0,1,2,1)`$. No inconclusive key has overlapping private masks. Recheck $K=1$ with both full budgets on the existing $`Q_0=96`$ grid. This certifies three more keys including the sole shared one, whose width is at most $49529562857472/99101675887447$. The remaining 172 patterns use disjoint private masks and no common unit touching both marks. The refinement changes only the width proof, leaving the actual draw unchanged.

```python
from fractions import Fraction
from pricing_two_private_sites_on_remote_prism_hubs import pairbounds

bad = [(k,*key) for k in range(1,7)
       for key,value in pairbounds(k,two=True).items()
       if value >= Fraction(49999,100000)]
assert len(bad)==175 and all(not (x&y) for k,a,b,c,x,y in bad)
assert [key for key in bad if key[3]]==[(1,0,0,1,2,1)]
fine = pairbounds(1,Q=96,two=True)
assert fine[0,0,1,2,1]==Fraction(49529562857472,99101675887447)
assert sum(x>=Fraction(49999,100000) for x in fine.values())==6
```

With one reduced budget the case $K=4$ and $`(a,b,c,X,Y_0)=(4,0,0,1,0)`$ gives $`33019708571648/66041712470173<.499983`$. With two full budgets the case $K=2$ and $(1,1,0,2,1)$ gives the insufficient bound $`53687091200/106842232767>.5034`$. The width estimate alone leaves this pattern undecided.

Rounding outward at $`2^{-112}`$ changes the two-unit width by less than $`5\cdot10^{-11}`$. Ordinary products and reciprocals have each partial derivative bounded by one. A path encounters at most one restoration with derivative at most four and then at most one single-hub tilt of derivative at most two. The two private steps are multiplied in parallel, each with its own recursion. Only one group on a path can require both orders. Maxima and minima propagate the larger input error. Each visit rounds at most five children and the final multiplication per end. Thus 256 grid units per visit cover the propagated width, and $`4(5^{30}-1)/4`$ visits suffice for both roots including the two orders. The [signed midpoint and thermal correction](../experiments/two_route_marker_odds_without_counting_prism_completions.py) costs at most $`2^{-23}`$ beyond half the width. The resulting error is below $.249996$. A fresh fair first bit and the signed XOR give the ordered pair. The discounted fallback uses its own earlier depth and precision. Identification, interval intersection and the bounded-depth search are polynomial in the calibrated input size, with a very large constant. On unrecognized inputs or intervals that do not certify, the reader can refuse.

## Checks and scope

Signed `7d00d772` checks the local arithmetic with Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, trust zero and only `propext`, `Classical.choice` and `Quot.sound`. The graph identities and integer interval computation are separate. Signed `f6cc3836` implements and checks the calibrated reader. Signed `a0ab63ce` adds the width check and a [direct comparison](../experiments/check_small_conflict_graphs_with_opposite_private_sites.py). It builds one graph per pattern with both private degrees six and compares exact counts to the intervals at heights 0, 1, 3 and 29. All 3,801 final intervals pass, including examples in the 172 remaining classes. Another 192 checks cover discounted private sites. These finite checks involved 1,144,387 visits. A shared physical frame and a single shore are still required. No claim of general acquisition, full-word sampling or either project objective follows.

```sh
export PYTHONPATH=experiments OPENBLAS_NUM_THREADS=1
python3 -B experiments/check_opposite_private_prism_sites.py
python3 -B experiments/check_small_conflict_graphs_with_opposite_private_sites.py
python3 -B experiments/pricing_two_private_sites_on_remote_prism_hubs.py
python3 -B experiments/check_prism_hubs_with_one_extra_neighbor.py
cd /Users/amcnamara/Workspace/math
PATH="$HOME/.elan/bin:$PATH" lake env lean --trust=0 -DwarningAsError=true /Users/amcnamara/Workspace/pnp/lean/PrivateSitesAcrossTwoPrismHubs.lean
```
