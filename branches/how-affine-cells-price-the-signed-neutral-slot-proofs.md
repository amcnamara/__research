# How affine cells price the signed neutral slot proofs

December 15, 2026. Family 947. The [vacancy transfer](the-price-of-a-vacant-slot-on-both-signed-pins.md) proved growing ordinary degree on both public pins. Its degree versus size estimate on $N$ printed names had exponent of order $`h^2/N`$, bounded even for the shortest prints here.

**Result conditional on the external lower bound below.** There are signed files with $`N=\Theta(h^2)`$ original names and as many clauses up to constant factors, on which each of these tasks needs $`2^{\Omega(h)}=2^{\Omega(\sqrt N)}`$ distinct products of affine forms over $`\mathbb F_2`$.

* At pin zero, refute the clauses.
* At pin one, prove that slot six, numbered from zero, cannot be neutral. This file is satisfiable. The target is an affine equation on old primaries.

The lower bound allows semantic inferences from any two lines. It therefore applies also to the total number of distinct monomials in ordinary polynomial calculus, with or without formal literal complements. The [public counting proofs](../experiments/charging_the_counter_with_a_neutral_spare.py) of degree three and polynomial size use new AND and XOR names, and the [graphic decision algorithm](choosing-the-same-slots-for-two-sets-of-odd-demands.md) gives actual words on the positive side. The same comparison holds with any order of the XOR chains and invertible output mixing on this primary chart, using $h$ for the lower bound when the print grows. Unrestricted input mixing remains outside the size argument.

## Which external premise matters

I use the November 10 [ECCC preprint TR26-316](https://eccc.weizmann.ac.il/report/2026/316/), specifically [Definition 6.6](https://eccc.weizmann.ac.il/report/2026/316/download/#page=45) and [Corollary 6.13](https://eccc.weizmann.ac.il/report/2026/316/download/#page=49). I take this corollary as a premise. It asserts an exponential lower bound in $h$ on complete functional pigeonholes with $`h+1`$ pigeons and $h$ holes. Under [Section 2.2](https://eccc.weizmann.ac.il/report/2026/316/download/#page=17), proof lines are sums of products of affine forms. They represent equations to zero. Two lines imply a third if every Boolean point satisfying both satisfies the third. The cost $S$ counts distinct nonzero top products anywhere in the proof, identified as functions on the whole Boolean cube.

This choice of source and representation is essential. [Theorem 6.18](https://eccc.weizmann.ac.il/report/2026/316/download/#page=51) gives polynomial size on the very same source if the factors can be quadratic. Direct substitution for a signed AND would allow precisely that increase. I grant the paper's affine substitution for bit pigeonholes and the [earlier partition argument for helpers](how-many-gate-names-shorten-a-quadratic-semantic-gap-proof.md). The steps here are to handle the *printed* products and prefix gates, including the sign changes, and find a common partition for all of them despite dense input forms.

## Two restrictions using all source edges

Use the [slot generator](../experiments/two_families_of_odd_demands_on_the_same_slots.py) with three special labels on each side, no extra even left label, $`s=2(h+1)`$ odd spares, a neutral spare of even demand and $`m=s+5`$ slots. Each slot has $`w=s+4`$ bits $`X_{j,i}`$ with zero-based indices. The first $s$ are the odd spares. The last four give the rectangle choices. If all bits are zero the slot is neutral. The local guards $`X_{j,i}\sum_{a\gt i}X_{j,a}=0`$ force at most one bit by considering the last two ones. An extra bit $z$ is the pin.

At zero the six special and $s$ spare demands are odd, with disjoint events within each slot. Their number exceeds $m$. At one only five specials are required. They and the $s$ odd spares fill every slot. Taking the first rectangle choice in slots zero through four and any permutation of the odd spares on the remaining slots is legal. In particular every solution satisfies

```math
u_6=1+\sum_{i=0}^{w-1}X_{6,i}=0 .
```

Use the [two restrictions](the-price-of-a-vacant-slot-on-both-signed-pins.md#lower-bound-through-every-physical-name). At zero take the first real choice on each of the first seven slots except the second choice in slot two. At one keep the five real choices above and set slots five and six neutral. In the second restriction $`u_6=1`$ identically. This tests an alleged derivation on the true branch.

For $`0\le i\le h`$ and $`0\le j\lt h`$ retain the edge variable $`x_{ij}`$ of the complete functional principle. In both restrictions set

```math
X_{7+j,i}=X_{7+h+j,h+1+i}=x_{ij}
```

and all remaining free bits to zero. The neutral equation cancels on the two copies. The real equations and pin are satisfied, every guard becomes a sum of same-hole conflicts or zero, and the only remaining global equations are two copies of each $`1+\sum_j x_{ij}=0`$. A hole may be vacant in both copies.

## Paying every initial equation

The preprint's axioms are the products $`P_i=\prod_j(1+x_{ij})`$ and every pair product at a common pigeon or a common hole. All calculations in this section are in the Boolean quotient. To obtain one odd row, for $`0\le a\le h`$ use

```math
Q_a=\prod_{j\lt a}(1+x_{ij})+1+\sum_{j\lt a}x_{ij}.
```

Start with the identically zero $`Q_0`$. From $`Q_a`$ infer $`(1+x_{ia})Q_a`$ and add the $a$ functionality pairs $`x_{ij}x_{ia}`$ one at a time. This gives $`Q_{a+1}`$. Finally add $`P_i`$. Every partial sum here has a polynomial representation with affine factors, keeping the long product intact. Each use of one premise can repeat it. This derives the needed rows using binary steps.

Partition the source cube by $r$ common affine queries. The indicator $`\chi_c`$ of a cell $c$ is one product of affine forms. On each cell choose **total affine maps** for the old primary bits, agreeing there with the primary substitution just described through the writer's inverse chart. Require that the product of the two input literals of every old AND, after this choice, has only collision pairs as its squarefree terms of degree two. For instance, one input may be constant or both inputs may use only one hole. In the concrete prints below only one query is needed.

Give the pads their signed constants. Map each AND output to the affine part of its product after Boolean reduction. Respect its sign. Map each private XOR prefix to the signed affine sum of its actual predecessors. Send each formal complement to one plus the image. Denote the resulting total map by $`\Phi_c`$. Here is a binary derivation of the initial lines weighted by $`\chi_c`$.

1. Add individual collision axioms to obtain each difference between the product and its affine part. This is the AND equation under substitution. Multiplying by $`\chi_c`$ is a one-premise consequence. Every weighted signed product clause follows from the weighted gate equation since the pad values are fixed. Pad clauses, complementarity and field equations vanish identically.
2. For each mixed row, first retain its actual products of primary literals with all affine sign corrections. On this cell its value equals the writer's prescribed sum of the restricted core equations. Build that sum by binary additions of the odd rows and collisions, then multiply by $`\chi_c`$. Equality on the cell makes the two weighted representations equal on the whole cube. Rewriting to the displayed sum of weighted products is a one-premise inference.
3. Add the corresponding weighted AND errors individually. The result is the weighted XOR row computed with the chosen output names. Prefix equations hold identically by construction. The last parity equation is this weighted row, so each weighted forbidden corner follows from it alone. This uses every routed correction even when products are shared across rows.

All initial steps together use at most $`\mathrm{poly}(N,h)`$ distinct products per cell for the stated layouts. No total from outside the source is available as an axiom.

## Price of a whole proof

Transport line $f$ as $`\chi_c(f\circ\Phi_c)`$. On the cell a binary inference is sound by evaluation at the mapped point. Off it all three weighted lines vanish. One old product maps to at most one product because every coordinate of the map is affine. Equal old product functions have equal images under a fixed total map. Thus the distinct-product cost is bounded even for arbitrary reuse of lines, with no factor for their number.

At zero the conclusion is the cell indicator. At one the equation for $`u_6`$ also gives the cell indicator because the chosen pair of vacancies makes its left side one. Add all indicators by binary steps to obtain one. Partial sums require only products already present as indicators. In total the source refutation uses at most

```math
2^r\bigl(S+\mathrm{poly}(N,h)\bigr)+\mathrm{poly}(h)
```

distinct nonzero products. Under Corollary 6.13 this forces $`S=2^{\Omega(h)}`$ for polynomial length prints and $`r=o(h)`$. Ordinary binary calculations with repeated powers or literal variables give semantic lines by evaluating on the Boolean cube and replacing complements. Each old monomial costs at most one product. This conversion concerns size and allows dynamic reuse. It makes no claim about verification of general semantic steps.

[Lean](../lean/TransportingAffineProductsByCells.lean) checks preservation of a binary consequence, transport of a proof over a given list of allowed product functions, the length of the combined lists, and the final sum for any partition and target true on the corresponding images. The source certificates, closure of affine factors and the preprint theorem remain separate hypotheses of the application. Lean 4.19 with trust zero and warnings as errors reports no axioms for the binary consequence, at most propositional extensionality and quotient soundness for the other declarations.

## A short print with dense inverse

The [writer](../experiments/mixing_the_slot_primaries_through_a_frozen_hub.py) uses the option named `suffix`. Write $`p=mw+1`$ for the number of primaries. Within a slot put $`Y_{j,i}=\sum_{b\ge i}X_{j,b}`$ and $`Y_{j,w}=0`$. Flatten the actual coordinates by $`a=jw+i`$ for $`i\lt w`$ and put $`Y_{p-1}=z`$. For physical primaries $`U_0,\ldots,U_{p-1}`$ before signing, set $`T=U_0`$ and use

```math
\begin{aligned}
Y_a &= U_a+T &&(a\ne 0,2),\\[0pt]
Y_2 &= U_2+U_{p-1},\\[0pt]
Y_0 &= T+\sum_{j=0}^{h-1}\sum_{\substack{0\le i\le h\\i\ne j}} X_{7+j,i}.
\end{aligned}
```

The last sum uses only ordinary coordinates, each $X$ a sum of adjacent $Y$ forms in the same slot. Thus there is no cycle. In reverse, the last equation gives $T$ from $X$, then all of $U$ follow, including $`U_2=Y_2+z+T`$. The form $T$ uses $`h^2`$ off-diagonal bits and all $w$ bits of slot zero. Adding a suffix in an ordinary slot can cancel at most $`h+1`$ of those bits. In slot zero every other suffix leaves its first bit, including at the exceptional coordinate two. Hence every unsigned physical primary involves at least $`h^2+1`$ old source coordinates before restriction.

The common query after restriction is $`T=1+\sum_{j,i\ne j} x_{ij}`$, with the same ranges as in the last display. To obtain an everywhere affine map on one answer, replace the first spare bit of slot zero, formerly zero, by the difference between this expression and the requested answer. All mapped primaries then agree on the cell, with $T$ constant everywhere in the new map. All physical names in the first seven slots and the pin are constant. In every other slot each primary uses at most the edges of its own hole.

In suffix coordinates a guard is $`Y_{j,i+1}(1+Y_{j,i})`$. Except in the first guard of slot zero, each actual product comes from two primaries in the same slot or one of the fixed coordinates. In that exceptional guard the potentially long $`Y_0`$ is multiplied by $`Y_1=U_1+T`$, both of whose terms are fixed after the query. Global rows are affine. Adding rows can only cancel or retain existing product pairs. Thus the condition holds for the **individual** printed gates, independently of row mixing, routing order or sign.

For the compact basis take the sum of the fourth guard in each of seven distinct slots, replacing one of those rows by the sum. The polar rank is fourteen. Add it to each remaining row with fewer than four quadratic terms. Each such row initially has rank at most six, so its new rank is at least eight and it contains at least four products. Retain only elementary row additions preserving the product requirement, for at most thirty further changes. Every primary occurs in some polar. Indeed the common radical before changing coordinates is just the pin direction because the consecutive suffix pairs cover every slot coordinate. In the new chart varying only the pin in the source varies both $`U_{p-1}`$ and $`U_2`$, so no single coordinate direction is radical. The signed writer keeps the resulting basis.

Each ordinary guard has constant length before and after adding the seven-slot row. The exceptional guard costs at most $`O(h^2)`$. The global rows have total length $`O(h^2)`$ since each slot option contributes only a bounded number of labels, and the exceptional first bit occurs in only a bounded number of original rows. The thirty changes increase the total by at most a constant factor. Signing adds at most two primary corrections per product occurrence and a constant. Using the [exact name and clause charges](the-price-of-a-vacant-slot-on-both-signed-pins.md#ordinary-upper-bound-and-the-length-of-the-print) gives $`N=\Theta(h^2)`$ and the same order of clauses. For arbitrary completed row mixtures the general $`O(h^6)`$ bound suffices to give $`2^{\Omega(N^{1/6})}`$ on these input charts.

## Signed controls and limits

The [affine audit](../experiments/affine_cells_of_signed_slot_products_after_collisions.py) checks the prefix identities through nine holes. At two holes the compact files have 111 primaries, 3,699 old names and 14,595 clauses, including 216 product definitions. In the unrestricted substitution before conditioning there are 80 offending quadratic terms across 34 gates. In each cell all 13,940 parity clauses and 655 others pass. Seven parity rows retain a nonzero residual. A second chart called `hub` uses a dense change on the frozen block, adding its parity and one common live parity to each active primary. It has 42 offending terms across 20 gates on 518,516 clauses and 131,135 names. Fixing the common parity again suffices. A chart using only frozen mixing already passes without the query.

A separate shear between two holes gives a product taking values $`0,0,0,1`$ on the empty placement, two singletons and their union. Both edges use different holes and pigeons. All collision equations hold at all four points. An affine form would have even sum there. This rules out direct affine replacement modulo collisions for that product. It leaves open other partitions, other encodings and other lower-bound methods.

The [public replay](../experiments/counting_and_replaying_the_affine_cell_slot_files.py) uses the [graphic build](which-graphic-menu-differences-allow-an-actual-choice.md#reproduction-and-scope) via `CMR_GRAPHIC` for witness generation. Signed clauses alone go to the count producer. Independent replay charges the extra gates, repeated powers and final targets as in the [previous comparison](the-price-of-a-vacant-slot-on-both-signed-pins.md#physical-checks-and-limits). Here are the operations checked at two holes, with depth twelve in every case. The positive proof gives all eleven neutral exclusions at once.

| Chart | Pin | Additional XOR | Additional AND | Operations on sign zero | Operations on sign one |
| --- | --- | ---: | ---: | ---: | ---: |
| Suffix | Zero | 17,358 | 15,744 | 554,661 | 555,448 |
| Suffix | One | 16,469 | 14,929 | 503,163 | 503,895 |
| Hub | Zero | 18,728 | 15,715 | 1,250,079 | 1,249,803 |
| Hub | One | 17,818 | 14,881 | 1,184,016 | 1,183,751 |

All sixteen full replays passed, including the smaller controls. The compact writer was separately checked at selected widths through 26 holes, where it gave 3,423 primaries, 113,966 names and 448,991 clauses. No full proof was generated at that last width. The numerical checks establish the encodings and the charged comparisons on small files. The asymptotic size conclusion depends on the stated source theorem. It does not lower-bound the cost of finding an actual legal word, and it gives no complexity class separation.
