# Affine span of ordinary clauses inside a parity state

Consider the actual connected high-girth ordinary family with **one forbidden corner per distinct ternary scope**. For every signing, every set $H$ of at most $`\lfloor\beta n\rfloor`$ rows and every affine hyperplane $A$ of the raw bits,

```math
                         \mathop{\mathrm{aff}}\nolimits\bigl(A\cap\mathrm{SAT}(H)\bigr)=A .
```

The satisfying words supply an explicit basis of differences, computable from the signed rows. Thus even a linear-size packet cannot advance a proof step that accepts *all* its passing branches, forgets their individual answers and infers a new parity constraint over the incoming hyperplane. This identifies the step required by the one-parity scan on the four-corner reprint. The conclusion also holds for systems of many parities under the pivot condition below, including systems of positive linear rank. [Genuine single-corner scope and expansion](linear-degree-zero-loss-on-the-printed-five-row-gap.md) · [One-parity scan on the four-corner reprint](one-affine-residual-on-a-genuine-parity-gap.md)

## Two free sites suffice at codimension one

Every nonempty subfamily $U$ of $H$ has at least $`|U|+2`$ neighboring sites. For $`|U|=1`$ use proper arity three. For $`|U|\ge2`$ use $`\lceil15|U|/8\rceil\ge |U|+2`$. After deleting any two prescribed raw sites, Hall's condition still holds. A bipartite matching therefore assigns each row a distinct available site. Setting just its assigned literal true satisfies the entire packet and leaves the two reserved sites free. This is the distinct-representatives theorem applied to the actual variable lists. [Hall, *On Representatives of Subsets*, 1935](https://doi.org/10.1112/jlms/s1-10.37.26)

Write the hyperplane as $`a\cdot x=b`$ and choose a pivot $p$ in the support of $a$. For each $`i\ne p`$ reserve $p,i$ while matching the rows. With all other unmatched sites set to zero, assign $`x_i`$ first zero, then one, and in each case solve for $`x_p`$. The two resulting words both satisfy $H$ inside the hyperplane. Their difference is $`e_i+a_i e_p`$. As $i$ varies these form a basis of $`\ker a`$. Such pairs also show that both values of any proposed additional independent parity occur on actual satisfying inputs. They have explicit full native extensions attaining zero packet loss in either printer at either anchor.

At codimension two a single row can force a fresh pin. Pin two of its sites to their forbidden values and the remaining literal is forced true. A version without any individually pinned bit sets $x=y=z$ on the row $`(x\lor y\lor z)`$ by two parity equations. Only $111$ remains of the two formerly feasible words. More generally, if a flat projects onto the three sites with rank $d$ and the forbidden corner is reachable, the clause removes a fraction $`2^{-d}`$. When $`d\ge2`$ the remainder occupies more than half the flat, hence spans it. At $d=1$ precisely one projection value survives. These statements concern a single forbidden corner.

## Many parities with separated pivots

Let $`A=\{x:Lx=b\}`$ with $L$ of row rank $r$. A pivot set $P$ consists of $r$ sites whose columns are independent. In the primal graph, distinct sites are adjacent if they occur together in a row. Suppose the distinct sites of $P$ have pairwise primal distance at least three. The source scopes are linear, so two distinct rows share at most one variable.

For $u$ rows in any nonempty subfamily of $H$, let $v$ be the number touching $P$. Each such row touches exactly one pivot and contributes two sites outside $P$. These $2v$ sites are distinct. Two rows at one pivot cannot share another site by linearity. Rows at different pivots sharing a nonpivot would give distance at most two. The original $15u/8$ neighbor bound also loses at most $v$ sites. Therefore the number of remaining neighbors is at least

```math
                    \max(2v,\ 15u/8-v)\ \ge\ 5u/4 .
```

Since this is strictly greater than $u$, Hall still gives a row-saturating matching after deleting **all of $P$ and any one additional site**. More generally the calculation gives $`2\lambda u/3`$ at starting expansion $`\lambda u`$, so any fixed $`\lambda>3/2`$ suffices.

For each $`i\notin P`$, use a matching avoiding $`P\cup\{i\}`$, fix its matched literals true, and fix all other nonpivots except $i$. Solve the invertible system on $P$ first at $`x_i=0`$ and then at $`x_i=1`$. The difference has its sole nonpivot one at $i$ and lies in $`\ker L`$. The $q-r$ such differences are independent and span the kernel. A matching avoiding just $P$ also yields a satisfying base point. All claims hold for every right side $b$. In fact for an $h$-row packet each of these matched completions lies in a satisfying flat of dimension $q-r-h$ obtained by fixing the $h$ matched literals and imposing $Lx=b$. Each kernel basis direction occurs in one of these flats.

The proof gives a quantitative test of a proposed fresh parity. For $`q>r`$, choose one of the $q-r$ witness pairs uniformly, then choose a fair endpoint. Every output satisfies the original packet and the incoming flat. Every parity varying on $A$ takes each of its two values with probability at least $1/(2(q-r))$, since it varies on some basis direction. Given the proposed parity, that particular pair instead exhibits both values deterministically. All computations take polynomial time in the actual packet and matrix. [Augmenting paths and construction of both words](../experiments/affine_spans_of_sparse_single_corner_packets.py)

## When separated pivots exist

Write $D$ for the largest closed radius-two ball of the primal graph, so $`D\le1+\Delta^2`$ for primal maximum degree $`\Delta`$. If every nonzero row combination of $L$ has support greater than $(r-1)D$, a greedy scan finds the required pivots. After $`j\lt r`$ independent selections, at most $jD$ sites are blocked by their balls. A nonzero linear functional annihilating the selected columns gives a nonzero row combination. Its support contains an unblocked site whose column is independent of the selected columns. Scanning skipped dependent columns never needs to be repeated, since dependence on the old span implies dependence on the enlarged span.

This includes growing codimension. For a fair $r$-by-$`q`$ binary matrix, each fixed nonzero row combination has independent fair entries. A union bound puts the chance of any such support at most $q/4$ below $`2^r e^{-q/8}`$. Thus, for example at $`r=\lfloor q/(8D)\rfloor`$ on these bounded-degree sources, full rank and the distance condition hold with probability tending to one. All right sides, signs and eligible packets on that fixed source are then covered simultaneously. A deterministic alternative selects at least $q/D$ mutually separated sites greedily, puts an identity matrix on any desired number of them, and chooses the remaining columns arbitrarily. These examples use dense parity information while preserving the full local affine span.

A proof may still branch on several answers and retain different affine states for the different branches. A nearby pair of pins already exhibits the codimension-two counterexample. The result rules out inferring an additional affine equality from all local passing assignments in the covered states. It does not imply a lower bound for arbitrary affine-state DAGs or an efficient constructor satisfying the entire hard formula.

## Finite checks

On all 512 signings of a seven-site three-clause path, all 254 hyperplanes had the predicted true affine hull, giving 130,048 complete checks. Independently constructed samples contained 4,550 satisfying points. Separated higher-rank controls verified 2,352 literal witnesses, 542 full subfamily bounds and 2,876 proposed varying parities. On a 129-site path, 24 dense rank-four systems gave 6,024 additional matching witnesses. On one triple, 168 of 672 tested rank-two lines lost one of their two endpoints. Both native modes and anchors verified 8,360 literal rows on the higher-rank witness pairs. [Reproduce the exact span and literal tests](../experiments/check_affine_spans_of_sparse_single_corner_packets.py)
