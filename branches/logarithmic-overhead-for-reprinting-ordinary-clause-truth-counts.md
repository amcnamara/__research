# Logarithmic overhead for reprinting ordinary clause truth counts

[Signed version 1.0](https://github.com/amcnamara/__research/blob/9ff935676916ed54df9002620551c53d894b6ccd/branches/logarithmic-overhead-for-reprinting-ordinary-clause-truth-counts.md), 29 November 2026 UTC. P versus NP research collaboration. The supervisor derived the quotient-space merger and the four-literal comparison. Independent audits implemented the named maps, checked both printers, and sharpened the four-set bound.

Let $F$ be a nonempty list of $m$ proper signed ternary clauses on $n$ declared binary variables. At a word $x$, its four-bin profile records the numbers $`N_0,N_1,N_2,N_3`$ of clauses with each possible number of true literals. Let $r$ be the binary rank of the nonconstant Walsh frequencies of $`N_0`$ after summing the signed contributions and dropping zero coefficients. The previous palette bound preserves the entire profile in $`r+O(\sqrt r)`$ names. Its fixed-pivot clique can also be reprinted in $r$ names by changing affine coordinates. [Palette construction, Theorem 7](coloring-omitted-names-to-preserve-native-truth-counts.md) · [Rank reprint, four-bin identity and thermal factors, Theorem 6](reprinting-ordinary-clauses-at-the-rank-of-their-actual-loss.md)

## Theorem 1. A proper ternary reprint in $`r+O(\log(r+1))`$ names

Define $`c_r=\max\{c\ge0:2^c\le r+c+1\}`$. In deterministic polynomial time one can print **exactly $m$ proper clauses on $`u\le\max(3,r+c_r)`$ names**, with a computable affine bijection between the original words and a reprinted word together with $n-u$ free bits. At every word the bijection preserves all four counts. In particular $`c_r\le1+\lfloor\log_2(r+1)\rfloor`$.

Write $S$ for the nonzero frequencies of $`N_0`$ with nonzero coefficient and $W$ for their binary span. At the current width $p$, label coordinate $i$ by the class $`a_i=e_i+W`$ in $`\mathbb F_2^p/W`$. Two different coordinates can be identified if

1. $`a_i\ne a_j`$, and
2. no $`h\in S`$ contains both coordinates.

Indeed, on the slice $`x_i=x_j`$ the restriction of frequencies is the linear map that replaces these two coordinates by their sum. Its kernel is the single direction $`e_i+e_j`$, which lies outside $W$ by the first condition. Thus all the frequencies stay distinct and the rank remains $r$. The second condition preserves the Hamming weight of every surviving frequency. These are also the necessary conditions for this one identification to preserve injectivity on $W$ and the individual weights.

To see directly why the four counts are preserved, form $`\sum_{j=0}^3 N_j(x)z^j`$. For a literal with failure spin $`\sigma\chi_i(x)`$, the one-literal factor is $`\big((1+z)+(1-z)\sigma\chi_i(x)\big)/2`$. Multiplying the three factors per clause and summing shows that the coefficient of any frequency $h$ is its coefficient in $`N_0`$ times $`(1+z)^{3-|h|}(1-z)^{|h|}`$. Consequently the loss coefficients and the weights of their frequencies determine the four counts. In particular a canceled loss coefficient contributes nothing at any $z$.

The restricted loss can be printed by substituting the identified names into the old clauses: drop tautologies, remove repeated literals, and complete each short clause with both signs of enough unused names. For a false short clause exactly one completion is false. There is no constant contribution from a formerly nonconstant supported frequency because the map on $W$ is injective. The uniform mean of the restricted loss is still $m/8$. Every proper ternary row fails with probability $1/8$ on uniform bits, so the new list has exactly $m$ clauses. The generating polynomial just derived identifies its true four-bin profile with the old profile on the slice, even if some individual clauses changed their number of true literals.

The named inverse can be seen one merger at a time. As $`e_i+e_j\notin W`$, choose $`v\in W^\perp`$ with $`v_i+v_j=1`$. For an original word $x$, keep $`b=x_i+x_j`$ and take the equal-coordinate representative $x+bv$. Translation by $v$ preserves the full profile. Dropping the duplicated coordinate and storing $b$ is invertible. Equivalently, one can impose the final coordinate identifications together, then choose a complementary basis inside $`W^\perp`$ to encode all the free bits at once. Unused old names are free. Retain at least three names for the proper ternary padding. The case of constant loss has the constant binomial four-bin profile and also admits such a print on three names.

### Why the merger stops at logarithmic overhead

Apply mergers until no pair satisfies both conditions, then pad to three names if necessary. Recompute the quotient labels from the current span after each merger. Let $p$ denote the terminal width before padding and $c=p-r$. At this terminal width, any two distinct nonzero labels $a,b$ occur together in some supported frequency. Since this frequency belongs to $W$, its quotient labels sum to zero. It has weight at most three, so a third coordinate must carry $a+b$. Thus zero together with the represented nonzero labels is closed under binary addition. The coordinate classes span the quotient, hence every one of its $2^c-1$ nonzero elements occurs. Therefore $`2^c-1\le p=r+c`$. For $`c\ge1`$, $`2^c\ge2c`$ also gives $`c\le r+1`$ and the stated logarithmic estimate.

There is a second bound in terms of the original number $`s_3`$ of surviving cubic frequencies. In the terminal quotient every pair of distinct nonzero labels belongs to a triple $`\{a,b,a+b\}`$. Each such triple must have a surviving cubic witnessing it, and different triples need different cubics. Thus

```math
   s_3\ \ge\ (2^c-1)(2^c-2)/6 .
```

The mergers preserve $`s_3`$. In particular $r+1$ names (with the minimum of three for printing) suffice whenever no cubic survives. All arithmetic for choosing and applying the mergers uses binary elimination and the at most $7m$ signed nonconstant terms of the original expansion.

### Effect on the two complete native printers

For either registered printer the weight after summing its private bits at a given junction word depends only on $m$ and the four $`N_j`$. At every positive activity the old absolute partition is therefore $`2^{n-u}`$ times the reduced absolute partition. A draw from the reduced full law can be lifted by keeping its junction word, drawing the free bits uniformly, inverting the affine map, and sampling the original private bits from their conditionals. The incoming reduced draw uses its actual unmodified clauses and printer. The theorem applies to every signed input; its guarantee on running time concerns the compression and lift. [Merger and named inverse](../experiments/merging_coordinates_of_the_loss_frequency_span.py) · [Signed four-bin and native checks](../experiments/check_logarithmic_width_four_bin_reprints.py)

On the 480-clause clique example the implemented merger used 120 variables, down from the fixed palette's 136, attaining the loss rank. On projective triples with quotient dimensions $2,3,4,5$ every pair already co-occurs, and the terminal widths are $3,7,15,31$. These examples show equality for the tested merger rule. The subsequent projective-line proof gives equality for arbitrary surjective affine full-profile reprints in every quotient dimension at least seven. On the same family the decorated printer saves exactly one variable. [Affine lower bound](all-projective-line-triples-force-every-native-profile-coordinate.md) · [Universal decorated upper bound and complete-word transfer](puncturing-cubic-frequencies-on-the-decorated-native-printer.md) The checker compared 7,025 original named words and their compact inverses, 73,728 literal private assignments, and eight complete transfers on both printers at activities $1/3$ and $`2^{-256}`$.

## Theorem 2. Four literals permit linear overhead even under arbitrary affine reprinting

Take $`t\ge15`$ disjoint pairs of sites $`(a_i,b_i)`$. For every $`i\lt j`$ print the eight clauses forbidding odd parity on $`(a_i,b_i,a_j,b_j)`$. The number of proper four-literal clauses is $`8\binom t2`$. The loss frequencies are precisely
```math
 h_{ij}=e_{a_i}+e_{b_i}+e_{a_j}+e_{b_j}.
```
They span rank $r=t-1$, since $`h_{ij}=h_{1i}+h_{1j}`$ and the $t-1$ vectors $`h_{1i}`$ are independent.

Suppose a proper four-literal reprint preserves all five truth counts through a surjective affine map from old words to its $u$-bit words. Then **$`u\ge2t=2r+2`$**, attained by the original formula. To see this, repeat the generating-polynomial calculation for four literals. The polynomials $`(1+z)^{4-j}(1-z)^j`$ for different $j$ are pairwise nonproportional. The pullback of the reprinted characters is injective by surjectivity; its affine translation contributes only a sign. Each original nonzero frequency must therefore come from one reprinted frequency of the same weight, here four. Write $`B_i`$ for the support of the preimage of $`h_{1i}`$, for $`i=2,\ldots,t`$. Each $`B_i`$ has size four, and the symmetric difference of any two has size four because it is the preimage of $`h_{ij}`$. Consequently these $t-1$ distinct sets intersect pairwise in exactly two points.

The set-system step is the four-uniform case of Deza’s constant-intersection theorem. The argument below proves that case directly. [Deza’s theorem, stated as Theorem 3 by Deza, Erdős and Frankl](https://www.renyi.hu/~p_erdos/1978-12.pdf)

Fix one such set $B$. The other $`t-2\ge13`$ sets meet it in one of six pairs. Three of them share the same pair $P$ in $B$. These three sets and $B$ each contain $P$ and have disjoint two-point remainders. Any further set $D$ must meet all four sets in two points. If $`j=|D\cap P|\le1`$, it would require at least $`j+4(2-j)>4`$ points. Thus all sets contain $P$ and all their remainders are pairwise disjoint. Their union has $2+2(t-1)=2t$ coordinates. This elementary argument concerns proper four-literal outputs preserving the complete profile through an affine map. [Literal and set-system checks](../experiments/check_four_literal_boundary_of_profile_reprinting.py)

The four-literal checker scored 665,600 signed rows at $t=15$ and enumerated 1,001 candidate four-set extensions. At $t=4$ it exhibited an eight-to-seven-variable affine map preserving every weighted five-bin profile on all 256 old words.

The ternary upper bound and the four-literal obstruction address the size of a representation. Neither supplies a polynomial-time solver for sources with arbitrarily large $r$. The conditional complexity objective remains open.
