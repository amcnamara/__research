# How much degree the measured triple names save

December 15, 2026. Family 947.

**The measured equations divide ordinary binary proof degree by three, up to rounding and one extra degree.** The argument covers arbitrary dynamic proofs on the activated triple input. It also gives an exact test at either disputed cap, including all the unused slack names. No implication-search presentation is required.

## Input and comparison

Take the [single mixed quadratic map](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision). Let $H$ be the list of active corner indicators on $n$ old bits, each a product of three literals on distinct bits. Let $M$ be the measured equations, spanning the prescribed rows after any invertible affine change on the $`N=3+n+\binom n2+9\binom n3`$ physical bits. Use ordinary polynomial calculus over $`\mathbb F_2`$ with a Boolean equation on every bit. Degree is charged in the formal polynomial ring before cancellation with other lines. At every stage one can reuse a lower-degree line obtained by addition. There is no rule introducing fresh variables.

For an unsatisfiable instance let $D$ be the minimum refutation degree of $H$ and $d$ that of $M$. Then

```math
 \boxed{\max\{3,\lceil D/3\rceil\}\le d\le
 \max\{3,1+\lceil(D-1)/3\rceil\}.}
```

For example, for $D=7$ the degree is three. The interval for $D=8$ is three to four. The criterion below decides between the endpoints. There is no assertion that both endpoints occur at a particular source degree.

[Pago, CSL 2023, pages 5–6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol252-csl2023/LIPIcs.CSL.2023.31/LIPIcs.CSL.2023.31.pdf#page=5) explains how extensions can represent a product of four variables as a product of two new names. Here all pair and triple names are already part of the instance, the derivation is ordinary, and every extension needed for rearranging an old monomial must be justified on the given rows. [Atserias and Ochremiak, Lemma 7](https://arxiv.org/pdf/1711.07320v2#page=21) gives a bounded-substitution transfer under bounded local hypotheses. It does not identify the exact multiplication rule with these names. The earlier [midpoint proof](what-a-negative-midpoint-search-proves-on-the-measured-bits.md) appended to a fixed ordered list. Multiplying a sum of old monomials now requires reconciling different partitions even after arbitrary cancellations.

## The test on the old variables

Let $`R_{\le j}`$ be the space spanned by squarefree old monomials of degree at most $j$, in the Boolean quotient, zero for $`j\lt0`$. Fix an integer cap $`d\ge3`$. Start with the span of $H$ and iterate the following rule to stability inside $`R_{\le 3d}`$.

* Take the intersection of the **current span** with $`R_{\le 3d-3}`$.
* Multiply a basis of this intersection by every squarefree monomial of degree at most three. Reduce repeated powers and adjoin the resulting lines.

Write $`C_d`$ for this space. Its construction uses just linear algebra in dimension $`\sum_{i=0}^{3d}\binom ni`$, with out-of-range binomials zero. The parent cutoff is essential to this simulation. A product may cancel to low degree only after several new lines are combined.

**Exact criterion.** The measured rows refute at cap $d$ if and only if $`1\in C_d`$. One may use the publicly recovered cubic basis instead of $H$. Its span differs by an invertible affine change of old coordinates. This preserves all the degree filtrations, and the span of the allowed multipliers is the entire space of degree at most three. The same criterion holds above the floor of three if affine equations on the recovered input bits are added as physical pins and their corresponding forms are adjoined to the initial old span.

To see the numerical bounds, map a measured proof to old squarefree functions as below. Each step multiplying by a physical variable becomes a sum of multiplications by monomials of degrees at most three from a parent of old degree at most $3d-3$. Ordinary old polynomial calculus simulates these products successively at degree at most $3d$. Every square reduction costs at most the degree of the unreduced expression. Conversely an old proof of degree $D$ reduces to a computation by this rule when $`D-1\le3d-3`$, since that bounds every nonzero multiplication parent. An old Boolean equation reduces to zero. The only remaining lower bound, $`d\ge3`$ without external pins, is the [injective polar argument](what-a-negative-midpoint-search-proves-on-the-measured-bits.md#acquiring-the-short-equations). No nonzero affine line is initially available even after arbitrary row additions at cap two.

## Multiplying and sorting

In hidden coordinates the two anchors $a,b$ are one and $r$ is zero at degree three. For instance

```math
 r=r(ab+1)+b(ra),\qquad
 a+1=a(ab+1)+b(a^2+a)+(ab+1).
```

Exchange $a,b$ in the second identity for $b+1$. The already proved [acquisition](what-a-negative-midpoint-search-proves-on-the-measured-bits.md#acquiring-the-short-equations) supplies affine names $`Q_U`$ for all squarefree products on sets $U$ of at most three old sites. Take $`Q_\varnothing=1`$. The activation of a corner gives the corresponding linear combination of these names, including its true constant. At cap three we have

```math
 Q_{A\cup\{i\}}+Q_A x_i=0 \qquad (|A|\le2).
```

The claim includes a repeated site, via the old Boolean equation. All these lines have resulting degree at most two. A product with an affine factor means individual variable multiplications, scalar multiples and additions. All original equations in hidden coordinates can be restored from the mixed row span, using physical Boolean squares to undo any input square reduction. The public acquisition can also be performed by cap-three linear algebra with recorded derivations.

Sort each old monomial by index, split it into consecutive groups of three with possibly a shorter last group, and replace each group by its $Q$ name. Extend this representation linearly. Multiplication by a monomial of at most three bits first uses its single affine name. A parent of old degree at most $3d-3$ has a representation of degree at most $d-1$, so this step fits. It remains to put the result in canonical order.

For groups with two fixed entries $A,B$ and a moving entry $i,j$ respectively, abbreviate $`Q_A,Q_B`$ by $u,v$ and the augmented names by $`u_i,u_j,v_i,v_j`$. Blanks are allowed, with value one and no addition to the underlying set. Derive

```math
 x_i v_j + x_j v_i =
 x_i(v_j+v x_j)+x_j(v_i+v x_i).
```

The right side is derived at cap three and the left has degree at most two. Only now multiply by $u$. Add $`(u_i+u x_i)v_j+(u_j+u x_j)v_i`$ to obtain

```math
 u_i v_j+u_j v_i=0 .
```

Again the line has degree at most two. If there are $s$ occupied groups, weight this **result** by the other $s-2$ affine names. Its cost is $`\max(3,s)`$. [The Lean check](../lean/SwappingTwoProductSlotsInPolynomialCalculus.lean) proves the exchange and this last bound with the four local naming equations as hypotheses, using subtraction to allow any field. It ran at trust zero with Lean 4.19.0, mathlib `c44e0c8ee` and the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

Cross-group transpositions and free within-group permutations generate every slot ordering. To erase a repetition, bring the two occurrences into one group, where replacing one by a blank leaves the set and hence the name unchanged. Continue until there are no repetitions, then sort, moving blanks to the end. The number of groups never increases. This rewrites every outgoing product separately without assuming any of its individual monomials vanishes. Add all corrections to the product of the **whole parent** with the multiplier. The result is the canonical representation of the next old line, so all its cancellations are now available.

## Exact effect of the slack bits

In fact we get an identity for every line, including on satisfiable inputs. In a hidden presentation write $`w_1,\ldots,w_m`$ for the $`m=8\binom n3`$ slack bits. In a measured polynomial $f$ substitute

```math
 a=b=1,\qquad r=0,\qquad y_{ij}=x_ix_j,\qquad
 z_{ijk}=x_ix_jx_k,
```

leave the slack bits free and reduce all squares. Write the result as $`\sum_S w_S f_S(x)`$, with $`w_S=\prod_{i\in S}w_i`$. For formal $f$ of degree at most $d$,

```math
 f\text{ is derivable at cap }d
 \quad\Longleftrightarrow\quad
 f_S\in C_d\cap R_{\le3(d-|S|)}\text{ for every }S .
```

For necessity, fix every slack to any Boolean pattern throughout the derivation. Each physical variable becomes a polynomial of degree at most three. Every measured axiom maps to the old span or to zero. Every multiplication has a parent of formal degree below $d$, so the old rule applies. Sum the images over all patterns supported in $S$. This extracts $`f_S`$ by parity. The degree bound follows because each distinct slack in a term uses up one of its physical factors.

For sufficiency, derive the canonical representation of each coefficient at cap $d$ by the preceding algorithm. Its resulting degree is at most $`d-|S|`$, so multiply it by the indicated slack names. Sum. To recover $f$ itself, expand in hidden coordinates. Every term can be reduced to exactly the same canonical representation by replacing the anchors with constants, deleting repeated slack factors with their Boolean equations, and performing the exchanges on the other factors. The anchors and Boolean identities are weighted only after they are available. With the other factors counted, each exchange still fits $d$. Thus the difference from the stated sum has a derivation at that cap.

This uses the [free-coordinate coefficient argument](free-boolean-coordinates-on-the-satisfiable-parity-branch.md#exact-proof-spaces-after-adjoining-variables) at a common cap throughout. The new feature is the factor three inside the old filtration, together with the exact parent condition. In particular, the dimension left after quotienting all physical polynomials of degree at most $d$ by the derivable ones is

```math
 \sum_{j=0}^{\min(d,m)}\binom mj
 \left(\dim R_{\le 3(d-j)}
       -\dim(C_d\cap R_{\le 3(d-j)})\right).
```

Every summand is attainable before quotienting by packing its squarefree monomials. The description of an arbitrary slack coefficient uses hidden coordinates. The refutation test itself needs only the public old cubic span.

## If we cannot reuse a degree fall

For the same unsatisfiable pair, let $`E_H,E_M`$ be the static Nullstellensatz degrees. Here every summand is a multiple of an original equation, including the Boolean equations, and the degree of each multiple is charged before it is added. Then

```math
 1+\lceil E_H/3\rceil\ \le E_M\le\ 2+\lceil E_H/3\rceil .
```

Each nonzero measured equation has degree two, by polar injectivity for mixed rows and directly for Boolean squares. At static degree $e$ every multiplier has degree at most $e-2$. Project with all slacks zero as above. In the Boolean quotient we obtain a combination of old axioms with multipliers of degree at most $3(e-2)$. Lifting this identity back to formal polynomials requires only Boolean reductions at degree $3(e-2)+3$. This proves the first inequality.

In the other direction, each activated linear combination is available at static degree three. Indeed with $`L_C`$ the affine linearization using $a$ for the constant, we have

```math
 r(rw_C+L_C)+w_C(r^2+r)+rL_C=rw_C .
```

The last term on the left is in the original row span. Add the activation row and correct $a$ by the displayed anchor identity. Each local naming relation also costs at most three statically. For three distinct entries expand the pair times the remaining old bit and compare with the defining order. For repeated entries use the corresponding Boolean equation in that expansion. The swap now costs at most **four**, since multiplication by $u$ must pay for the entire first displayed derivation of the middle relation. With $s$ groups this gives static cost at most $s+2$.

Reduce each old multiplier against a cubic axiom to squarefree form. It has degree at most $`E_H-3`$. Multiply the linearized axiom by the packed multiplier, at cost at most $`3+\lceil(E_H-3)/3\rceil`$. Every expanded summand has at most $`\lceil E_H/3\rceil`$ groups, counting the possible name from the axiom. Sort with the static swap bound and add the corrections. The old Boolean multiples vanish on reduction. The resulting sum is exactly the canonical representation of one. This proves the upper bound and charges all intermediate multiples even if their leading terms cancel.

### A static obstruction on an actual measured file

Use a height-six pyramid with seven sources. Each next level takes consecutive pairs of the previous level as parents. Require the sources to be one and the sink to be zero. Use four corners with the same two padding bits for each unit requirement. The other rows are $`x_p x_q(1+x_v)`$ on parents $p,q$ and child $v$. This gives 53 activations on 30 old bits, hence 37,008 physical bits. At ordinary degree three obtain $`1+x_px_q`$ from $`1+x_p+x_p(1+x_q)`$, multiply the result by $`1+x_v`$ and add the propagation axiom. Continue to the sink. Thus the measured minimum is exactly three.

For comparison grant the reversible pebbling interpretation of [de Rezende, Meir, Nordström and Robere, Theorem 3.1](https://arxiv.org/pdf/2001.02481#page=7) and the [earlier static test](static-pebbling.md). Here the bound is on the multiplier alone. At measured static degree four the old multipliers have degree at most six. Set both pads to zero. On subsets of the 28 pyramid vertices, allow a toggle of vertex $v$ if all its parents are present and there are at most six other vertices besides the parents and $v$. Sources have no parents. A squarefree multiple of a propagation or source equation under this bound is zero or a difference across one such step. Sink multiples are supported only on sets containing the sink.

The component of the empty set has exactly 1,244,442 members and none contains the sink. Summing coefficients over this component annihilates every allowed multiple but takes value one on the constant. Thus the measured static degree is at least five. The computation below builds this component directly.

## Proof size and word choice

For a dense change of variables, expanding a single degree-$d$ monomial as a product of affine forms can write as many as $`(N+1)^d`$ terms before collection. The packing simulation allows this factor as well as polynomial overhead for sorting and restoring the rows. The degree result alone gives no polynomial comparison of sizes for arbitrary growing $d$.

The [sparse printer](../experiments/reading_triangle_components_before_a_physical_pin.py) has a stronger property. Leave its first two old coordinates idle and take the common mask from the first inactive slack. Setting all slack bits to zero sends each physical variable to zero, one or a single old squarefree monomial. Thus even for a densely mixed spanning list of output rows, each axiom has a polynomial-size simulation by old axiom addition and Boolean reductions. Each variable multiplication uses at most three successive old multiplications and reductions. No monomial branches into a sum during projection, and every reduction has polynomial cost in the input and written proof size.

For instance use only the [old expanding single-corner source](polynomial-calculus-degree-on-both-full-five-row-gap-printers.md#the-proof-degree-of-the-signed-source) and add two idle inputs. Fixing the idle bits preserves the lower bounds by restriction. The old degree is $`\Omega(n)`$ by [Mikša and Nordström, Corollary 4.14](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=23). Apply [their Theorem 2.3](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=8) on the old variables to get old proof size $`2^{\Omega(n)}`$. Since $`N=\Theta(n^3)`$, all invertible input mixes cost degree $`\Omega(N^{1/3})`$ and the sparse printer above costs size $`2^{\Omega(N^{1/3})}`$.

For a positive promise, suppose each false next-bit trial along feasible prefixes in the recovered chart refutes within a fixed measured cap $`d\ge3`$. Test both extensions by the old closure and take a surviving one. Soundness leaves every actual extension available, and the promise excludes every dead end. Lift the final word by the public section and check it against the input. This is polynomial for fixed $d$. Without the promise a surviving trial may still have no witness. These are restricted proof and search results, with no complexity-class consequence.

## Reproduction

Run `python3 -B experiments/repacking_monomials_on_the_measured_activation_rows.py` with assertions enabled. The [replay](../experiments/repacking_monomials_on_the_measured_activation_rows.py) checks formal products, including all Boolean corrections. Term counts sum monomial occurrences in the recorded lines under its addition convention.

* On 204 physical bits the 3,136 ordered pairs of sorted triples with repetition on six sites cost 55,213 operations and 371,031 terms in all, at degree three. A four-group test on 2,061 bits cost 1,354 operations and 7,991 terms at degree four.
* Independently saturating the physical squarefree degree-three space on 18 bits gave the predicted quotient dimensions for all 256 activation subsets of a single old triple, each mixed separately. With $k$ active point indicators the old span has dimension $k$ and contains one exactly at $k=8$. The formula gives $`37(8-k)+56[k\lt8]`$, hence 352, 315, 278, 241, 204, 167, 130, 93 and zero.
* The height-one pyramid on 108 bits and 127 rows took 178 operations and 536 terms. Apply the involution adding one and the sum of all bits to every input, then add the sum of the first 126 rows to every row. The resulting rows have 727 to 977 terms. The compiler used the map. The independent replay and public cubic recovery used the new rows. Degree stayed three, while the written cost rose to 8,340 operations and 10,942,967 terms.
* Height six took 2,093 operations and 6,167 terms on the 41,502 rows. At both heights deleting the one sink activation for two zero pads gives a checked physical word with every pyramid bit one. The original refutations leave nonzero residuals of six and five terms respectively.
