# When the old clause ranks cannot price a proposed address

December 17, 2026. BIAS, family 947, r1876. Working proof.

The [first consistency obstruction](what-the-old-clauses-still-allow-at-every-measured-address.md) allows every proposed address. A rank could still change even when no proposal is refuted. Also, a proposed address is only one possible test of the old measurements.

**In binary polynomial calculus the entire filtered quotient can be priced before the public test is chosen.** There are proper old formulas with one solution for which even one filler bit in each of many disjoint blocks suffices. No individual block has enough freedom to change the whole address. The hypothesis for degree $d$ is that every nonzero combination of the affine readings sees at least $d$ different blocks through fillers. With high probability on these sources one may take $d$ of order the square root of the number of old variables. At constant degree the test is polynomial time. The growing-degree obstruction grants the answers for free.

The conclusion applies to an arbitrary second set of test clauses on the readings and its own additional variables. Its consequences in those names are exactly the ones available **without the old system**. The graded dimensions of the combined quotient are a fixed convolution of those for the second test. A test asking for specific readings gives the same ranks and the same spaces of leading forms at every right side. This includes all lower layers obtained by cancelling at the full cap.

These conclusions only concern the contribution from this use of the old clauses. The inhomogeneous rows themselves can and do change. Any procedure that reads the old clauses arbitrarily or uses a different operation still requires a separate argument.

## Local spaces before imposing readings

Over the binary field take Boolean polynomials, reducing squares. Use the [dynamic proof rules](what-the-old-clauses-still-allow-at-every-measured-address.md#removing-a-factor-from-a-mixed-proof) with a fixed cap $`d\ge 3`$. Write $`F_r`$ for the polynomials of degree at most $r$, with $`F_{-1}=0`$. For a system $C$ write $I$ for its line space at cap $d$. Set

```math
 V_r(C)=F_r/(I\cap F_r),\qquad
 G_r(C)=V_r(C)/V_{r-1}(C),\qquad
 h_C(t)=\sum_{r=0}^d\dim G_r(C)\,t^r.
```

Here $`V_{-1}=0`$. Every occurrence of a lower layer uses the **same** cap $d$. An available line of degree at most $r$ can be multiplied by any polynomial of degree at most $s$ if $`r+s\le d`$, using its monomials in turn. Thus products in $V$ are defined with the indicated room. In $`G=\bigoplus G_r`$ we may set all products above $d$ to zero. This gives a graded algebra. Every degree-one element squares to zero since squaring a binary affine form gives itself on the Boolean cube.

A filtered basis consists of representatives whose elements of weight at most $r$ give a basis of $`V_r`$ for every $r$. Use the following two elementary facts.

1. Disjoint systems have the product filtered basis through the cap. Choose representative maps onto the two bases preserving the filtration. The difference between a polynomial and its representative is an available line. For a parent with room, taking representatives before multiplying by a variable has the same final representative as multiplying directly, since the difference can be multiplied. Apply the two representative maps factor by factor to a mixed polynomial. The assertion about multiplication holds on every squarefree monomial product by the one-factor assertion, and then by linearity. The mixed map therefore kills the given axioms and every derivation, and fixes the proposed basis products. They span since each one-factor replacement costs only its own available line times the other factors, with room. This includes all cancellations.
2. Adjoining defined affine output names makes no difference to the quotient layers. Substitution has degree at most one on each name and simulates every step. Conversely each polynomial equals its substitution modulo lines at its own degree or below, by telescoping one name at a time. An affine definition may first be derived at the full cap. Its uses need only the degree of the resulting affine equation. This also handles signing, copies, and invertible affine coordinate changes.

Take an arbitrary disjoint payload and $B$ blocks as in the [old construction](what-the-old-clauses-still-allow-at-every-measured-address.md#the-old-instance). Filler counts can vary. For block $i$ first omit its fillers. Write $`a_i`$ for its activation, $`e_i`$ for the entire local point when activated. Assume the following two local properties.

- The point $`e_i`$ satisfies the block and the equations $`a_i x=a_i x(e_i)`$ are available for each of its variables $x$.
- At $`a_i=0`$ the local system is unrefuted through $d$.

For the graph blocks these hold by the conditional pins and the [graph degree bound](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38) in the stated range. In particular $1$ and $`a_i`$ are independent in the local quotient. Evaluation at $`e_i`$ rules out $`a_i=0`$ as a derived equation. Restriction to zero activation rules out deriving $`a_i=1`$. Complete $`1,a_i`$ to a filtered basis.

Reinsert the free fillers $`y_{ij}`$ with equations $`a_i y_{ij}=0`$. Take the product filtered basis with all filler monomials, omitting just those products involving both $`a_i`$ and a nonempty filler monomial of block $i$. Indeed in the product quotient the omitted vectors span an available subspace. This subspace is stable under multiplication with room. A nonfiller variable of the same block acts on $`a_i`$ by its value at $`e_i`$, a filler in the product stays present even if squared, and other blocks act separately. Thus this quotient by omitted vectors already accounts for all consequences of the added equations.


## A basis simultaneously free in the readings

Let $`L_1,\ldots,L_q`$ be arbitrary affine readings of the old coordinates. For any nonzero binary vector $u$ require

```math
 \#\{i:\text{a filler of block }i\text{ occurs in }u^\top L\}\ge d. \qquad (1)
```

There is a list of old polynomials $`p_j`$, of weights $`w_j`$, such that

```math
                 p_j\prod_{a\in U}L_a,\qquad
 U\subseteq\{1,\ldots,q\},\quad w_j+|U|\le d                 \qquad (2)
```

is a filtered basis before any further constraints. For a satisfiable old formula one can take $`p_0=1`$, the only weight-zero representative. The representatives can be the same for every choice of constant terms of the readings.

To prove this, work in the graded algebra. Filter each layer again by the number of its activation factors, using nested spaces spanned by terms with **at least** a given number. Multiplying by any degree-one element cannot decrease that number on surviving terms. In its own block a positive-degree factor kills an activation in the graded algebra. This follows from the clamping relation for nonfillers and the conditional equations for fillers. Other blocks leave that activation untouched.

Between two successive spaces, separate by the exact set $S$ of activation indices. This piece is shifted in weight by $`|S|`$. It has one fixed activation in each of those blocks. Elsewhere the graded nonfiller factors are taken modulo their activation lines. Multiplication on the piece is multiplication on these remaining factors and the payload, together with the algebra on all fillers **outside** $S$ subject just to their zero squares and the total degree limit. This description follows from the product basis. Any new activation created by multiplication lies in the next space.

If $`|S|\lt d`$, (1) gives $q$ independent pivot columns among those fillers. Replace these $q$ generators by the degree-one actions of the readings on this piece. This is an invertible change. The coefficient matrix on the chosen generators is invertible and the other terms belong to the algebra of the remaining generators. All degree-one elements square to zero in characteristic two, so both the substitution and its inverse respect the defining relations. In particular the coefficients on graph variables can be arbitrary. All products of the remaining basis factors times squarefree monomials in the new generators are a basis on this piece through weight $d$. If $`|S|=d`$ only weight zero besides the activation factors is needed. There is no pivot requirement there.

Lift the factors without the new generators to representatives $`p_j`$ including their indicated activations. Their products with the readings have precisely the specified images in the successive spaces. First lifting bases through the activation filtration and then through ordinary degree proves (2). No computational access to the representatives is assumed.

## Exact effect of a further test

Give the test $T$ independent names $`z_1,\ldots,z_q`$ and any additional fresh variables $v$. Allow arbitrary Boolean polynomial equations of degree at most $d$ on $`(z,v)`$. Connect it to the old system by $`z=L`$, using affine definitions, and write $J$ for the line space obtained **just from the independent test** at cap $d$. Before imposing $T$, (2) and disjoint free variables give unique coordinates

```math
                    \sum_j p_j f_j(L,v),\qquad
                    \deg f_j\le r-w_j
                    \quad\text{on layer through }r.         \qquad (3)
```

After imposing $T$, a line in these coordinates is derivable exactly when **each** $`f_j(z,v)`$ belongs to $J$. One inclusion follows by lifting a test derivation through the affine readings. Once a coefficient is available we can multiply it by $`p_j`$ with room.

For the other inclusion the coefficient condition holds on the old axioms and the new ones and is linear. Suppose the parent has room to multiply by a wire $x$. Expand $`x p_j`$ by (3) with weight bound $`w_j+1`$, obtaining coefficients $`u_{ij}`$. It suffices to consider $`w_j\le d-1`$. The new coefficient at $i$ is

```math
 \sum_j u_{ij}f_j,\qquad
 \deg u_{ij}\le w_j+1-w_i,\qquad \deg f_j\le d-1-w_j.
```

All products are allowed in $J$. Indeed each total fits through $`d-w_i`$. The expansion of $`xp_j`$ itself can be multiplied by $`f_j`$ in the old quotient with exactly the same budget. Thus the test condition persists under every multiplication and cancellation.

Consequently the test-only consequences are exactly $J$ when the old system is unrefuted and has $`p_0=1`$. The graded dimensions obey

```math
 h_{\mathrm{combined}}(t)
     =\left(\sum_j t^{w_j}\right)h_T(t)
                         \pmod {t^{d+1}}.                    \qquad (4)
```

In particular all assignments of the readings have the same ranks. For unit constraints $`z=b`$, one may also see directly that the **whole leading spaces** in the original old coordinates are the same for every $b$. In (2) take the products using $`L_a+b_a`$. They have unchanged top forms. Among them just the products with nonempty support span the new lines modulo the old space. This argument works within each filtration layer. Inhomogeneous lines, including the requested readings themselves, are not being identified.

There is a sharp boundary even for just unit constraints. With $`B=d-1`$, no payload and all blocks contributing full rank individually, the product of all activations is nonzero at the true assignment. At a false reading multiply the measurement equation by that product through degree $d$. Every variable appearing in the product with that equation can be replaced by its clamped value at the same cost. Thus the product of activations is a line at the false reading. The rank examples below check an actual dimension change. Failure of (1) by itself need not change a rank.


[OldReadingRanks.lean](../lean/OldReadingRanks.lean) at `b27c866d0` checks the rule used here. Given the filtered coordinates and the multiplication bounds in `Frame`, `stable` verifies closure of the coefficient condition, `coefficientTest` gives both directions including cancellations, and `noExtraTest` gives the assertion on the test variables. Lean 4.19 accepted the proofs at trust level zero with the standard axioms. Construction of the filtered coordinates from (1) and the application to the printed gates are mathematical arguments in this note.


## Returning to the actual signed clauses

Use the [original sizes and measurement gates](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source). As before let $`n=\lfloor m/k^3\rfloor`$, $`m=2^k`$ and $`R=26k(s+2)`$. Here take

```math
 B=N=\left\lfloor\sqrt n/4\right\rfloor
```

and one filler in each block. They cost $`B(3N+5)`$ old names in all. Use any proper unique payload on the remaining positions. For the $R$ raw answers each nonzero combination has independent fair coefficients on the fillers. The chance of weight below $`B/4`$ for any such combination is at most $`2^R\exp(-B/8)`$ by the binary tail bound and a union bound. This works for any old order without interior probes. Take $d$ at most $`B/4`$ and within the graph bound from the [earlier note](what-the-old-clauses-still-allow-at-every-measured-address.md#the-old-instance). The estimate is simultaneous in the proposed address, the later choices, signing and permutations. It does not require generating a word of the payload.

Apply (2) to the *individual* raw answers. Eliminate their affine prefix definitions. All padding signs are present, and summing the four XOR violations over the binary field gives the gate equation. Conversely a parity-violating triple indicator is a multiple of that equation by the indicators of its first two prescribed bits after Boolean reduction. This fits through degree three. The same replacement applies to copies. Later raw measurement rows in this family have zero coefficients on old positions and their old measurement chains. The rest is a test on the raw answers with its own names. It is essential that no additional use of an old bit is silently allowed in this decomposition.

In particular set the outer guard to zero and prescribe just the $`26k`$ aggregates. All private positions and markers are forced to zero by the implications and gate definitions. The raw share sums leave $`R-26k`$ free bits and the aggregate prefix additions are affine. The odd-power bits and all their additional tests are fixed. The full later gates receive constants and hence give constants successively, using the complete gate clauses at degree at most three. In the [array comparison](../experiments/hidden_symmetric_words_on_a_public_noise_table.py) a cell with zero change is fixed to its base. For each pair of changing cells the shared change indicator is one, so the two implications enforce the base parity between the cells. These equalities follow by substituting constants in the ternaries. Thus precisely one free bit remains in the array whenever some cell changes, as guaranteed by the nonzero high totals on the promised layout. Conversely either array endpoint works. This gives

```math
                 h_T(t)=(1+t)^{R-26k+1}\pmod{t^{d+1}}
```

for *every* proposal. With one specific consistent endpoint fixed, omit the last free bit. For tests of every individual raw answer the free share count is zero. This checks equal ranks even on the full signed formulas. The array line identities can involve different pairs of sites at different addresses. The stronger claim about identical leading spaces is for the old system with affine readings, before such address-dependent gate evaluations. The same obstruction holds if we remove the outer contradiction entirely and use zero markers.

### Additional observed positions

There is a useful version for probes made after seeing the coefficients. Order the blocks consecutively. Consider any $h$ observations of old positions or intermediate private measurement prefixes and their aliases. Mark the blocks containing an observed old position or the step of a prefix that was observed. Prefix initial constants do not require marking. Among the $B$ blocks there is an unmarked interval of length at least

```math
                     L=\left\lfloor(B-h)/(h+1)\right\rfloor .
```

With probability at least $`1-B^2 2^R\exp(-L/8)`$, every such interval gives (1) through $`d\le L/4`$, under the same graph degree bound. This follows by applying the preceding binary tail estimate to every interval of length at least $L$.

Apply the theorem to the blocks in this interval alone. The readings are the $R$ binary increments across it. Retain every other block, the payload, and the extra trial as part of the test. A private prefix after the interval is affine in the entering value, its reading and the later old variables. No intermediate prefix inside is needed. Because the readings now act as independent test names, (3) and (4) replace the whole interval by free increments in the test-only consequences, with a fixed factor in the graded dimensions. This includes arbitrary joint constraints on the exposed positions, even when the supplied values are wrong.

For example let $`h\lt s+2`$ and ask the same early trial at each proposed aggregate. In the independent test there is an unobserved share in every bit. Translate its free increment to account for a change of proposal. This is an affine isomorphism on the early test, preserving all observed positions. The deterministic later part and the single array choice contribute the same dimensions as before. Hence survival and every graded dimension again agree. The chance of exception is smaller than every fixed inverse power of $m$ even at $h=s+1$. With more general taps the interval comparison still holds, but a test that fixes enough observations can already specify an aggregate.

In the [signed comparison](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress), any bounded score in $`[-1,1]`$ whose use of the proposal is confined to such profiles has

```math
                   |\Delta|\le 2B^2 2^R\exp(-L/8).
```

One may take adaptive trials and retain their entire answers of this kind. The event holds simultaneously. With explicit uses of the proposal elsewhere, (4) only prices the contribution from the old interval. In particular the proof gives no guarantee for a new measurement law deliberately violating (1). It does not preclude finding and verifying the two true words by unrestricted computation.


## Independent row checks

[The cubic calculation](../experiments/comparing_all_graded_rows_of_the_old_measurement_test.py) at `9b71bd2e8` uses the six-variable contradiction from the [private pilot](../experiments/testing_unequal_private_dimensions_on_two_signed_words.py). It is small enough to run full binary closure here. With one forbidden pattern on each distinct triple, the top cubic terms are independent, so there is no way to start multiplying a nonzero lower line. The value one in the first bit and zero elsewhere misses only the clause on positions two, three and five. A gate conjoining the complements of the activation and the second bit allows precisely that clause to be disabled. Deactivation restricts the gate to a literal. With the activation on we clamp this same assignment. The resulting local graded dimensions, before fillers, are $`(1,7,15,0)`$. The extra gate is redundant in degree one. This replaces the expanding graph for a finite test only.

At two readings, all four proposals were checked in each of nine panels. The script computes the full dynamic closure, each leading space, and the span at each layer of the closed old rows plus ordinary multiples of the reading equations through that layer. For example, with one filler per block and columns $`01,10,11,01,10`$, the minimum nonzero row weight on fillers is three. The graded dimensions were $`(1,38,668,7181)`$ across all four proposals and $`(1,45,949,12427)`$ with an extra exposed payload. Each leading space agreed by row reduction while the actual inhomogeneous spaces differed. With two blocks of two fillers instead, the true quadratic layer had dimension 104 against 103 on the other readings. At three blocks of two fillers all four complete profiles agreed. At four one-bit blocks of distance two, one choice of other coefficients left every leading space equal and another split the profiles.

The same five one-bit blocks were also joined to six nonlinear tests, retaining explicit names for the two readings. In every case (4) held. The script checked the intersection on **all** 42 monomials of degree at most three on the six test names, by computing both the independent lines and the dimension of their image in the whole quotient. In particular the unpinned six-bit contradiction gave $`(1,6,15,0)`$ alone and $`(1,44,911,11759)`$ after joining. The last pin refuted both. These are finite checks on the reduced coordinates. The [two signed print checks](what-the-old-clauses-still-allow-at-every-measured-address.md#two-signed-checks-and-their-scope) concerned survival, not a materialization of these graded spaces on millions of names.
