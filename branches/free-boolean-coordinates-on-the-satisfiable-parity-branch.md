# What free Boolean coordinates preserve on the satisfiable parity branch

The forced bit in [the good pigeonhole trial](the-degree-of-both-choices-on-the-hidden-pigeonhole-guards.md) survives the degree challenge. I get an exact decomposition of every filtered proof space and an explicit reduced Gröbner basis after an arbitrary invertible affine change using free bits. The basis identity holds for every monomial order. The solving degree calculation needs its graded-order hypothesis. In the two signed four-hole cores the last fall degree and the largest lexicographic reduced basis degree are both three, while the lexicographic solving degree is four.

## The forced equation

Use the active equations at `519943176` with $k$ holes, labels from zero through $k$, and the true parity pin $z=0$. In one hole each entry times the sum of higher entries vanishes. Two occupied positions would violate the guard of the second highest. Every label below $k$ has odd weight, so every hole is used by a different one of these labels. In particular $`x_{k,0}`$ vanishes on all $`k!`$ solutions. The Boolean equations make this a statement of ideal membership.

To challenge a proof of this linear equation, restrict the last label to be one in holes zero and $`j\ne0`$, zero elsewhere. All ordinary labels are zero in these two holes. Just fixing a single one and clearing the rest violates the last parity. Two ones satisfy it and send the target to one. For each ordinary label choose three neighbors among the remaining $`k-2`$ holes, setting nonedges to zero. Every restricted guard is a sum of forbidden occupancies. The product of the three complemented neighbors expands to the required odd parity, three forbidden functionality pairs and one multiple of a pair. Hence the restricted equations are derivable from graph functional pigeonhole at cap three. Restriction of the target proof yields a refutation at the larger of three and the original cap. The graph may be inconsistent even though the starting system has witnesses.

Granting the [graph degree theorem and the expanding family](the-degree-of-both-choices-on-the-hidden-pigeonhole-guards.md#hard-restrictions-on-both-trials), this gives the claimed linear lower bound. The numerical test uses simple three-neighbor patterns, with $j$ one or the last hole, at five through seven holes. It checks the substitutions alone. I also grant the signed gate comparison at `84043b645` and the host control at `92398de6d`. The free coordinates below can be adjoined to any such active system.

## Exact proof spaces after adjoining variables

Work over the binary field with formal polynomials, all variable equations $`v^2+v=0`$, and dynamic polynomial calculus. Write $`V_d(F)`$ for the linear space derivable using rows of degree at most $d$, with multiplication by any variable allowed whenever the current row has degree below $d$. Use $`W_{d,r}(F)`$ for the multilinear elements of that space of degree at most $r$, taking negative levels to be zero. This is also the squarefree image intersected with that degree bound because reduction of any repeated power is available at the original cap.

Let $F$ be active and adjoin the Boolean equations of $s$ independent variables $u$ to get $G$. With $`u_S=\prod_{i\in S}u_i`$ one has, for $`0\le r\le d`$,

```math
 W_{d,r}(G)=
 \bigoplus_{S\subseteq\{1,\ldots,s\}} u_S W_{d,r-|S|}(F).
 \qquad (1)
```

For the forward inclusion, substitute each Boolean pattern of the free variables throughout a proof. Every active row so obtained is derivable at cap $d$. To obtain the coefficient of $`u_S`$, sum the evaluations at all patterns supported in $S$. Each proper subset contributes an even number of times. Its degree bound follows by reading the corresponding terms of the given multilinear polynomial. For the reverse inclusion derive a coefficient at cap $d$, then multiply that low-degree result by the indicated free variables one at a time. Disjoint supports make the sum direct. In particular, a free degree-two multiplier on a linear consequence that first appears at cap three still costs only cap three. Replacing the first index on the right by $`d-|S|`$ would lose this row.

The same decomposition holds for multilinear vanishing polynomials, with just the degree filtration. Thus at every cap the whole truncated ideal is derivable for $G$ exactly when it is for $F$. This proves equality of last fall degrees. For an invertible affine variable change and a change of row basis the statements transport above the input degree. The Boolean equations of a transformed basis are invertible combinations of the old field equations. Multiplication by an affine form expands without extra degree. If input rows are mixed, a low-degree combination may require first bringing in high-degree rows, so use caps at least the input degree on both sides.

## Actual reduced rows in any monomial order

Take a nonempty active solution set. In the mixed coordinates, echelonize the active affine forms using the greatest available variable as pivot and clear each pivot from the other forms. Absorb constants into the induced active chart. Its coordinates $`y_i`$ now satisfy

```math
 y_i=p_i+\ell_i(u)
```

where the $`p_i`$ are distinct pivot variables and the linear form $`\ell_i`$ uses only nonpivots below $`p_i`$ in the chosen order. The nonpivots $u$ are still free with every active point. Give the active polynomial ring the term order obtained on identifying $`y_i`$ with $`p_i`$.

Take its reduced basis, make this substitution, and reduce powers of nonpivots using their Boolean equations. Append those nonpivot equations. This is already the full reduced basis.

* In each substituted row the old leading monomial survives in pivot names. Choosing a term of $`\ell_i`$ strictly decreases a monomial. Reducing a nonpivot square also strictly decreases it.
* The proposed leading ideal leaves the active standard monomials times squarefree nonpivot monomials. This is exactly the number of full points since evaluation on any Boolean variety identifies its coordinate ring with all functions on that variety. A larger leading ideal would remove a standard monomial. Hence these rows are a Gröbner basis.
* Every new term from a leading monomial has pivot part a proper divisor of a minimal leader, hence standard. Terms from an old tail have pivot part dividing an old standard monomial. The free powers are reduced. The new field equations also have standard tails. This proves reducedness.

Setting the nonpivots to zero recovers each old row exactly. Consequently its total degree is unchanged, even when it exceeds the degree of its leading monomial. The exceptional empty variety has reduced basis $`\{1\}`$. The active chart matters here. There is no claim that an arbitrary change among the active variables preserves all basis degrees.

## Why the order restriction matters

The [second version of Caminata and Gorla](https://arxiv.org/pdf/2112.05579v2#page=5) starts with rows for every input multiple within the cap. Reduce to reduced row echelon form in descending monomial order. Add the allowed monomial multiples of **those reduced rows** and repeat to stability. Definition 1.1 asks for the least cap at which this space contains a Gröbner basis, possibly unreduced. Their [Theorem 3.1](https://arxiv.org/pdf/2112.05579v2#page=11) gives the maximum of last fall and reduced basis degree under a degree-compatible order. For such orders the row space also equals the entire dynamic space. Their Example 1.7 already separates row spaces in a general non-graded system. The [journal paper](https://doi.org/10.1016/j.jsc.2022.05.001) is published. This comparison uses the preprint numbering.

I checked the polynomial calculus interpretation against [Huang, Kosters, Yang and Yeo, v2, Proposition 2.3](https://arxiv.org/pdf/1505.02532v2#page=4) on affine and row transforms. The search included last fall degree, mutant Macaulay matrices, semilocal systems, Boolean extensions and term order. I grant the affine invariance comparison and the parent proof-complexity lower bound. These sources led to testing a row after cancellations at its new degree and checking **all** minimal leaders for the pure lexicographic calculation. I found no correction affecting the cited statements. I make no priority claim for the algebraic identities.

### The received core

[Run the independent checker](../experiments/checking_free_slack_and_lex_on_the_satisfiable_parity_child.py) with `--degree-four`. At four holes take the 22 mixed equations on the 21 primary variables used by the two `fixture(4,0,sign)` prints, each with 10,193 clauses. Use the writer's key order, applying the recorded complements so the indeterminates are the corresponding unsigned variables. For the extended comparison insert free variables at positions 1, 9 and 17 counting from zero. Add all preceding free bits to each primary. The greatest position is greatest in the variable order. The checker verifies equality of formal generating spans with the transformed core, including field equations. These are solving degrees **before** the gate expansion. The printed files identify the data. No degree computation on ten thousand clauses is being claimed.

For each term order, enumerate evaluations on all 24 permutations times all free patterns. Scan monomials in increasing order. An independent evaluation becomes standard. A dependence with no previously excluded divisor gives a reduced basis row. Extending just the standard monomials suffices since any divisor of one is standard. Handle the square of each standard variable by its Boolean equation. This computes the entire reduced basis independently of the proof space. Compare every term to the pivot substitution formula, including graded reverse lexicographic order.

For the Macaulay calculation use **formal** monomials through degree three, including all powers. The table reports dimensions after subtracting the number of repeated-power monomials. The displayed progressions include the initial multiples. Both physical signs gave identical counts.

| Free bits | Order | Degree-three dimensions | Minimal leaders missing at the end | Target present |
|---:|---|---|---:|---|
| 0 | graded lex | 897 → 1346 → 1498 → 1538 | 0 of 52 | yes |
| 0 | lex | 897 → 1346 | 33 of 52 | no |
| 3 | graded lex | 1143 → 1781 → 1987 → 2201 | 0 of 55 | yes |
| 3 | lex | 1143 → 1759 | 33 of 55 | no |

The target is the transformed $`x_{4,0}`$. Cap two misses it and lacks minimal leaders in all four cases. For every entry in the table the largest reduced basis degree is three. With graded lex the target first appears at cap three, so last fall degree is at least three. Containment of the reduced basis gives the matching upper bound by Theorem 3.1. The bound on last fall is independent of the order.

For pure lex, absence of a minimal leader suffices to reject the cap. In any Gröbner basis a leading monomial must divide that leader, hence equal it. Every possible leading monomial of a row in the space is a pivot. Conversely if every minimal leader occurs, the corresponding pivot rows give a Gröbner basis. This tests the definition even when a missing linear target might be derivable by later polynomial operations on some basis.

Without free bits the lex cap-four run gives dimensions 5911, 7417, 7523 with 33, 8, 0 minimal leaders missing. This proves solving degree four. With the three free bits I claim only the lower bound four for lex.

### Why the optional fourth-degree pass can omit powers

In the full formal matrix every nonsquarefree monomial $m$ has a row $`m+\bar m`$ from the Boolean equations, where the bar denotes its squarefree reduction. Every such $m$ is a pivot under every monomial order, since the reduction divides it properly. All reduced rows with squarefree pivot contain only squarefree terms. The reduced row at $m$ is $m$ plus the remainder of $`\bar m`$ against those squarefree rows. Projecting it to the Boolean quotient gives zero if $`\bar m`$ is standard for this row space and otherwise the reduced row at $`\bar m`$. The projected row has no greater total degree. Consequently its permitted multiples supply all projected contributions of the row at $m$. The squarefree rows themselves are genuine formal rows. With actual input degrees charged before multiplication, iteration on those rows therefore agrees after projection at every round. For the optional run each primary is only complemented, so no input square is created from a multilinear input.

### A second calculation of the dynamic space

Independently evaluate on the Hamming ball of radius $d$ in all ambient variables. Subset incidence is unitriangular there, so this is faithful on multilinear degree through $d$. Intersect the full current space with the span of all monomials of degree below $d$ by a separate linear solve. Multiply that intersection pointwise by each variable and repeat. This uses single steps and no choice of a leading term to decide which rows to reuse.

* At three holes and two free variables, the active dimensions through levels zero to three at cap three are $`(0,9,86,372)`$. The mixed dimensions are $`(0,9,104,553)`$, with $`553=372+2\cdot86+9`$. In the chart at seed 3847 the initial 479 dimensions miss the forced bit. At 525 the bit appears. At 549 its product by both hidden free variables is still missing. At 553 that product is present. Seed 5290 interleaves the two nonpivots at positions 1 and 5.
* At four holes with three free variables the span of the unmixed generators in the signed coordinate chart gives dimensions 1609, 1781, 1987, 2163, 2201. The first dimension differs from the mixed input because mixing the rows hides some linear generators. The last agrees. The largest-degree projection of the full result is never used as a low-degree parent.
* A separate dense affine change at four holes and three free variables, seed 5290, gives 47 lex basis rows, of which 22 have greater total degree than their leading term. Every row still agrees with the pivot formula.

The algebraic proof and finite calculations support the degree comparison at `519943176`. The exact order distinction concerns one proof procedure. The public matching test can already recover a witness on the good trial. These costs give no unrestricted lower bound on finding one and no class implication.
