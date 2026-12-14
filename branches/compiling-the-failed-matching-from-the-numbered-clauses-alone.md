# Compiling the failed matching from the numbered clauses alone

A failed Hall test in the [public choice reader](choosing-a-witness-by-matching-hidden-odd-demands.md) can now emit a binary polynomial calculus refutation. The [compiler](../experiments/compiling_a_hall_refutation_from_public_signed_choices.py) takes just the ordered signed clauses. Its [separate verifier](../experiments/replay_a_printed_cubic_extension_trace.py) needs those clauses and the proof file. It knows no source chart, menus or matching.

Rank the original names in increasing order and run the rooted reader on these names. Suppose its rejection is a failed augmentation with $m$ reached places. There is a polynomial size proof of formal degree three, using binary extension gates of multiplicative depth at most $`\lceil\log_2 m\rceil`$. The compiler is deterministic and takes polynomial time including acquisition. It returns no proof on success, on a declined input, or at an earlier type of rejection. The degree counts repeated powers before any Boolean reduction.

The [previous counter](how-deep-binary-counters-must-be-on-the-signed-choice-pins.md) could use the writer's grouping. Here even a proper subset of the places can be the bottleneck. The test below has four odd demands among five places with all four demands restricted to three of them. Both physical signings yield proofs.

## The local cost of a missing incidence

Grant the parser and menu hypotheses of `0e28417f3`, including its polynomial acquisition costs and the quantitative distinction from generic affine equivalence. Use the [degree-three closure](../experiments/pinning_maximal_classes_of_affinely_hidden_binary_clauses.py) at a recovered place. The reader lists all its points by multiplication, with candidate checks. To emit a proof we need a further conclusion. Every polynomial of degree at most two vanishing on those local points is derivable locally at degree three.

Here is the argument. This is the full border case of multiplication by coordinates. Compare the [earlier partial multiplication space](one-public-selector-before-completing-the-multiplication-table.md) and [Mourrain and Trébuchet, Theorem 3.9](https://arxiv.org/pdf/0812.0067#page=9), [journal version](https://doi.org/10.1016/j.tcs.2008.09.004). Their commutation criterion concerns a border basis on monomials connected to one. We give the cap argument explicitly to account for the physical equations and the two different roles of the multiplication operators.

Use the affine space of polynomials through degree one as a vector space. Quotient by its intersection with the local degree-three derivation space to get $W$. By the full pair rank checked in the reader, every quadratic reduces to an affine form at that cap. Diagonal squares use Boolean field equations. The class of the reduction is unique in $W$ by subtraction. Multiplication by variable $`x_i`$ and reduction induces a linear map $`T_i`$ on $W$, since a derived affine difference can be multiplied at the same cap.

For any affine $b$, either reduction path for $`x_i x_j b`$ first uses a degree-two equation equating the first product to its reduction. That equation can be multiplied once more. The two final representatives differ by a derived affine equation. Using the Boolean equation times $b$ in the repeated-index case also proves idempotence. Thus the $`T_i`$ are commuting projections. Every local input row $f$ has $`f(T)[1]=0`$ by reduction. The constant class generates the affine quotient under the operators, so $`f(T)=0`$ by commutation.

Split a vector $v$ into $`T_i v`$ and $`v+T_i v`$. Both retain every earlier eigencondition. Hence common Boolean eigenvectors span. Every nonzero such vector has a local solution as its eigenvalues by the preceding input identities. If $g$ of degree at most two vanishes on all local solutions, then $`g(T)=0`$ and in particular its affine reduction represents zero. Both its reduction and the resulting affine relation have proofs at the stated cap.

The [Lean check](../lean/CubicHallCompleteness.lean) proves the splitting step for a property closed under addition, assuming additive commuting idempotents on a Boolean vector space. It uses no chosen eigenbasis. The quotient construction and its specialization to the parser are written arguments. The implementation independently saturates **formal** monomials through degree three in each place, multiplying precisely the new pivots of degrees at most two. Greatest-degree pivots first make these span all current low rows. This computes the needed derivations even if the reader performed its point calculation after squarefree reductions.

## Recovering the actual equations

The compiler first recovers the signed parsing data from the file. Three facts fix the price.

1. A pad fixed by seven forbidden corners has its literal equation by summing the four corners with the wrong bit. Remove a false pad from a ternary by adding the pad equation times the other two corner factors. Recover each AND from the three shortened constraints and each parity from its four forbidden corners by the [degree-three gate identities](the-degree-of-both-choices-on-the-hidden-pigeonhole-guards.md#transporting-through-the-actual-gates). Eliminate all other private linear wires by linear combinations. The primary positions are exactly the unsigned input legs of the identified products in increasing order. The proof tracks these eliminations on the actual variables.

2. Let $`U_j`$ be the independent list of recovered linear coordinates for place $j$. Introduce their values by binary XORs. For each local quadratic row pull it back through a right inverse to write it in these coordinates. Substituting the primary forms gives a member of the original recovered row span up to Boolean squares, since the local row was selected to depend only on these coordinates. Check that membership by elimination from the gate equations and squares. Then replace each factor in turn using its affine equality. For example the difference $`xy+ab`$ is $`(x+a)y+a(y+b)`$. Thus all the local rows used above are available at degree three. No product gate is needed for the change of coordinates.

3. Retain a spanning list of the global affine equations supported on the sum of the local coordinate spaces. Write them as a single vector equation

```math
\sum_j B_j U_j = y .
```

The label menu $`M_j`$ contains the distinct values of $`B_j U_j`$ on the local points. The reader obtains centers $`r_j\in M_j`$ such that all distinct nonzero translated labels are linearly independent. Let $L$ be that set and let $`y'=y+\sum_j r_j`$. The Hall stage is reached only when $`y'`$ belongs to the span of $L$. Let $Q$ be the odd demands reached by one failed augmentation and $N$ their whole neighborhood. Each reached place is matched to a distinct reached demand and exactly the starting demand is unmatched. Thus $`\lvert Q\rvert=m+1`$ and $`\lvert N\rvert=m`$. Every label occurs somewhere so $`m\ge1`$.

For each $`d\in Q`$ solve the dual linear system $`\ell_d(e)=[e=d]`$ on $`e\in L`$, extending arbitrarily to the ambient syndrome space. The following is a public affine expression at every place.

```math
X_{jd}=\ell_d(B_j U_j+r_j).
```

On every local point it is one exactly at the chosen translated label $d$. Several points may have that label. There is no need to name a particular representative. When $d$ does not occur, derive $`X_{jd}=0`$ by the local argument. For distinct $`d,e\in Q`$ derive $`X_{jd}X_{je}=0`$ there too. Finally

```math
\sum_{j\in N} X_{jd}=1
```

follows by linear combination of the global equations, using $`\ell_d(y')=1`$ and the absent occurrences outside $N$. The compiler actually checks this combination after expanding the expressions into the primary coordinates.

## Encoding and checking the count

Name an independent output wire for each incidence in the rectangle $`N\times Q`$ by XORs. A single term can use a fixed zero as a second argument and a constant can use two different fixed zeros and a sign. Products at the same place transfer by replacing factors one at a time. The checker has now seen all the hypotheses needed for a count on $m$ places.

Use the [binary coefficient construction](how-deep-binary-counters-must-be-on-the-signed-choice-pins.md#count-by-holes-on-every-label-prefix) at `f8a5b8d90`. In a balanced tree over $N$, form the coefficients of

```math
\prod_{j\in N}\left(1+(1+t)\sum_{d\in A} X_{jd}\right)
```

for singletons and successive prefixes $A$ of the ordered demands. Each prefix extension uses a cubic cancellation before one more multiplication. The singleton constant terms vanish by the derived odd sums. Hence the first $`m+1`$ coefficients of the final list vanish. This includes the entire list, yet evaluating it at one gives one. All gate inputs are earlier names or their signed literals. Only the balanced product tree increases multiplicative depth.

For $n$ primary coordinates there are at most $n$ independent local coordinates across all places and at most $n$ independent labels. Even dense coordinate XORs take $`O(n^2)`$ gates. For each selected label at a place the incidence XOR has cost at most the local dimension plus a constant. There are $`O(n^2)`$ such gates overall. The balanced tree has $`O(m^3)`$ binary definitions. Every AND adds three proper ternaries and each XOR adds four. If the enlarged name count is $D$, the formal span has at most $`\binom{D+3}{3}`$ monomials and each independent local pivot is multiplied at most once per local variable. All linear combinations and explicit convolutions have polynomial length. Ranking the names costs polynomial time in the literal bit length even for large external indices.

A proof file contains the gate list, a pad literal and a sequence of additions of earlier equations times polynomial multipliers. A term with several monomials expands into separate variable products and additions. The checker reconstructs the defining clauses. Every old assignment can be extended by evaluating the gates, even if the pad bit had the opposite value. It then indexes zero, the ordered clause polynomials, the field equations and subsequent derived lines. It checks each factor against the name set, caps each monomial product at three **before cancellation**, and requires the last sum to equal one. It also recomputes the maximum product depth. Only the ancestors of the final row need be sent. The tests count the verifier's additions and single-variable multiplications after this pruning. The application knows the cut size for the separate depth comparison. The proof checker itself needs no promise about the graph.

## Signed controls

The [replay suite](../experiments/check_public_hall_proofs_on_a_connected_proper_cut.py) prints the following five nonempty-option sets, with an empty choice at each place. The first four labels are required odd. Label four joins all five places.

```math
\{0,1,2,4\},\quad\{0,1,3,4\},\quad\{0,2,3,4\},\quad\{4,5\},\quad\{4,5\}.
```

Both signs give four demands among five places. All four can use only three places. The proof checks eleven absent incidences, three inside the cut, and eighteen pair exclusions. Removing one odd demand yields verified sibling words. The same added gates extend those words and the old refutations fail on them.

| File | New clauses | Product depth | Retained lines | Operations | JSON bytes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Connected, 4,529 rows, first sign | 818 | 2 | 2,555 | 16,324 | 215,918 |
| Connected, 4,529 rows, second sign | 818 | 2 | 2,549 | 16,295 | 215,541 |
| Five holes, 27,607 rows, first sign | 2,858 | 3 | 14,104 | 215,329 | 2,930,770 |
| Five holes, 27,607 rows, second sign | 2,850 | 3 | 14,131 | 215,647 | 2,934,868 |

The sizes use compact sorted-key JSON with the interpreter of this run. The 818 clauses encode 70 AND and 152 XOR gates. The larger controls have the same 286 AND gates as the chart-assisted proof. Their XOR costs are 500 and 498 in place of 473. The growing depth lower bound in the parent therefore still has a matching public construction for this family.

In total 18 refutations and 18 positive siblings passed, covering both orders of duplicated labels, a second overlapping pad, two free XOR inputs and a signed relabeling by integers exceeding 128 bits. Each connected proof was also challenged with a cyclic gate, a fourth power, an invalid final line and a forward reference. The verifier rejected all of them. A separate 35-clause rank-eight control exposed an attempt to unpack the reader's decline as a menu table. The corrected compiler returns no proof on either signing. To generate and replay a proof call `compile_hall(rows)`, take its first return component if present, and pass it through JSON to `verify(rows, certificate)`.

This proves a transfer at the rooted reader's Hall exit. Earlier failures and the [nonrooted graphic decision](which-graphic-menu-differences-allow-an-actual-choice.md) have separate obligations. Neither the degree bound nor the certificate resolves a complexity class.
