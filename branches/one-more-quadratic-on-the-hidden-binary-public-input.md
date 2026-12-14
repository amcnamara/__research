# One more quadratic on the hidden binary public input

**One arbitrary quadratic may be hidden at an unknown row of the recovered system.** We can still find a public word deterministically in polynomial time when removing that row leaves the [hidden binary clause presentation](finding-binary-clauses-in-a-mixed-public-quadratic-system.md). There is no supplied affine basis, solution, marked address or lift. The conclusion extends to any fixed number of such rows. For a fixed base we can even compute a smallest list of solutions covering every feasible later condition of bounded degree.

This is a sufficient test for producing a first verified pair in family 947. It leaves the general public problem open. On unpromised inputs every accepted assignment is checked, but failure can be inconclusive.

## Precise interface

Use the [signed acquisition](one-public-selector-before-completing-the-multiplication-table.md#signed-acquisition-and-the-address-tests) on the public triples. After eliminating its wires the equations are multilinear Boolean polynomials on $n$ primary bits, with zero as the required value. For the single omission test assume one can withhold one of these **individual equations** so the remaining system $F$ satisfies the base hypothesis below. Its position is unknown. The withheld equation $q$ can be arbitrary. In particular, adding any combination of the base rows to $q$ is harmless. The position requirement can fail under an invertible recombination of *all* rows.

Form the degree-three closure of $F$ by repeatedly adding all products of available rows of degree at most two by single variables, reducing squares. Keep its part $R$ in degree at most two. Our base hypothesis is that in some invertible affine coordinates, $R$ contains the unary and binary forbidden-corner indicators of a 2-CNF defining exactly the solutions of $F$. This includes the presentation by any basis of the span of such indicators. If the clause system is inconsistent, this closure contains one by implication composition. The independent [saturated graph characterization](when-the-saturated-polar-graph-suffices-for-hidden-binary-clauses.md) gives the same base condition when the polar space after affine elimination has an edge basis in some hidden chart. No assumption is placed on the graph of the combined span with $q$.

[Bortolotti and Mastrolilli, Theorem 4.10](https://arxiv.org/pdf/2609.28243v1#page=18) cover bounded-degree polynomial calculus ideal membership for a fixed Boolean language with majority, among other cases. Grant that result for the given relations over the rationals. Here our tests take place over the binary field, the relations themselves have been mixed and we must obtain a word. The earlier [class algorithm](finding-binary-clauses-in-a-mixed-public-quadratic-system.md#pin-a-whole-class-and-continue) chooses any extendible value in a class. That choice can eliminate the entire filtered set. The [single saturation algorithm](one-saturation-for-hidden-classes-of-binary-clauses.md) has the same issue when used alone.

## Decide nonvanishing without the chart

Let $h$ be any fixed-degree polynomial required to be one. For $q=0$ use $h=1+q$. Put $`D=\max(2,\deg h)`$ with the zero polynomial handled directly. Take a degree-compatible echelon basis of $R$. Form the span

```math
M_D=\mathop{\mathrm{span}}\nolimits\{m f:f\text{ a basis row of }R,\quad
m\text{ a squarefree monomial},\quad \deg m+\deg f\le D\}.
```

Then $h$ is attainable if and only if $h$ is outside $`M_D`$. The forward direction follows by evaluating at a witness. For the converse, the echelon convention means that the span includes all allowed products of any row of $R$ of the appropriate degree. This construction commutes with affine changes because both degree filtrations are preserved. Inconsistent bases give the entire space from the constant one.

For a consistent base, work only in the proof in hidden coordinates, translating one solution to zero. Use [the implication closure](finding-binary-clauses-in-a-mixed-public-quadratic-system.md#implications-recover-every-needed-low-row). Eliminate forced bits and identify equivalent bits. All their affine equations are in $R$. On surviving variables, transitive implications and incompatible pairs supply the reductions

```math
x_i x_j=x_i\quad(i\text{ implies }j),\qquad
x_i x_j=0\quad(i,j\text{ incompatible}).
```

Applying any such substitution in a monomial of degree at most $D$ uses an allowed product. Thus every polynomial modulo $`M_D`$ reduces to a sum of terms indexed by pairwise compatible antichains of size at most $D$. Each such set has an upward closure giving a true assignment. The term for $A$ evaluates to one on the assignment for $B$ exactly when the closure of $A$ is contained in that of $B$. The distinct closures recover their minimal antichains, so inclusion orders a triangular matrix with diagonal one. No further vanishing relation is possible. This proves the assertion at every fixed degree, including after the restrictions below.

## Pin just one bit when the class is free

After eliminating the affine equations of $R$, [recover a maximal class](finding-binary-clauses-in-a-mixed-public-quadratic-system.md#read-one-class-of-variables) of the graph of forbidden pairs by the polar preserver, full matrix trace pairing and commutant. Use the resulting subspace $U$ of forms in whatever basis was found. It spans exactly the hidden coordinates of the class up to constants. Let $k$ be its dimension.

In a clique, the low reductions list precisely $k+1$ possible local words. Try each whole word and keep the first restriction on which $h$ is attainable. In hidden coordinates this fixes original variables. Every base clause remains a clause, a unit or a constant, so the nonvanishing test remains exact. No assumption of equal completion counts is needed.

In an independent class all $2^k$ settings occur. The key is that **pinning an arbitrary single nonconstant affine bit of this class preserves the binary presentation**. The bit may involve every hidden member. To see this, write the class coordinates as $`x_i`$. Each exterior variable $b$ having an edge to the class is adjacent to every member by equality of their exterior neighborhoods. Each such edge has a unique forbidden corner. Write its implication as

```math
b=a_i\quad\Longrightarrow\quad x_i=c_i.
```

Extend the class word whose entries are $`1+c_i`$. The resulting $b$ differs from every $`a_i`$, so all the triggers $`a_i`$ agree. Put $`e(b)=1+b+a_i`$. The available equations relating this neighbor to the class can therefore be written together as $e(b)(x+c)=0$.

For either value of the bit write its affine section as $x=t+By$, where $B$ has full column rank. If $c$ lies outside the section, a linear functional killing $B$ and taking value one on $t+c$ gives the unit $e(b)=0$ by row combinations. That unit suffices for the entire bundle. If $c=t+Bu$, apply a left inverse of $B$ to obtain all binary equations $`e(b)(y_j+u_j)=0`$. These are equivalent to the original bundle. This includes the zero-dimensional section. The same section works independently for every neighbor. Edges disjoint from the class are unchanged. All required equations are in the span of the restricted low rows, and every other retained row holds on the resulting solutions. The actual elimination may use other coordinates on the section, which are related by an affine bijection.

[FreeClassRestriction](../lean/PinningOneCoordinateOfAFreeClass.lean) checks the common trigger and the two semantic restriction cases in Lean 4.19 at trust zero. The declarations `one_trigger`, `missed` and `retained` use no axioms. The linear combinations establishing availability of the new rows and the hidden class theorem are separate proof steps.

Try the two values of the first recovered basis bit and keep a value preserving nonvanishing. In either class type a surviving choice exists whenever the incoming target is attainable. Pull back $h$ by the section, saturate the new base alone and continue. If no quadratic remains after eliminating affine equations, pick the ones of a minimum-degree monomial of the nonzero target. It is the sole surviving term on that word. Undo all sections and check the original rows and every signed clause.

The [executable](../experiments/filtering_a_hidden_binary_system_by_one_more_quadratic.py) uses at most $n$ proper descents and at most $n+1$ trials in each. It can recover the restricted polynomial by interpolation on all supports of size at most its degree. The closure uses $O(n^3)$ columns and $`M_D`$ uses at most $`\sum_{j=0}^D\binom nj`$ columns, with polynomially many rows at fixed $D$. The algebra, clique search and off-promise checks have the earlier polynomial bounds. It never backtracks into an exponential tree on a wrong omission. Trying every single index is therefore polynomial on either truth value. One may also try the unfiltered base directly. Failure is conclusive under the corresponding presentation promise.

## One list before seeing the conditions

Fix $d$ and a promised base. Let $r$ be the dimension of the Boolean functions of degree at most $d$ restricted to the true words. A list of true words hits every attainable such target if and only if the evaluation map of that function space on the list is injective. Indeed any missing nonzero function is a target that accepts somewhere else. Consequently at least $r$ words are necessary.

The [list compiler](../experiments/a_minimum_list_for_later_public_quadratic_conditions.py) achieves $r$ in polynomial time. Form $`M_{\max(2,d)}`$ and take the nonpivot monomials of degree at most $d$. By degree-compatible elimination and the vanishing proof they give a basis. In order, start with each new monomial and successively add the stored polynomials at earlier points where the current polynomial evaluates to one. Each stored polynomial is one at its own point and zero at earlier points, so this clears the entire prefix. Independence ensures the resulting polynomial is still nonzero on the solution set. Extract one new word by the algorithm above and store that polynomial. The evaluation matrix is triangular with diagonal one. On an inconsistent base the optimum list is empty.

Thus one uniform draw from a nonempty compiled list succeeds with probability at least $1/r$ for any feasible filter chosen before the draw. Trying the whole list is deterministic. On $d$ disjoint cliques of size $s$ with pairwise negative clauses, every one of the $(s+1)^d$ assignments is essential. In each clique the single chosen bit or one plus the sum of the bits identifies the desired local option. Multiply those $d$ affine indicators. Even arbitrary distributions cannot improve the worst-case one-draw probability on these examples.

For $c$ withheld quadratics use the target

```math
h=\prod_{i=1}^c(1+q_i).
```

Its degree is at most $2c$. Enumerate all subsets of at most $c$ recovered equations, trying the joint condition for each. This gives a polynomial clock for fixed $c$. The same filter accepts any independently recovered base and residual equations with the same joint zero set.

Allowing many conditions removes this guarantee. Given a graph partitioned into $c$ parts, use variables for vertices, negative binary clauses inside each part and for every cross-part nonedge. One parity equation per part demands an odd selection. Each part then contributes exactly one vertex, and the selected vertices form a clique across the parts. Conversely every such clique qualifies. In particular making three literal choices per clause of a 3-CNF into a part and forbidding opposite literals across parts gives a direct SAT encoding. This comparison already uses known variables and linear extras. It gives no unconditional lower bound on polynomial time.

## Received controls and acquisition boundary

The [single omission tests](../experiments/testing_one_omitted_quadratic_on_a_signed_public_pair.py) use the negative clauses of $`K_{s,s}`$ after affine mixing. For $s=5$ take $`q=x_0x_1+x_2x_3+x_4x_5`$ in the displayed coordinates. The first base word 684 fails the extra equation. The earlier class reader on the combined system declines. All 26 initial nonvanishing tests are positive, but the first verified result comes on omission 25 counting from zero, giving 4 among 44 possible words. The other omissions do not inherit the base promise. Complementing one original consequence instead rejects every omission at the initial test.

For the signed tests the generator changes a base row by another and adds that latter row to the exception, keeping the indexed presentation through the gate encoding. All recovered individual polar ranks are at least four. The receiver sees only signed triples. The raw capacity reader declines, greedy closure loses both remaining attempts, and the two elementary prime tests leave 2,663 or 2,715 rows. Those are comparisons with particular algorithms.

| Sign | Clauses | Withheld index | Rejected first base word | True primary words | Matched negative clauses |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 2,670 | 12 | 978 | 44 | 2,658 |
| 1 | 2,722 | 7 | 0 | 44 | 2,698 |

Both returned words satisfy every original clause. The matched negatives have no word by independent enumeration and the reader finds none. On the unfiltered bipartite instance there are $`2^{s+1}-1`$ solutions. The two cubes meet at zero and all mixed products vanish. The exact list length through degree $d$ is therefore

```math
2\sum_{j=0}^d\binom{s}{j}-1.
```

The [independent evaluation ranks](../experiments/testing_short_word_lists_for_hidden_binary_quadratics.py) give 31 of 63 for $s=5,d=2$, and all 16 on two separate three-variable cliques. Among 216 random small systems with one or two conditions the truth checks agreed throughout, including 175 positive cases. With two particular quadratics on eight variables one omission declines and two yield 51 among eight words. The same test after encoding in 1,163 and 1,079 signed clauses succeeds at indices $(5,12)$ and $(8,11)$ respectively.

The limitation to visible indices matters. In the eight-variable single-filter comparison the unaltered list gives 81 among 18 witnesses. With $T$ the 16 base rows, replace the displayed rows by $`q+\sum T`$ and each $q+t$ for $t$ in $T$. This is invertible since the number of base rows is even. The indexed reader now declines throughout. The separate [polar minor recovery](../experiments/separating_one_mixed_quadratic_by_polar_minors.py) identifies the missing hyperplane. In the [signed composition](../experiments/checking_the_mixed_pfaffian_filter_on_signed_rows.py), the first two encodings of length 1,091 each give mask 131071 and verified primary words 67 and 8. Every indexed attempt fails on these two encodings. Other shuffles can allow the simpler method again. A 174-clause contradiction gives mask 31 and a vanishing target. The [several-condition extension](../experiments/splitting_several_mixed_quadratics_before_public_filtering.py) likewise supplies a joint input for the same filter. Count the filter once. The linear minor tests have their own hypotheses.

## Original address and checks

From the verified public word use the [known selector construction and two physical checks](verifying-a-public-pair-without-a-supplied-lift.md). Fill one half of each active chain and compute the syndrome. Check both it and its prescribed translation with the original reader, requiring `verified` twice. The split theorem gives success at order 20 on covered positives and rejection of any purported pair on negatives. Both the deterministic search and the two checks have polynomial clocks on both sides.

At field size $`2^{38}`$ the two signed positive controls gave 1,953,715,479 and 1,953,716,337 labels. Direct probes of original lead and stitch rows yielded $(1,1)$ and $(0,1)$ respectively. The full original calls are justified analytically. Separately, the recovered bit selected the signed shortened check on 3,144,952 rows. Its two calls verified at costs 270336 and 306240 or 306242, against 393119. These shortened calls exercise the endpoint convention only.

Signed archives `3812fa98` and `4bf9e0ac` reproduced the checks, including the previously published class and gate regressions. No arbitrary decomposition of a mixed row space or general first-address producer follows.
