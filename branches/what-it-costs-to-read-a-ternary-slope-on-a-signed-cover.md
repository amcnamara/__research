# What it costs to read a ternary slope on a signed cover

December 15, 2026. Family 947.

**Result.** On the public transported cubic graphs, the exact-cover rows used by the ternary reader have degree-four derivations from the signed SAT clauses over every field. Over $`\mathbb F_3`$ replacing the exact incidences by a slope and offset at each vertex can reduce the number of variables, but cannot reduce formal polynomial-calculus refutation degree once the cost of converting the pin is included. The two degrees agree on all three false requests below. The 720-clause choice separates the fields. It takes [degree three over the binary field](a-false-colour-with-signed-and-nonnegative-pair-weights.md#the-degree-statement-and-its-limits) and degree two over the ternary field on the incidence system.

Here are the exact ternary degrees with a **unit** request. The two signed shuffles use seeds 37 and 38. The first four cost columns each start from the actual printed clauses. Each extra class can include both its sums and its pair exclusions.

| Clauses | Signed requests | Original | Add only edge totals | Add only pure totals | All sums | Slopes |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 585 | $`-251, -304`$ | 4 | 4 | 4 | 3 | 3 |
| 720 | $`80,-120`$ | 4 | 4 | 4 | 2 | 2 |
| 810 | $`-139,164`$ | 4 | 4 | 4 | 2 | 2 |

Adding the physical four pin clauses instead of the unit changes the two entries of degree two under *all sums* to three. Adding the four violations gives the unit. Below degree three none can be used and the unpinned file has a word. The other raw costs in the table are unchanged. Slopes use an affine equality for the request.

## Which rows occur

Use the [compact signed clauses](before-counting-a-signed-colour-once.md#two-inputs-to-the-proof-calculation) and the [transport reconstruction](finding-one-cover-when-colour-choices-grow-exponentially.md). A base edge carries three options, the rare bits of one colour group. At the ends of the edge their local labels are related by a permutation of three symbols. A pure row at a vertex asks for at least one incidence of a given label among the three incident edges. A native presentation supplies exact-one equations on every pure row and every edge, meaning sums equal to one, pair exclusions and Boolean squares.

This specific reconstruction matters. At **each vertex** the nine options form a three by three table. Rows are local labels and columns are incident edges. Every row has the same three columns. In the [earlier expander obstruction](before-counting-a-signed-colour-once.md#a-growing-discrepancy-on-a-single-old-literal), a main pure row has two or more main colours, each private pure row meets at most one main colour, and the main incidence sets need not come in identical triples. In particular the three private names in a private colour cannot supply a table for a main row. The local proof below rules out any growing degree loss just from obtaining totals in the transported class, including in another chart of the same printed formula.

## The fourth degree suffices on every table

Use formal polynomials with a clause represented by the product of its false literals. Changes of sign are affine. The [cyclic majority calculation](before-counting-a-signed-colour-once.md#what-cap-three-misses-on-the-existing-signs) gives each column pair exclusion at degree four.

Consider a putative same-row pair $x,y$ in the first two columns. Write the other rows as $`a,b,c`$ and $`d,e,f`$. The product $`(1-a)(1-b)(1-c)`$ is zero. Multiply by $x$ and cancel the terms containing $`xa`$ using that column exclusion, giving $`x(1-b)(1-c)=0`$. The degree has fallen to three. Multiply by $y$ and cancel terms containing $`yb`$ to get $`xy(1-c)=0`$. The other row gives $`xy(1-f)=0`$. The identity

```math
xy=xy(1-c)f+cfxy+xy(1-f)
```

finishes using $`cf=0`$. Every intermediate multiplication costs at most four. This proves every same-row exclusion. Expanding each pure violation and removing terms with a forbidden pair gives the pure total at degree three once those exclusions are available.

To obtain a column total split on the choices of the first two rows. Multiply their sums to obtain one as the sum of their nine pair products and erase the three collisions. For each remaining pair $P$ the third row must use the remaining column. Multiply its sum by $P$ and erase two conflicts. Hence $P$ times any column total minus $P$ vanishes, including for a column chosen by the pair, where the selected factor uses Booleanity. Sum these equations and use the pair sum equal to one. This last part needs only cubic products. The whole procedure has constant additional cost per vertex.

Let $`D_{\rm sat}`$ and $`D_{\rm inc}`$ denote the original and native degrees of a false positive rare request. The upper bound just proved and the [exterior cubes](before-counting-a-signed-colour-once.md#what-cap-three-misses-on-the-existing-signs) give

```math
D_{\rm sat}=\max(4,D_{\rm inc}).
```

For the remaining inequality substitute the complementary rare literal at each majority bit and fix any pin pads. Core clauses reduce by Booleanity, edge violations by pair multiples, and pure violations by the row sum and pair multiples. These derivations cost at most three. A formal multiplication by a literal becomes a variable multiplication and a linear combination. Thus a raw proof of degree at least four gives a native one at the same cap. The exterior cubes apply since each pure row meets each edge at most once.

Over the ternary field a sum-one row on three Boolean bits already gives all pair exclusions at degree two. Multiplying by each bit and removing its square gives the three sums of two pair products each. Invert two to get the individual products. This step fails in characteristic two, where three ones have sum one. Thus over $`\mathbb F_3`$ the raw proof with all sums achieves the native cap for the table. A raw refutation below degree three would use no original ternary and would therefore give one on the native equations by assigning constants to unused majority names.

## Both directions of the ternary change of variables

[Atserias and Ochremiak, Lemma 7](https://arxiv.org/pdf/1711.07320v2#page=21) gives a substitution method in a Boolean formulation, also used in the [local repair comparison](keeping-the-degree-when-a-public-bit-has-several-repairs.md). Its stated unit-coefficient and Boolean evaluation hypotheses do not directly justify the three-element chart. The following direct derivations keep the degree constants.

Number the three ports at each vertex by $`i=0,1,2`$. The reading is $`t_i=b+ia`$. Require $`a^2=1`$ and $`b^3=b`$ at each vertex. Including $`a^3=a`$ is redundant at degree three. For each edge with endpoint readings $t,u$ require $`u=st+r`$ for its permutation, where $`s\in\{1,-1\}`$. Require the requested reading by a linear equation. All permutations have this affine form. Call the formal slope degree $`D_{\rm sl}`$. Then

```math
D_{\rm inc}\le\max(2,D_{\rm sl}),\qquad
D_{\rm sl}\le\max(4,2D_{\rm inc}).
```

If the request fixes all three bits of the edge, the first bound improves to one when the slope proof is linear.

### Simulating slopes on incidence bits

For the option with label $c$ at port $i$ write $`X_{i,c}`$. Substitute $`t_i=\sum_c cX_{i,c}`$, $`b=t_0`$ and $`a=t_1-t_0`$. The pure totals give $`t_0+t_1+t_2=0`$, so all port equations agree. Transport follows by relabelling options and the edge sum. Subtract the requested bit from one and multiply by each competitor to set it to zero using pair conflicts. This gives the requested reading at cap two. For linear proofs one can also eliminate the competitors affinely when the input fixes the entire edge. With just one incidence fixed, degree two may really be necessary.

Expand $`(t_1-t_0)^2`$ by using the two edge sums and their Boolean and pair equations. The result is $`\sum_{c,d}(c-d)^2 X_{1,c}X_{0,d}`$. Equal labels collide at the vertex. All other coefficients equal one, and the two edge sums give one. This costs degree two. Cubing each linear form in characteristic three yields a sum of cubes of individual bits, reduced by their Boolean rows through degree three. Cubic field axioms need translation only at caps at least three. This proves the first bound using affine substitution.

### Simulating incidence bits on slopes

Map $`X_{i,c}`$ to $`1-(t_i-c)^2`$. The two endpoint expressions for one option differ by the transport equation times an affine factor. For one port the three indicators sum to one identically. Across three ports their sum for a fixed colour equals $`a^2`$. Each Boolean, within-edge pair or same-colour pair equation now has degree at most four. Reduce powers by $`a^2-1`$ and $`b^3-b`$ without raising this degree, first moving to the same vertex by transport if needed. The remainder has degree at most one in $a$ and two in $b$. It vanishes on the six points with nonzero slope because each of them is an actual permutation. Successive univariate interpolation makes the remainder zero. The requested bit follows immediately from its linear reading.

For either simulation, a nonzero parent of a legal formal multiplication at cap $D$ has degree at most $`D-1`$ even after earlier cancellations. Distribute multiplication by the mapped coordinate into monomials and charge each intermediate product. An affine map keeps the cap, a quadratic map costs at most $`2D`$. The fixed local substitutions cost $`2^{O(D)}`$ times polynomial overhead in the input length and original proof size by direct expansion. This is polynomial for bounded degree.

## Either class of totals alone still leaves degree four

Use the [alternating cube check](../experiments/which_colour_sums_leave_the_pure_ternaries_independent.py). Let $W$ be a nonempty collection of Boolean assignments satisfying the request and all equations other than certain dropped ternaries. For each dropped violation $f$ find a cube of eight points of $W$. Each printed coordinate on the cube is constant or depends on one of the three directions. Require that the alternating sum on $f$ is a unit and on every other dropped violation is zero.

The alternating sum kills degree at most two over every field. Restricted to $W$, a line of any degree-three proof is a linear combination of dropped violations. This holds initially and under linear combination. When multiplying, the parent has degree at most two, so every coefficient is zero by the cubes and the parent vanishes on $W$. The constant one cannot appear.

### Only the pure totals

At the requested edge keep exactly the chosen option. For **each** other edge find a perfect matching between pure rows avoiding all three options at that edge. To check this, retain the requested option, remove its endpoints and all other options of those two edges, and match the remainder. On all the small cases below this succeeds. The instances use three distinct pure labels on each fibre, and all three pure bits of the omitted edge are zero in the resulting assignment.

Drop the four exterior majority clauses on each edge other than the requested one. For a dropped clause use the associated matching. Set majority bits to complementary rare values except at the omitted edge, where all six majority names are free. Change its three clause coordinates independently. Every remaining dropped clause misses a direction. This certifies failure even with all pure totals and pure pairs granted.

### Only the edge totals

Now keep the edge choices exact. Find a set $U$ of base vertices containing both requested endpoints. Require a legal colouring of the incident edges at $U$ respecting the request and the local permutations. Require every outside vertex to have at least two incident edges with both ends outside. Require every boundary edge separately to attain all three labels among such colourings. The finite search enlarges the endpoint set whenever a vertex has too few free edges or a boundary edge has a missing label. It checks the final conditions directly.

Drop the pure disjunctions at outside vertices and set all majority bits to complementary rare values. To isolate the clause demanding label $c$ at outside vertex $v$, vary two free edges independently between $c$ and different alternatives. Give the third edge label $c$ in one setting and a different label in the other. If it goes to $U$, switch a whole legal colouring at $U$ along this third direction. No variable depends on two directions. The target violation appears in exactly one setting. For a different label at $v$ one of the two free switches can never supply that label. At any other vertex at least one of the two free switches is absent, since the graph is simple. This gives the required alternating sums. It allows every edge sum, edge pair and field equation.

The table counts dropped clauses tested on eight points **each**, using original signed literal coordinates at both shuffles. The local choices are colourings on edges incident to $U$ only.

| Clauses | Requested triple index | Pure totals only | Edge totals only | $`\lvert U\rvert`$ | Local choices |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 585 | 1 | 152 | 60 | 6 | 64 |
| 720 | 1 | 188 | 69 | 9 | 20 |
| 810 | 12 | 212 | 90 | 6 | 20 |
| 810 | 4 | 212 | 84 | 8 | 25 |
| 1,440 | 14 | 380 | 174 | 6 | 20 |
| 1,440 | 3 | 380 | 168 | 8 | 25 |

## Reading the missed request

On the [growing grid](one-ternary-equation-per-square-in-a-signed-cover.md#a-growing-test-where-every-square-changes-the-colour) of width $w$, sum the readings at all right ends minus all left ends. Every vertex contributes zero because all labels occur exactly once. Every shifted square contributes one. The reflected edge with left label $c$ contributes $`-2c=c`$. Thus $`c=-w^2`$ in the ternary field.

At width three, edge one reads zero. Requesting triple 12 forces the same label on edge four at their common left vertex. This sets its slope to zero, contradicting the nonzero square. In incidence coordinates use the linear weighted total for the first edge, and its pair exclusions to kill its two shifted choices. Its remaining bit must be one, conflicting with the request. The same comparison works at all widths for the corresponding local label. [Independent check](../experiments/testing_a_forced_neighbour_before_the_square_choice.py) verifies this rule rejects exactly the six absent indices 4, 5, 12, 15, 27 and 33 at width three. It can recover the forced edge by trying the three labels through linear conservation on the public reconstruction.

The **reflected edge itself** gives a strict pin cost. With a different requested colour the linear reading equations fail. With a single corresponding incidence unit, the linear incidence system survives, of dimension 35 at width three and 63 at width four. Setting both competitors to zero makes it inconsistent. The [rank replay](../experiments/ternary_cubic_closure_after_the_signed_choice_totals.py) checks indices 4 and 3 respectively on both signs. Thus the apparent saving from two to one disappears on charging the bit-to-reading conversion.

The original degree-four refutation comparison holds on the growing false requests since the local proof supplies all totals, the ternary calculation finishes, and the original exterior cubes apply. For the edge-only comparison the two squares at the reflected arc give $`\lvert U\rvert=8`$ on a wrong request at that arc. For the conflicting neighbour in its first square use that square and the two opposite endpoints of its remaining arcs incident to the pinned ends, giving $`\lvert U\rvert=6`$. The search verified those local criteria at widths 3, 4, 5 and 16. Full eight-point and matching checks are limited to the displayed sizes. The other choice has an actual word by [square completion](one-ternary-equation-per-square-in-a-signed-cover.md). The test returned words through both 23,040-clause signs.

A different request at width four, literals $`-418,258`$, is feasible. The initial rank selection declines and the [explicit line selection](../experiments/testing_a_forced_neighbour_before_the_square_choice.py) reconstructs a verified word on each sign. No refutation is sought there. Success of a proof search on the false neighbour gives no algorithm for choosing that exceptional completion.

## Exact calculations and checks

The [two-chart computation](../experiments/ternary_cubic_closure_after_the_signed_choice_totals.py) eliminates the linear equations first. Substitution by the resulting affine forms cannot increase degree. Conversely each polynomial of degree $d$ agrees with its reduced form by the linear equations times monomials through degree $`d-1`$, using successive substitution. Thus degree at caps at least two is preserved for these presentations, with field rows entering at their actual degrees. For incidence Boolean squares, multiply the corresponding total by the bit and remove the pairs. This justifies omitting explicit squares after elimination.

At each cap the code uses **formal** monomials, including powers, and echelon reduction with highest-degree pivots. Every new independent pivot below the cap enters a queue for all variable multiples. Higher pivots cannot participate in a lower-degree combination because their leading terms differ. On a surviving test the final queue condition is independently checked on the full filtered basis.

| Clauses | Slope variables | Incidence variables | Slope quadratic ranks | Incidence quadratic ranks | One at degree two |
| ---: | ---: | ---: | --- | --- | --- |
| 585 | 12 | 25 | 26 to 38 | 116 to 175 to 195 to 211 to 227 | no |
| 720 | 15 | 31 | 32 to 47 | 143 to 220 to 271 | yes |
| 810 | 17 | 35 | 36 | 159 | yes |

For 585, the cubic slope computation reaches one at rank 440 of 455. The cubic incidence runs reach one at ranks 3,169 and 3,111 of 3,276. A rejecting rank is measured when the test stops. The variables are counted after elimination, with no assertion that a smaller system finishes at lower degree. The same files gave 12 and 64 checked words at 585 and 720 respectively per signing via the earlier cover reader. The 810 control also checks a genuine singular completion at index zero.

[Lean](../lean/TwoFilledColoursOnOnePureRow.lean) proves the two-stage cancellation and the same-row pair derivation at formal cap four in the [earlier calculus](../lean/AffineSubstitutionInPolynomialCalculus.lean). It takes the two remaining row violations and five cross products as already derived, permitting arbitrary affine literals. It does not check graph extraction, the supplied pair proofs, or the finite ranks. In a clean archive with Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, both `TwoFilledColours.last` and `TwoFilledColours.pair` report `propext`, `Classical.choice` and `Quot.sound`. Set `src` to the absolute archive `lean` directory and run in the mathlib project.

```sh
out=$(mktemp -d)
export LEAN_PATH="$out:${LEAN_PATH:-}"
for name in DegreeOfAnEditedHallLine AffineSubstitutionInPolynomialCalculus TwoFilledColoursOnOnePureRow
do
  lake env lean --trust=0 -DwarningAsError=true --root="$src" -o "$out/$name.olean" "$src/$name.lean"
done
```

Both Python programs passed from signed archives. These are proof-system and witness-reader comparisons, with no transfer to unrestricted polynomial-time computation.
