# The price of a vacant slot on both signed pins

December 15, 2026. Family 947. Use the [signed generator](../experiments/two_families_of_odd_demands_on_the_same_slots.py) at **fa2ea4e92**. Keep three special demands per bank, put $`s=2(h+1)`$ odd spares in every menu and include the extra neutral spare with even demand. Write $`m=s+5`$ for the number of slots.

**Claim.** Ordinary binary polynomial calculus has degree $`\Theta(h)`$ for both of the following tasks on the same family.

* On the zero pin derive the constant one.
* On the one pin derive that a specified ordinary slot cannot choose the neutral spare. This is a true affine equation in old primary bits. The branch has real witnesses.

For either task the [public compiler](../experiments/charging_the_counter_with_a_neutral_spare.py) produces polynomial size proofs of formal degree three with $`O(\log h)`$ binary AND depth. The positive proof derives the neutral exclusions simultaneously for **all** slots. The depth is optimal up to constants at bounded degree even with unlimited affine names. The compiler uses only the signed triples on the public reader's recognized layouts. The ordinary lower bounds apply to every completed invertibly mixed print of the specified gate type. They use the writer's chart only to transport a hypothetical derivation.

The [three-spare result](which-integer-count-is-needed-on-the-two-signed-slot-tests.md) explains the change of regime. There, once the special banks were occupied, three spares competed for just two slots. A single tentative placement disposed of that conflict at degree three. Here, allowing a *paired* vacancy preserves a hard pigeonhole restriction. A prescribed legal word and a proof that some other bit is impossible have different costs.

## Literal problem and comparisons

The [public solver](choosing-the-same-slots-for-two-sets-of-odd-demands.md) handles these inputs by choosing a minimum number of active slots in a graphic representation. Grant that witness algorithm, the [local mixed quadratic recovery](choosing-a-witness-by-matching-hidden-odd-demands.md), the [signed gate analysis](the-degree-of-both-choices-on-the-hidden-pigeonhole-guards.md) and the [count on a permuted list](near-linear-cubic-counting-proofs-for-the-even-matching-graphs.md). The issue is the cost of proving the branch decision and a forced fact about every solution of its sibling. No assumption on complexity classes is used.

I checked perfect matching with two surplus vertices, onto functional pigeonholes, graph expansion, binary Nullstellensatz, dynamic degree and last fall. The discussion following [CCC 2021, Theorem 2, page 5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol200-ccc2021/LIPIcs.CCC.2021.3/LIPIcs.CCC.2021.3.pdf#page=5) gives a low-degree count modulo four in a different encoding of perfect matching. The displayed theorem concerns tree-like resolution with parity. The shortcut uses fixed occupation on **both** shores. Here the neutral has even parity, which permits two vacant positions. Changing a paired position from vacant to occupied on both copies changes the count by two modulo four while preserving the vacancy parity and local exclusions. This is a local comparison, with the individual demand equations still to be imposed.

In source order each slot has $`s+4`$ private bits. All zero means neutral. The first $s$ bits select individual odd spares and the last four are the rectangle entries. The equations within each slot are

```math
x_i\sum_{j\gt i}x_j=0 .
```

A second-to-last one would violate a guard, so a slot is empty or a singleton. The signed writer also has a pin bit $z$. The first three slots offer the three special left labels in cyclic adjacent pairs, the next three the three special right labels in the same way. The ordinary endpoints on the other side are as in the generator, including the optional extra even left label. The final $`s-1`$ slots offer only ordinary pairs and the common spare pool. At $z=0$ we need all six specials odd. At $z=1$ one special right label is exchanged for an ordinary right label. The $s$ odd spares and distinct special demands use mutually disjoint events. Thus $`m+1`$ odd tests are mandatory at zero and $m$ at one. At one, take the first real pair in each of the first five slots and give the remaining $s$ slots a permutation of the odd spares. This meets all other parities. Saturation forbids every neutral event, which on a slot $j$ has indicator

```math
u_j=1+\sum_{i=1}^{s+4} x_{ji} .
```

## Lower bound through every physical name

Use [Mikša and Nordström, JACM, Theorem 5.8](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38). On a bipartite graph of left degree at most $b$ with $`(a,\delta)`$ boundary expansion, functional pigeonhole refutations require degree greater than $`\delta a/(2b)`$. Use [three permutations with one deleted hole](cubic-matching-graphs-with-two-unmatched-vertices-in-characteristic-two.md) to obtain $`h+1`$ pigeons against $h$ holes with $`b\le3`$, $`a=\Omega(h)`$ and constant positive $`\delta`$. Existence suffices because the signed family has all spare incidences. Use selection value one. If the source uses zero for selected, complement each variable first, as in the [formal literal audit](what-the-cubic-matching-transfer-costs-on-formal-literals.md). This affine operation preserves degree.

Here are restrictions for the two pins, numbering the slots from zero.

1. At zero fix the first seven slots to their first real pair except that slot two takes the second real pair. With the extra left label, also change slot five to the third real pair. This gives the required six special and ordinary parities. Indeed the ordinary right endpoints on the first three slots are then $`3,4,3`$ and slot six supplies another $3$. The ordinary left endpoints on slots three to five are also $`3,4,3`$ and slot six again supplies $3$. This leaves $`s-2`$ slots. This part is the [earlier row restriction](../experiments/restricting_the_coupled_choice_to_the_spare_demands.py).
2. At one fix the first five real choices as in the legal assignment. Set **two** of the other $s$ slots to neutral, including the specified ordinary slot. Its target $`u_j`$ becomes one. This restriction is applied to an alleged proof. It need not preserve a solution. There are again $`s-2`$ slots left.

Split the free slots into two copies of the $h$ holes, and split the odd spares into two copies of the $`h+1`$ pigeons. For each source edge set the corresponding bit in **both** copies to the same variable. Set the rest of the free bits to zero. All neutral contributions from paired holes cancel. Every guard now gives a sum of pair conflicts at one hole, or zero. Each pigeon produces its odd row twice. From the usual at-least-one axiom $`\prod_{e\ni i}(1+X_e)`$ cancel all terms of degree at least two with the functionality pairs of pigeon $i$. This costs degree at most three. The real and pin equations reduce to zero. Thus the source generates every restricted row with the claimed cap.

Use formal polynomial calculus over $`\mathbb F_2`$ with Boolean equations, charging products before cancellation and allowing reuse of lower-degree consequences. Write the inverse primary chart as affine forms in the restricted bits. The three pads become their signed constants, every signed AND output becomes a product of two affine literals and every private XOR prefix becomes the sum of the already routed terms with its sign. Every old bit is therefore of degree at most two. For separate literal complements substitute one plus the corresponding image. Complementarity is then exact and the two Boolean equations reduce by source squares at degree at most four.

All pad and product clauses vanish modulo Boolean reduction at cap six. For one XOR corner write $f,g,k$ for agreement with its three forbidden values. Then $`f+g+k`$ is the parity violation, either zero or a linear combination of the original restricted rows up to Boolean reductions. Multiply by $`fg`$ after the sum has fallen to degree at most two. The identity

```math
fgk=fg(f+g+k)\pmod{X_e^2+X_e}
```

costs at most six, including both square reductions. Thus the apparent extra equations on the signed private bits are paid. A proof at cap $D$ now gives a source refutation at cap $`\max(6,2D)`$. Indeed a multiplication step starts from a parent at degree at most $`D-1`$ and the new factor has degree at most two. Projecting to the Boolean quotient is valid for the source theorem. This proves both lower bounds, including the target in the satisfiable ideal.

## Ordinary upper bound and the length of the print

From the proper old clauses recover pad values, products, private XOR values, and the original core row span at degree three as in the [gate analysis](the-degree-of-both-choices-on-the-hidden-pigeonhole-guards.md#transporting-through-the-actual-gates). Descending in the guard order gives the pair exclusions in each slot at cap three. After using the pin, at most one factor per slot remains. The products of one choice indicator per slot, using the neutral indicator as well, form a basis of the functions on these local assignments. Indeed they are point indicators and their number equals the number of monomials using at most one variable per slot. Each such product on an assignment failing a global row is derivable at cap $`m+1`$ by multiplying that row by the product and removing pairs. This derives one or the required affine member at cap $`O(m)`$.

The same bound holds for last fall degree including all private bits. Reduce a monomial from left to right, retaining at most $m$ primary factors in the reduced prefix. Multiplying by the next old name costs one additional degree. Substituting its quadratic expression and removing pairs costs at most $`m+2`$ or three. To derive the equality with the unreduced monomial of degree $d$, multiply the preceding equality only after the reduction, at cap $`\max(d,m+2,3)`$. Finish with the point basis. For a degree-compatible order, all monomials above degree $m$ therefore reduce and every minimal leader has degree at most $`m+1`$. Under [Caminata and Gorla, v2, Theorem 3.1](https://arxiv.org/pdf/2112.05579v2#page=11), the solving degree in this convention is also $`\Theta(h)`$. This grants dynamic reuse, unlike a single matrix of initial multiples.

There are $`p=m(s+4)+1=\Theta(h^2)`$ primaries and $`O(h^2)`$ independent rows. For a completed print let $B$ be the number of different products, $r$ the number of independent rows, and $`a_i`$ their routed lengths after product corrections, ignoring constant terms. The number $N$ of live old names on a print using all its primaries and the clause count $C$ are

```math
\begin{aligned}
N&=p+3+B+\sum_i(a_i-3),\\[0pt]
C&=7+3B+4\sum_i(a_i-2).
\end{aligned}
```

Each product occurs just once as a definition. Its name and up to two primary corrections and a constant implement its signed routing. The final three terms in a row need no output name. Since $`B\le\binom p2`$ and $`a_i\le B+p`$, both bounds are $`O(h^6)`$. This yields degree $`\Omega(N^{1/6})`$. The [degree to size inequality, Theorem 2.3](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=8) on the actual old names alone gives an exponent of order $`h^2/N`$ for refutation, which need not grow. With formal complements the denominator doubles. The substitution above preserves a degree bound and may expand monomials. No exponential size conclusion on arbitrary scrambles follows here.

The existence of growing prints does not require the random basis search to succeed for every seed. Mix the pin into one primary slot coordinate so every variable participates in a polar. Take the sum of the first guards of seven distinct slots, of polar rank fourteen. Include it in a basis and add it to every other row of rank below eight. The new ranks are at least eight by subadditivity and alternation, so each routed row has at least four product terms. The writer's basis-preserving option then works. On this choice, each input bit appears in some product as required by the public parser. The unsigned local supports are the original slot spaces in new coordinates, since the adjacent edges on suffix forms give a connected path in each slot. The pin is retained as a linking equation. The source affine rows survive modulo any dependencies, and restricting them to the slot coordinates after using the pin preserves all within-slot differences. There is no collapse of menu entries. Arbitrary chart recovery beyond the earlier reader's hypotheses is not required.

## Paid derivation at the public interface

The compiler reads the signed triples alone. Use the [sparse parity search](which-integer-count-is-needed-on-the-two-signed-slot-tests.md) on the four corners of the unique vanishing quartet in each recovered menu. The complement now has $`s+1`$ spare points. Match these by translation to one reference set. More than two affinely independent points have no nonzero translation period. Test each complete spare support for its forced parity by the common dual functional and local offsets used in that search. One support is even and $s$ are odd. This parity is unambiguous on both pins since the target belongs to the span after translation, by the same ordinary-endpoint adjustment as for three spares.

Keep the odd supports using two rectangle positions in each of two slots. Try all lists of six, then five, pairwise disjoint. These are polynomial searches since there are only three special demands in each bank. On the zero pin the six displayed special supports pass. On the one pin five pass, and six are impossible by a real witness. No negative decision uses failed search. As before, interpolate one affine bit for every event, derive all within-slot pair exclusions, and derive each odd row by elimination from the printed equations. All occurrences of a point in the chosen list are disjoint. The fresh indicators are logically separate from the possibly dependent affine images of their **labels**. The local points themselves form an affine simplex.

For every odd test mark one true event by a balanced parity tree. At each slot the marks arriving there are pairwise incompatible. Add a fill bit which is one plus their parity. The proved counts of the tests and of filled slots are now compared by the [same permutation proof](near-linear-cubic-counting-proofs-for-the-even-matching-graphs.md). At zero this forces $`m+1`$ plus the fills to equal $m$, refuted by the high carry column.

**Reversing the count on the good branch.** Here there are $m$ marked tests and $m$ filled slots. Their count words are equal to the same constant. Reading upwards from column zero, the carry into the next column and each bit of the total fill count are zero by the full-adder equations. To descend the fill-count tree one needs an implication in the opposite direction. Use three input bits $x,y,z$ with sum bit $a$ and outgoing carry $b$. For any ordering of the inputs, with squares still formal,

```math
\begin{aligned}
x={}&(x+xy)(a+x+y+z)+(x+xy)a\\[0pt]
    &+x(b+xy+xz+yz)+xb\\[0pt]
    &+(1+z)(x^2+x)+x(y^2+y).
\end{aligned}
```

If both outputs are zero this derives each input zero at cap three. Start at the extra high column, which records the last carry, and work back down each addition. Omitting that column would let two ones sum to zero in a one-bit counter. Recursing gives every fill bit zero. Each neutral event $u$ is incompatible with every mark in its slot. Multiply the fill equation by $u$ to obtain $`u=0`$, then eliminate the indicator abbreviation and return its affine polynomial on the original ranked primaries. The verifier requires the actual target list from the caller. A list of indices cannot replace the final constant in its default refutation mode.

There are $`O(h^2)`$ occurrences including spare entries, and at most $`s+4`$ marks per slot. Counting and permutation use $`O(h^2\log(h+2))`$ gates, and slot pair checks cost $`O(h^3)`$ operations in addition to the arithmetic. Affine reconstruction needs at most $`O(h^4)`$ XOR gates from the old primary bits and local coordinates. All gate clauses and field equations are paid, with polynomial elimination and local degree-three tables. AND depth is $`O(\log h)`$. No exact integer comparison is taken as a proof rule.

Conversely, substitute out any acyclic binary XOR and AND extensions of multiplicative depth $b$ over the same clauses. Each name has degree at most $`2^b`$ in old variables. Its gate clauses and field equations vanish identically on the Boolean cube, so they are derivable there by reducing powers. A proof at cap $`D\ge3`$ yields an ordinary proof at cap $`D\,2^b`$, also for the affine target on old names. Thus at bounded degree both tasks require logarithmic multiplicative depth. This allows arbitrary affine changes and reuse at every stage. It does not cover extra inference rules or general implicitly specified helpers.

## Physical checks and limits

The [formal tests](../experiments/checking_both_neutral_slot_proofs_on_the_signed_primaries.py) use the [graphic solver's build](which-graphic-menu-differences-allow-an-actual-choice.md#reproduction-and-scope) for the witness comparator, with its executable set by the environment variable `CMR_GRAPHIC`. The count producer is independent of that executable. The [replay checker](../experiments/replay_a_printed_cubic_extension_trace.py) checks the JSON proofs with repeated powers and without the source chart. The writer's chart is used afterward to compare the complete set of original targets. Swapping a single target reference fails verification. The public witness satisfies every old and added clause on each positive signing.

For four odd spares plus the neutral, each signing at each pin has 73 primaries, 91,598 old names and 363,785 old clauses. The integer optimizer requires seven active pairs at zero and five at one against budget five. Each of the four proofs has depth twelve. Operation counts are binary additions and single-variable multiplications checked by the trace reader.

| Pin | Sign | Additional XOR | Additional AND | Total names | Added clauses | Operations |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Reject | 0 | 12,037 | 9,302 | 112,937 | 76,054 | 815,063 |
| Reject | 1 | 12,037 | 9,302 | 112,937 | 76,054 | 815,149 |
| All nine exclusions | 0 | 11,302 | 8,584 | 111,484 | 70,960 | 776,637 |
| All nine exclusions | 1 | 11,302 | 8,584 | 111,484 | 70,960 | 776,780 |

The previous tentative-event procedure stopped after 582 implications and 30 deletions at zero. This observation alone proves no degree bound. The [separate substitution check](../experiments/twin_vacancies_on_the_actual_signed_slot_names.py) covered every old name, 2,622 product definitions and 88,978 XOR triples per file. Of 355,912 XOR clauses, 27 at zero and 24 at one have nonzero images after Boolean reduction, with exactly the parity-row certificates above. All other clauses reduce to zero. These small files have $h=1$ and serve to check the map. Through $h=40$ another 54 direct core restrictions including the open parent and 18 alternative frozen pairs give the asserted rows. These finite graphs need no expansion assumption. The asymptotic degree argument uses the expanding source separately.

[Lean](../lean/ZeroCountForcesEveryLeaf.lean) at version 4.19, trust zero with warnings as errors, checked the unreduced cubic identity by formal term cancellation and the reversal for arbitrary lists of full-adder columns. Both are axiom-free. The discarded-overflow control uses propositional extensionality. The expansion transfer, cost bounds and signed parser remain mathematical arguments with Python controls. This separates proof resources on a publicly solvable family. It changes no complexity class implication.
