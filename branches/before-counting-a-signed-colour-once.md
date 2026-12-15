# Before counting a signed colour once

December 15, 2026. Family 947.

**Result.** The [binary cubic choice procedure](which-colour-survives-the-cubic-equations-on-a-signed-choice.md) starts with a genuine additional inference. Its native exact-one equations permit rejection of the middle choice on three signed controls at degree three. At that cap ordinary polynomial calculus on the original clauses cannot reject the same choice. On a growing family with connected public rare graph and simple pairwise projections, rejection needs **linear degree and exponential formal proof size** over every field, whereas after the exact-one inference it takes degree two over the binary field. A polynomial algorithm on those same signed clauses constructs a word with the other bit. No complexity class separation follows.

## Two inputs to the proof calculation

Use the [compact printer and reader](../experiments/rainbow_matchings_in_the_compact_sat_source.py). Take three shores $X,Y,Z$ of size $q$ with $`3q`$ triples, each element in three triples. The $Z$ elements are called colours. In the original orientation a triple $i$ has rare bit $`x_i`$ and majority bits $`u_i,v_i`$. Sign changes and permutations are allowed on all printed names. In the following list each disjunction is represented by the product of its **false** indicators set to zero. Include the Boolean equations. Degree always charges the actual product before cancellation against another line.

* Three clauses per triple forbid exactly the corners with $`x_i=1`$ and at least one majority bit set. Thus $`x_i u_i=x_i v_i=0`$ follows by adding pairs of violations at degree three.
* Each element of $X$ and $Y$ requires at least one of its rare bits. The violation is $`\prod_i(1-x_i)`$ on its row.
* Each colour has three cyclic clauses $`u_i\vee v_i\vee u_j`$ for consecutive triples, and the disjunction of its three $v$ bits. Two selected triples in a colour would violate a cyclic clause.

This gives $`9q`$ names and $`15q`$ ternaries. To pin a signed rare literal, either impose that unit or append the four clauses using that literal and all signs on two new names. Summing the latter four violations gives the unit. A lower bound against the unit also holds for the four clauses by fixing the new names.

**Saturation.** At least $q$ rare bits are selected by the $X$ rows. At most $q$ are selected by the colour capacities. Consequently each row in each shore contains exactly one, including the $Y$ rows. The native equations assert sum one and all pair exclusions on each row. Conversely any exact cover extends by setting both majority bits to the complement of the rare bit. This recovers a real word without asserting unique extension. The [fixed-girth transport](preserving-every-cover-at-each-prescribed-even-girth.md) starts with exact-one rows. It cannot supply the missing step from these disjunctions.

## What cap three misses on the existing signs

Suppose every pure row on $X$ or $Y$ meets each colour at most once. Consider the open file or a request setting one rare bit to one. In the latter case fix its entire colour to that choice with the canonical complementary majority bits. Retain all local and pure clauses but drop the four exterior majority clauses on each untouched colour. Let $W$ be the assignments obeying the retained system and these fixings.

For each dropped clause $j$ construct a cube of eight points in $W$. Put all rare bits of its colour to zero and all rare bits outside that colour and the fixed one to one. Each pure clause still has a selected bit because at most two of its three incidences can have been lost. In the untouched colour under test all six majority names are now free. Vary just the three from clause $j$, keeping all other values fixed consistently. Summing a violation over this cube with alternating signs annihilates every other dropped violation because its distinct scope misses a direction. For $j$ the result is a unit. Normalize the sign and denote this functional by $`\Delta_j`$. It kills every polynomial of degree at most two.

Write $`f_j`$ for the dropped violations. Every line $p$ in a cap-three proof satisfies

```math
p\big|_W=\sum_j(\Delta_j p)\,f_j\big|_W.
```

This holds on the axioms and under linear combinations. A multiplication requires a parent of degree at most two. All its tests vanish, so the parent vanishes on $W$, as does its product. This proves the identity **under arbitrary reuse**. Literal complements in PCR evaluate affinely on the same cubes. A contradiction would violate the identity since $W$ is nonempty. Even a degree-two line enforcing a pair exclusion on an untouched colour is impossible. All its rare bits may be set simultaneously in $W$.

The cost of a colour pair exclusion on the open file is exactly four. For consecutive $i,j$ multiply the cyclic clause violation by $`x_i`$ and cancel terms containing $`x_i u_i`$ or $`x_i v_i`$ with the core consequences and their multiples through degree four. This leaves $`x_i(1-u_j)`$. Multiply by $`x_j`$ and use $`x_j u_j=0`$ to get $`x_i x_j=0`$. This argument gives local capacity only.

The [cube test](../experiments/isolating_each_exterior_clause_of_a_signed_cubic_choice.py) uses the actual signed scopes, fixes either no colour or each of the first three choices in turn, and checks every clause at all eight points for each omitted clause. The [public solver](../experiments/undoing_public_ports_before_choosing_a_signed_triple.py) independently supplies representatives, scored against the same old clauses. Counts refer to covers.

| Clauses | Signed middle literal at seeds 37 and 38 | Cubes open | Cubes per pin | Three cover counts |
| --- | --- | --- | --- | --- |
| 585 | −251 and −304 | 156 | 152 | 6, 0, 6 |
| 630 | 316 and −138 | 168 | 164 | 13, 0, 22 |
| 720 | 80 and −120 | 192 | 188 | 38, 0, 26 |

Grant the native comparisons for [42 colours](which-colour-survives-the-cubic-equations-on-a-signed-choice.md) and [39 and 48 colours](a-false-colour-with-signed-and-nonnegative-pair-weights.md). No exact minimum above three is claimed on the clause refutations in this table.

[Lean](../lean/IsolatingTheCubicExterior.lean) proves the binary invariant as `IsolatingTheCubicExterior.reconstruct` and `lowVanishing` for arbitrary test lists with the stated duality, admitting any multiplier once all tests vanish. The lemma `missed` covers a term missing one of the three directions. The assignment construction and its applicability to formal degree are mathematical arguments above. In a clean signed archive run `lean --trust=0 -DwarningAsError=true IsolatingTheCubicExterior.lean` under `lean/` at 4.19.0. The first two declarations use `propext` and `Quot.sound`. The last is axiom-free.

## A growing discrepancy on a single old literal

Use $h$ pigeons and $h$ colours with three disjoint perfect matchings, numbered $0,1,2$. Require that deleting the colour of pigeon zero's edge in matching zero gives a boundary expander on the pigeon side through a fixed linear size with expansion $`1/4`$. These data exist for every sufficiently large $h$.

Indeed the [three permutation estimate](what-the-cubic-matching-transfer-costs-on-formal-literals.md#a-direct-count-after-deleting-one-hole) gives this with probability tending to one for a fixed deleted colour, merging repeated edges. For deletion of the random neighbour of pigeon zero we need the estimate before deletion for **all** deletions at once. For sets of size $`t\ge2`$ loss of boundary below $`t/4`$ for some deletion leaves fewer than $`1+t/4`$ pre-deletion multiplicity-one neighbours. If there are $a$ destinations before deletion, $`2a\lt3t+1+t/4`$, hence $`a\le15t/8`$. The [union bound on these small images](cubic-matching-graphs-with-two-unmatched-vertices-in-characteristic-two.md) is $`[C(t/h)^{1/8}]^t`$ and sums to a vanishing probability up to a sufficiently small fixed fraction of $h$. Singletons are automatic on disjoint permutations.

The probability of disjointness stays bounded below. To avoid $r$ disjoint previous permutations with $`r=1,2`$, there are $`rh`$ forbidden cells, each sharing a row or column with boundedly many others. The number of ordered $j$-tuples in distinct rows and columns is $`(rh)^j+O_j(h^{j-1})`$ for fixed positive $j$. Each occurs with probability $`1/(h)_j`$ using the falling factorial. Bonferroni bounds converge as the fixed truncation grows to $`e^{-r}`$ uniformly in the previous permutations. Thus the simultaneous requirement holds. The small numerical examples below test the map only.

### The printed incidence

Use the [constructor](../experiments/twin_edge_copies_in_a_cubic_signed_colour_pin.py). Add a disjoint complete bipartite graph on three pigeons and three colours with its cyclic matchings, number the dummy pigeons and colours from $h$, and put $`g=h+3`$. Make two copies of the resulting $g$ by $g$ graph. There are $`M=6g`$ edge occurrences in total. The occurrence with copy $b$, local pigeon $i$ and matching index $j$ has number $`e=3(bg+i)+j`$. Let $`a_e=bg+i`$ and let $`z_e`$ be the corresponding colour index including the copy offset. Use $`e^*=e+3g`$ modulo $M$ for the other copy. Each shore has $`2g`$ main elements and $M$ private elements denoted by primes. Thus $`q=8g`$.

Write $`u=3h`$ for the first dummy edge in copy zero. Swap $`z_u`$ and $`z_0`$ in copy zero only, retaining the new notation for their values. Put $`y_0=u`$ and $`y_e=e`$ otherwise. Let $`d_e=e+1`$ modulo $M$ except that $`d_{u-1}=0`$. Use the following four triples for each occurrence.

```math
\begin{array}{c|ccc}
 &X&Y&Z\\[0pt]
A_e & a_e & y_e' & z_e\\[0pt]
B_e & e'  & a_e  & e'\\[0pt]
C_e & e'  & e'   & (e^*)'\\[0pt]
D_e & e'  & d_e' & (e+1)'
\end{array}
```

The last successor is always modulo $M$, even for $`e=u-1`$. All elements occur three times. The moved $Y$ incidence of $`A_0`$ is balanced by the redirected $`D_{u-1}`$. All three pair projections are simple. In particular the $`Y,Z`$ pairs at the exceptional private $Y$ element $`0'`$ use private colours $`3g,0,u`$ which are distinct. At $`u'`$ the two main colours differ. The private $`X,Y`$ edges contain the alternating cycle given by $C$ and the ordinary successor, with one edge redirected. The path left on deleting that edge is connected. Every main $X$ or $Y$ attaches to it. Thus the graph required by the public reader is connected. The $`X,Z`$ projection deliberately has separate components.

Write $`\alpha,\beta`$ for the rare bits of $`A_u,A_0`$. Both triples meet $`u'`$ on $Y$. Subtract the sum of the first $h$ main $X$ equations from the sum of the first $h$ main $Z$ equations. All native right sides cancel and the left side is $`\alpha-\beta`$. Multiply by $`\alpha`$ and use the Boolean equation and the pair exclusion at $`u'`$ to obtain $`\alpha=0`$. The native rejection of $`\alpha=1`$ costs exactly two over the binary field because all rare bits set to one satisfy the linear rows. The public test eliminates the rows and checks the pair differences sharing a shore with the requested bit. It needs no identification of the cut. Equivalently one could subtract the two three-row sums on the dummy component. Thus this example does not require importing many native rows.

### Every original axiom under the wrong pin

Use the functional pigeonhole principle on the first $h$ pigeons with the designated colour deleted. Write $`v_e`$ for a selected-edge bit, using the **same** variable for twin occurrences. Put $`v_e=0`$ on every original edge to the deleted colour, including the redirected $`e=0`$ and its twin. For dummy pigeons use value one exactly on their matching-zero edges in both copies. Do this before accounting for the exchange of destinations. Substitute rare values

```math
(A_e,B_e,C_e,D_e)\longmapsto(v_e,v_e,1-v_e,0).
```

Both majority bits map to the complement of their own rare value. Undo every literal sign and permutation in the map. Two extra pin names can be fixed arbitrarily since $`\alpha`$ maps to one. The following verification uses only products of linear literals.

1. Each core violation has a Boolean conflict or a zero factor. Main $X$ rows and main $Y$ rows on real pigeons are the source at-least-one axioms. Each occurs twice per shore. Main dummy rows have a true entry.
2. Each private $X$ has $`v_e,1-v_e`$. The same holds at ordinary private $Y$ sites. At $`0'`$ the triple $`C_0`$ takes value one. At $`u'`$ the triple $`A_u`$ takes value one.
3. Each private colour has complementary values from $`B_e,C_{e^*}`$ and a zero. At the deleted main colour all its original edges are zero and the new edge, if present, is one. At dummy colours the chosen constant entries remain disjoint. At any other main colour, simultaneous ones on two different incoming edges would be a source hole collision. Under the substitution a cyclic violation is a product of the first rare value twice and the second once. The triple violation is a product of three rare values. Each is a degree-at-most-three multiple of a Boolean or collision axiom, or zero. No axiom requiring a hole to be occupied is used.

For the source convention of [Mikša and Nordström, equations (3.7a)–(3.7c)](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=16) put $`v_e=1-X_e`$ on surviving edges, as in the [formal literal check](what-the-cubic-matching-transfer-costs-on-formal-literals.md). Every literal is constant, a variable or a complement. The images of Boolean and complementarity axioms are zero or signed Boolean equations. Simulate a multiplication by a complement by one variable multiplication and a subtraction. Linear combinations and arbitrary reuse follow directly. A degree $D$ refutation therefore yields a source refutation of degree at most $`\max(3,D)`$. This is also true of a derivation of $`\alpha=0`$ on the open print. Even the single native sum-one row on main dummy colour $h$ of copy zero pulls back to a nonzero constant, since the swap leaves that colour empty.

[Theorem 5.8](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38) forces source degree greater than $`s/24`$ for expansion through $s$ pigeons. So the literal degree is $`\Omega(h)=\Omega(q)`$. Apply [Theorem 2.3](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=8) directly on the **printed** false trial with degree-three axioms and $`9q+2`$ Boolean names, or twice this if counting formal complements separately. The resulting formal PC and PCR refutation sizes are $`\exp(\Omega(q))`$. A derivation of the marker exclusion alone would extend by constant work to such a refutation. No size preservation under complement expansion is needed. These claims concern ordinary derivations with the printed variables. Arbitrary extension gates or a global counting rule change the proof system.

## How to get the true word from the same clauses

An explicit covering choice uses matching one throughout the ordinary and dummy parts, hence avoids both exceptional edges and their twins. Here is how the [public routine](../experiments/twin_edge_copies_in_a_cubic_signed_colour_pin.py) finds a word without that indexing.

Try both orderings of the bipartite pure rows of the signed reader. In the correct order the largest $`X,Z`$ component consists of all private elements, since edges $B$ and $D$ already connect them cyclically and each shore has only $`2g`$ main elements. This determines all triples of type $A$. Among their $Y$ endpoints one is double and the private endpoint $`0'`$ is missing. Try each additional endpoint to complete the private set. The edges from private $X$ to main $Y$ give $B$.

On the private $`X,Y`$ graph enumerate perfect matchings. This connected graph has as many edges as vertices, so it has one cycle. Two distinct perfect matchings differ on that cycle. Find one and forbid each of its edges in turn to obtain the other if present. Keep the initial answer itself, since copying a graph before a repeat call may already change the returned matching. One trial is the set $C$.

Associate a private $X$ with the $A$ triple at the $Y$ endpoint of its matched $C$. For the doubled and missing endpoints try the two ways of distributing the doubled pair. The correct assignment recovers the original associations before moving $`A_0`$. Following the colour of $B$ back through $C$ gives the twin involution. Omit the two exceptional occurrences and their twins. For the remaining occurrences form a bipartite graph of unordered twin pairs of main $X$ and main $Z$ endpoints of $A$. In the correct trial these are exactly the original pigeon and colour vertices, with the two matching-zero edges removed. Matching one guarantees a perfect matching.

Use both occurrences of each matched pair. On those occurrences choose $A,B$, and elsewhere choose $C$. Select no $D$. Each main row is covered once, including $Y$ via the corresponding $B$. Each private row is covered once since twins agree and both exceptional occurrences are off. Test every proposed cover and its full complementary word. There are two shore orderings, at most $q$ missing-endpoint guesses, at most $`M+1`$ private matching trials per guess and two assignments of the exception. Each trial uses polynomial work including the last matching. On a failed recognition or incomplete search the method can decline. The stated guarantee is on the construction.

## Physical replay

The [growing test](../experiments/twin_edge_copies_in_a_cubic_signed_colour_pin.py) uses small triples of disjoint permutations to check each map on both signed shuffles. Counts below partition the clauses on the false trial by a zero factor, a complementary pair, a source collision factor or a whole pigeon equation. At every row size the word found from the clauses alone loses zero clauses on the opposite pin and exactly one on this one.

| Pigeons | Colours | Printed names | Clauses | Two signed requests | Zero | Boolean | Collision | Pigeon |
| ---: | ---: | ---: | ---: | --- | ---: | ---: | ---: | ---: |
| 3 | 48 | 434 | 724 | 237 and 143 | 552 | 144 | 16 | 12 |
| 5 | 64 | 578 | 964 | −313 and −502 | 624 | 288 | 32 | 20 |
| 12 | 120 | 1,082 | 1,804 | 1,030 and −994 | 876 | 792 | 88 | 48 |
| 40 | 344 | 3,098 | 5,164 | −1,613 and −1,347 | 1,884 | 2,808 | 312 | 160 |

The two 48-colour experiments are different. The first table uses the existing irreducible examples. The second has a visible component in a pair projection. Only the growing argument proves linear proof degree, by existence of expanding input graphs. Both Python checks were rerun from a clean signed archive. During development a dummy offset needed the local index modulo three and the shift by two could disconnect the private projection. The displayed construction uses local dummy indices and the successor shift by one.
