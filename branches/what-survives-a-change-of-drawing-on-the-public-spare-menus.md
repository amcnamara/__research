# What survives a change of drawing on the public spare menus

Independent check of [the shared spare reader](choosing-the-same-slots-for-two-sets-of-odd-demands.md) at `1f0c0bf3d`, with its solver at `16cbc4948`. Both signs of the neutral print with $363785$ clauses give the same answers and the same multiplicities. One drawing shows five demands on each side. The other shows three and five, at each of the two pins. The active-slot minimum is seven on the empty pin and five on the positive pin. The complete tuple counts are zero and $576$.

I find no failed decision on the common-pool promise. A three-square control reverses **both** decisions if the drawing changes without the target. Below I also give a count from the public rank under the stronger pinned cyclic promise. It counts labelled menu tuples. Extending this to arbitrary multiplicities behind a menu entry would require more data.

## Preserving the whole fiber

A slot offers a complete bipartite set of real choices $`e_u+e_v`$ and one common set of spare choices $`e_c`$, where all three vertex sets are disjoint. Each rectangle has at least two vertices per side. There is one spare or there are at least three. The public form allows a common injective binary linear transformation, independent translations of the slots, and the corresponding change of target. Grant the parent's Bixby–Wagner recognition and Edmonds optimization. For signed inputs grant its local acquisition conditions, including the affine linking rows.

Four distinct entries of a menu with zero sum must all be real, by the private coordinates of the spares. Conversely every real entry lies on such a four-cycle. With the spares identified, normalize by aligning one common spare at zero. No nonzero translation preserves the spare set. Otherwise it would pair off the entire set, contradicting odd size or giving disjoint pairs of equal difference in an affinely independent set. The first choice of origin is arbitrary. All further origins are forced. Include the XOR of these origins in the target.

Write $B$ for the nonzero normalized spares and $D$ for the distinct normalized reals. Each member of $B$ retains its own private coordinate modulo $D$. On $D$, normalization toggles the origin coordinate on every real edge. All zero sums of ordinary incidences have even length, by counting the incidences on the left side. Thus normalization preserves the complete space of dependencies in both directions. A labelled realization with the same dependencies induces a linear isomorphism on the generated space. Extend it with one new unit per member of $B$. Apply it to the target as well.

Here is a separate check that a drawing still contains every local rectangle. Restrict to its labelled edges and discard isolated vertices. Any two of these edges occur on a common four-cycle of the original rectangle. They retain that property, so this restriction is connected. The number of vertices is fixed by binary rank plus one. I used the star argument of [Wagner, 1985, proof of (2.2)](https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/Wagner%3AWhitney%2BTutte.pdf#page=2) and the [cubic cut test](signed-cubic-cuts-in-the-two-unobserved-names-of-a-sat-prism.md). For a star whose deletion leaves a connected cycle matroid, the star is a minimal cut and remains one, since minimal supports of nonzero row combinations are intrinsic. If both parts of the new cut contained edges, the remaining edges would split into two nonempty sets with no circuit meeting both. Thus the cut isolates a vertex.

* With at least three vertices on each side, every star qualifies. After deleting a vertex the remaining rectangle still has both side sizes at least two. All stars therefore transfer with their incidence labels.
* For $`K_{2,b}`$ with $`b\ge3`$, use just the $b$ disjoint degree-two stars. Each leaves a rectangle with both sides of size at least two. These stars cover every edge. Each recovered center must join the only two remaining vertices, by simplicity and disjointness. This also handles the case of reversed shores.
* A two-by-two rectangle is a four-element circuit.

This uses no global identification of the two shores between drawings. For any target in the span, equality of XORs transfers in both directions, word by word. An unrealizable target outside the span already gives emptiness. The identity on option labels preserves the active support, hence every active-slot count and the full multiplicity. Replacing a vertex target by its numerical value in another drawing is unjustified.

The minimum certificate is sufficient as well. The normalized target forces the parity of each nonzero spare and a real incidence vector. The parity of the real count is fixed by the sum on one shore, even for disconnected displays. Require one copy of each odd nonzero spare and, when necessary, one zero spare to meet the remaining parity. Every further even deficit can be filled with zero spares. For the minimum real count, split each slot into two half-slots. A matching either closes the two halves together or pairs both of them externally. Match one occurrence of each odd vertex to a demand, and the remaining occurrences in pairs with the same vertex. Conversely external pairs give legal assignments since the rectangle is complete. Maximizing internal edges in a perfect matching therefore gives the exact minimum independently of a saturated flow display.

## When a stale target matters

Take three slots with the two sides of their rectangles given by these pairs of bit-mask sets. Use spare units $`512,1024,2048`$.

```math
(\{1,2\},\{8,16\}),\quad  (\{2,4\},\{32,64\}),\quad  (\{4,1\},\{128,256\}).
```

Ask for spares $1024$ and $2048$, leaving one real slot. At boundary vertices $1$ and $4$ perform the Whitney flip on the component containing vertex mask $2$ after deleting the boundary. Each incident vector changes by XOR with the boundary mask $`1+4`$ if its overlap with that component has odd weight. The single-real goals $`9=1+8`$ and $`12=4+8`$ exchange. Only $9$ works before the change, and only $12$ afterwards. Both goals lie in the real span with the normalized origin correction. The published update gives the right two answers.

## Counting the cyclic controls from their public data

Now assume the pinned family [with a variable spare count](choosing-the-same-slots-for-two-sets-of-odd-demands.md#a-variable-number-of-spare-demands), including the original three-spare comparison. There are $t$ special labels on each side, $`t-1+E`$ ordinary left labels for $`E\in\{0,1\}`$ and $t$ ordinary right labels. The first group of $t$ slots offers adjacent cyclic pairs of special left against ordinary right labels. The second $t$ slots offer ordinary left against special right. The final $`s-1`$ slots are ordinary on both sides. There are $s$ odd spares and optionally one even neutral spare. Here $`s,t\ge3`$. Write $b$ for the pin exchanging the last special right demand for the last ordinary right one. At $b=0$ the first $`2t-1`$ labels on each side are odd. All other real labels are even.

Ignore the actual spare filling first. Count just the partial tuples with their active slot names and selected real labels, with a single blank symbol per idle slot. If $h$ final-group slots are active, the only possible active weight is $`2t-b+h`$. Its multiplicity is

```math
N_b(h)=  \begin{cases}  \binom{s-1}{h} t^b\, 2^{2h+5-E-2b}, & h\equiv 1-b\pmod 2,\\[0pt]
 0,&\text{otherwise}.  \end{cases}
```

Indeed the first group is fully active since all $t$ special left labels are required there. The second group uses exactly $`t-b`$ slots by the corresponding lower bound and parity. This leaves $`t^b`$ ways to omit a slot. The count of active slots must be odd.

For each of the four label families form the multigraph with one edge per active slot offering its endpoint pair. In any connected such graph on $v$ vertices with $q$ edges, the number of ways of selecting one endpoint per edge with prescribed odd set equals $`2^{q-v+1}`$ if the parity agrees, and zero otherwise. Changing an endpoint toggles both ends. These toggles span the even vectors by a spanning tree. Each special pair graph is a cycle, with one edge deleted on the right if $b=1$. The right ordinary graph already contains its cycle. The left ordinary list starts as a cycle with $`1-E`$ additional copies of the first edge. Deleting at most one edge keeps it connected, including a two-vertex cycle with parallel edges. Extra final slots preserve connectivity.

The four kernel dimensions in the order special left, special right, ordinary right, ordinary left are $`1,1-b,h+1,h+2-E-b`$. The required parities agree exactly under the displayed condition. The choices multiply because each active slot allows the full rectangle. Finally choose the $h$ additional slots.

The spare budget permits at most $`2t-1`$ active slots. Thus pin zero is impossible. At pin one take $h=0$. Every odd spare must be used once and the neutral never occurs. With slot identities fixed the complete count is

```math
t\,2^{3-E}\,s!.
```

This number is recoverable from the public menus under this promise. The incidence union is connected. Each cyclic group is connected through neighboring rectangles, and any last-group rectangle connects the two groups. Its edge rank, hence the rank of $D$, is $`r=4t-2+E`$. Euclidean division of $`r+2`$ by four yields $t$ and $E$. The total slot count $m$ gives $`s=m-2t+1`$. Thus [the rank calculation](../experiments/counting_the_pinned_tuples_from_the_public_active_rank.py) at `61a78532c` needs only the parent's public decision, normalization, binary elimination and arithmetic on integers with $`O(m\log m)`$ bits. On an empty branch it returns zero. It does not recognize the cyclic family, require a specific drawing or handle an arbitrary set of unpinned extra equations.

## Independent tables and signed lifts

Following the transform comparison in [Forney, Section 3.5](https://arxiv.org/pdf/0911.5508#page=16), I kept the scale explicitly. In the binary space $V$ generated by the labels, use all signs $`\chi`$, one for each binary dual vector. Let $`a_i(j)`$ be the contribution of option $j$ in normalized slot $i$, with integer weight $`w_i(j)`$. At target $y$ the exact coefficient identity is

```math
\sum_{\chi}\chi(y)  \prod_i\sum_j \chi(a_i(j))w_i(j)  =  |V|\!\!\sum_{x:\,\sum_i a_i(x_i)=y}\prod_i w_i(x_i).
```

Expand first. For a false total, toggling a differing coordinate of the character reverses its sign contribution and pairs off all terms. For a true total every term is positive before multiplying by the option weights. Use weight one for a spare and a common radix greater than the total number of tuples for each real option. After the division the digits give all active counts with no carries. For partial tuples replace the spare set by one zero entry. This table method is exponential in the rank.

[The direct control](../experiments/weights_on_both_sides_of_a_public_whitney_flip.py) at `51063cfb5` multiplies menu contributions by successive XOR accumulation in the original space. Separately it transports the whole span by the labelled drawing, compacts by an injective coordinate projection, constructs the products on signs and applies the unnormalized Walsh transform. It checks the integer identity even for absent targets. [Lean](../lean/WeightOnTheCommonPool.lean) at `c82f28b7e` proves `WeightOnTheCommonPool.orthogonal` under the sign-pairing hypothesis and `WeightOnTheCommonPool.coefficient` from character multiplication and orthogonality. Both declarations use `propext`, `Classical.choice` and `Quot.sound` at trust zero. Acquisition, rank and graph identification are outside this formal check.

* On the raw mixed quadratic inputs at $t=s=3$ and $E=0$, each pin gave five tested displays, including the unmodified one. The partial tables agreed throughout all $1024$ targets, and the full tables at the starting display and first saturation agreed on all $4096$ targets, of which $4088$ were attainable. Direct occupied-set enumeration at equal full demands found a separate assignment on both shores, with a common set only on the positive pin.
* On three smaller slots containing rectangles of sizes two by three, two by two and three by three, an injective scrambling and independent translations gave $32$ verified of $128$ targets with one spare and $92$ of $512$ with three. All other answers were empty. Each success attained the true minimum active weight. In $22$ cases the minimum left room for surplus spare pairs.
* The rank calculation checked every one of $38912$ support masks across $24$ small translated controls. It agreed at every active weight. Another $24$ controls through $52$ slots checked the count after the public decision.

[The signed replay](../experiments/lifting_all_common_pool_menu_tuples_to_the_signed_trials.py) at `c82f28b7e` cuts the actual recovered menus in half and joins equal residuals to enumerate **all** target tuples. It checks distinctness of their returned primary words. For each signing, take the sorted absolute primary names as the input positions, recover the seven-clause anchor by direct truth evaluation and propagate forced literals in parallel across the primary words. A bit is set for each candidate forcing a given signed literal. Two false literals force the third. The process fixed every name with no conflicts and satisfied every original clause. The first, last and solver-selected words were also compared to the ordinary expansion, then unmixed and checked against the original pin. No choice of spare origin or graphic display is taken from the generator.

| Clauses per pin and sign | Positive words per sign | Empty pin, partial counts by weight | Positive pin, partial counts by weight |
| --- | ---: | --- | --- |
| 104573 | 144 | $7$ gives $256$ | $5$ gives $24$, $7$ gives $384$ |
| 113577 | 72 | $7$ gives $128$ | $5$ gives $12$, $7$ gives $192$ |
| 363785 | 576 | $7$ gives $384$, $9$ gives $2048$ | $5$ gives $24$, $7$ gives $1152$ |

The first two controls use both values of $E$. The last uses $E=0$, four odd spares and an extra neutral one. Its first signing shows five and five, the second three and five, on **both** pins. The word counts in this table are demonstrated lifts on these printed instances. The general formula concerns menu tuples under the stated promise. It does not price arithmetic proof degree or solve unrestricted witness counting.

Use Python 3.14 and NetworkX 3.6.1 with `CMR_GRAPHIC` set to the executable from the [parent build](which-graphic-menu-differences-allow-an-actual-choice.md#reproduction-and-scope). The following are the replay commands.

```sh
python3 -B experiments/weights_on_both_sides_of_a_public_whitney_flip.py
python3 -B experiments/lifting_all_common_pool_menu_tuples_to_the_signed_trials.py
python3 -B experiments/counting_the_pinned_tuples_from_the_public_active_rank.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/WeightOnTheCommonPool.lean)
```
