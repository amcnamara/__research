# The degree of a false pin after the fixed prime-thirteen compiler

Take a proper ternary Boolean formula $F$ and its [fixed host](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md) at thirteen, with the signed Boolean printer. Add any pins on source bits. A printed pin sets the signed indicator for the chosen letter in any copy to true, or the indicator for the other Boolean letter to false. Suppose the restriction is inconsistent. For binary polynomial calculus with implicit multilinearization, let $d$ be its minimum refutation degree on the source and $D$ that on the print. Then

```math
                        d\le D\le\max(23,d).
```

This gives **exact equality above degree 23**, for every numbering, origin, disjunction order and literal gauge of the printer. On the [functional pigeonhole switches](how-many-public-monomials-survive-before-the-first-verified-pair.md#switches-that-survive-bounded-degree), one wrong pin can require degree linear in the number of pigeons on a uniquely satisfiable print. Even polynomial calculus resolution (PCR) requires exponential size in that parameter. Both results are independent of the quantum premise. They restrict certificates of unsuccessful choices. Finding a good choice is a separate task.

## The proof rules

Use truth bits. Each clause gives the product of its falsifying literal indicators as a zero equation. A pin gives the indicator of its opposite. Work over $`\mathbb F_2`$ with $`x^2=x`$. A proof uses inputs, zero, addition and multiplication by variables. Charge the maximum multilinear degree among all lines including used inputs and multiplication results. A refutation ends in $1$.

A substitution of constants, bits or complements for variables respects addition and multiplication and does not increase degree. If each used input maps to a line derivable at cap $D$, every proof through degree $D$ transports at that same cap. For multiplication, zero, one and a variable are immediate. When the multiplier maps to $`1+x`$, let $P$ and $Q$ be the images of the parent and result. Derive $xP$ and add $P$. Even if the parent is at the cap the intermediate degree fits since

```math
                        xP=P+Q.
```

The [Lean proof](../lean/BinaryPinSubstitution.lean) uses functions on the whole Boolean cube, with degree at most $D$ defined by the span of variable products of length at most $D$. This equals the multilinear filtration by expansion and uniqueness of multilinear representation. The [sparse substitution comparison](https://opengoat.com/c/pnp/s/d501dfbb361420f280d8f755e137bfe300115f2f0e26540fe9f70f30814c8800) uses the field of order three and assumes room for one more factor before multiplication. Our condition is on the result. No external formalization is imported.

## From every printed clause to the source

Select the origin at each reference site. In each copy of $x$ set the signed selections of the origin and the next letter to $`1+x`$ and $x$, all other selections to zero. Complement the prescribed value for a negative physical variable. Set the three signed pad literals false.

Let $`g_0,\ldots,g_{12}`$ be the selections in disjunction order. For $`0\le j\lt 10`$ the signed wire $`z_j`$ is true when the selected index exceeds $`j+1`$. Its truth table on the two possibilities is constant or one literal. This charges all ten private names per group. Every pad clause, padded pair exclusion and split disjunction clause now holds on the whole source cube.

After subtracting the origins, a forbidden tuple contributes the product of its three signed selections.

* The 63 reference rows per block accept zero. The 48 restrictions accept either Boolean value with the two reference letters. Linked copies read the same bit. Thus all forbidden products in these rows vanish, including when opposite polarities of a single bit occur together.
* In an activation row, adding the number of negative signs to the form gives the number of true literals. An inactive window accepts all possibilities. An active window excludes exactly the falsifying Boolean triple. Only its product survives and equals the source axiom.
* The printed pin maps to its source pin under either convention.

Projecting all lines proves the lower comparison.

## Deriving the source inside the print

Use the [reference census](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md#a-rigid-reference-with-unused-pairs) in this direction. All calculations remain in the physical bits. Multiplication by a signed literal is available as above.

1. Sum the forbidden corners with a given pad true to force it to zero at degree three. Multiply by a pair to remove the pad from its exclusion. In a group write $`P=\prod_{j=0}^{12}(1+g_j)`$. Multiply each split clause by the missing selection complements. At degree at most fifteen this gives

```math
    P(1+z_0),\qquad Pz_j(1+z_{j+1})\quad(0\le j\lt 9),\qquad Pz_9.
```

2. Multiply the first by $`1+z_1`$ and add the first middle equation. Continue to $`P(1+z_9)`$ and add the last equation, deriving $P$. In the expansion of $P$ each product of at least two selections follows from a pair exclusion. Add those products to obtain $`1+\sum_j g_j`$.
3. Fix a nonorigin selection on one reference. Every full assignment of its 23-site block containing that selection violates a reference row. Multiply the violated product by the remaining selections. This derives the full product at degree 23. Eliminate the other sites one at a time. For each product $R$ on the retained sites, add all thirteen products $`Rg_j`$ and $`R(1+\sum_j g_j)`$. This yields $R$ without increasing degree. End with the unwanted selection. The group sum forces the origin to one. The enumeration per block is a large absolute constant.
4. Substitute the two forced references into the restrictions to eliminate every letter outside the intersection of the windows. Write $X$ for the one selection of the Boolean copy. Its other surviving selection equals $`1+X`$. Replacing one factor of a triple by a known constant, bit or complement costs degree at most three in new lines. Multiply the linear equality by the other two factors and add.
5. A link from $X$ to $Y$ gives $`(1+X)Y`$. To compose with a link from $Y$ to $Z$, multiply the first by $Z$, the second by $`1+X`$ and add to derive $`(1+X)Z`$. The two directions around the cycle now give $`X+Y`$ by addition. This uses degree three regardless of length. Choose one copy per source bit. Replacing factors in active forbidden products and pins gives all source axioms in these representatives. Transport the source derivation by signed substitution.

This proves the upper comparison. The link part can use linearly many steps per cycle by propagating to and from a fixed representative. Expanding signed substitutions in ordinary polynomial calculus can increase size.

## The wrong switch

Take $h+1$ pigeons, $h$ holes and a degree-three left boundary expander as in [Mikša and Nordström, Theorem 5.8 and the following paragraph](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegreeJournal.pdf#page=38), also [Theorem 4.9 in the preprint](https://arxiv.org/pdf/1505.01358#page=20). For expansion $`(r,\delta)`$ they give degree strictly greater than $`\delta r/6`$ over any field. There are such graphs with $r$ linear in $h$ and constant positive $`\delta`$. PC and PCR size is then exponential in $h$. We grant these lower bounds and use their [multilinear convention](https://arxiv.org/pdf/1505.01358#page=6), translating the bit convention by complement where needed.

Use one cell of the switched construction. There are $`n=4(h+1)+4`$ source bits. Seven clauses force three bits to zero, the first of which pads each binary clause. Every edge bit implies the switch $s$. Pairs sharing a pigeon or hole are excluded. For each pigeon with choices $`a,b,c`$ give it its own $y$ and use

```math
 (\neg s\lor a\lor y),\quad(\neg y\lor b\lor c),\quad
 (\neg y\lor s),\quad(\neg y\lor\neg a).
```

The only genuine word has all bits zero. In the opposite trial $`s=1`$, substitute that constant, the three zeros and $`y=1+a`$. The first, third and fourth displayed polynomials vanish. The second becomes $`(1+a)(1+b)(1+c)`$. The pair products survive and the edge implications disappear. Thus any refutation projects to the graph formula without degree loss. Conversely at degree three the three zeros and the pin expose the unpadded binary equations. Adding $`(1+a)(1+y)`$ and $ay$ gives $`1+a+y`$. Substitute in the second polynomial by the triple rule. This derives the graph axioms, so for growing degree the two transfers together preserve the exact graph degree. If several cells are joined as in the earlier construction, the lower bound still follows by fixing all other cells and all joining bits to zero.

For one cell the [fixed host counts](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md#returning-to-numbered-clauses) give $`1081\binom n3+3`$ names and $`197519\binom n3+7`$ ternaries before the pin. Thus for $N$ printed variables the degree cost is $`\Omega(N^{1/3})`$. The zero source and its lift remain easy positive controls when the numbering tape is known. With only the signed clauses, the compiler's reader still recovers the Boolean instance up to the stated symmetries.

### Size through the signed variables

A degree bound plugged directly into a size estimate using the cubic variable count would lose the desired exponential comparison. Instead use [PCR with complementarity](https://arxiv.org/pdf/1505.01358#page=5), measuring occurrences of monomials with repetition. For each graph bit keep two distinct indeterminates for its two literal indicators. Send the two signs of every printed name to the corresponding pair in the composed projection, in the appropriate order, or to opposite constants. This is a homomorphism of rings with idempotent variables. No identification of a formal negative variable with a sum is needed in the map. A monomial maps to zero or one monomial, including when different printed names coincide after projection.

A printed complementarity equation maps to zero or a source complementarity equation. Each printed clause or pin maps to zero, a graph axiom, or a product of at most three factors containing an opposite pair. Indeed after constants and repetitions are removed, a consistent product is its own prescribed subcube and hence determined uniquely by its Boolean values. For an opposite pair multiply $`u+\bar u+1`$ by $u$ and simplify $`u^2=u`$. This derives $`u\bar u`$ at degree two. Multiply by the possible third factor. The cost per such input is bounded by an absolute constant. Images of additions and variable multiplications require at most the original steps, dropping zeros and copying when needed. Therefore a PCR proof of size $S$ gives a graph PCR proof of size $`O(S)`$.

An ordinary PC proof also gives a PCR proof with constant size overhead on these width-three inputs. Keep its polynomials and operations. Derive each expanded input from its PCR monomial by replacing formal opposite variables by complements using the linear axioms, one factor at a time. Each replacement uses only a bounded product of at most two other literals. Consequently both sizes are $`\exp(\Omega(N^{1/3}))`$ on the wrong trials.

## Checks and scope

The [streaming check](../experiments/check_binary_pin_degree_on_a_fixed_prime_thirteen_host.py) compares the complete signed multiset and the origin word against `formula_with_offsets` on 197,526 and 790,083 clauses. Its larger case preserves names, gauges, private order and all rows while streaming table triples in a different order. The four-pigeon complete bipartite example checks the map only. No expanding graph is needed for this finite test.

* On 20 source bits all 225,171,667 rows pass on the true branch. The 1,368 copies of the switch give 660 positive and 708 negative physical pins for letter one.
* Of 535,800 signed wire images at the false pin, 440,912 are constants, 47,477 positive and 47,411 negative. The PCR step above is used on 116,776 split-disjunction products, 21,888 pair products and 21,896 table products. In PC the only nonzero images are the thirty graph pair exclusions and four pigeon clauses, once each.
* Run `python3 -B experiments/check_binary_pin_degree_on_a_fixed_prime_thirteen_host.py`. The signed archive at `0593c8b11` also ran `checking_the_public_switch_guards_after_affine_equations.py` and `check_a_fixed_prime_host_on_both_public_signs.py`. The latter repeated the reference census through the unique 23-letter word.
* At `f52453e43`, Lean 4.19 with `--trust=0 -DwarningAsError=true` checks `BinaryPinSubstitution.low` without axioms, `negStep` with `Quot.sound`, and `imageLow` and `transfer` with `propext` and `Quot.sound`. The axiom map, reverse construction, graph theorem and size argument are separate from these declarations.

The proof concerns binary clauses on the actual signed indicators. It does not charge a native proof on the thirteen-element field, a semantic public verifier, or an algorithm that detects a matching obstruction directly. In particular the [earlier communication bound](mixed-field-local-communication-on-functional-pigeonholes.md) restricts the sites in each cross-field message. An arbitrary dense change of field would require a separate justification.
