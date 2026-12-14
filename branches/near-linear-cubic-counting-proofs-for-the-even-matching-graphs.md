# Near-linear counting proofs on the even matching graphs

The [even twin graphs](why-an-even-matching-graph-can-require-exponential-binary-proofs.md) and their [cubic versions](cubic-matching-graphs-with-two-unmatched-vertices-in-characteristic-two.md) require linear degree and exponential size in ordinary binary polynomial calculus. On these same inputs, allowing fresh binary AND and XOR gates gives **near-linear size and logarithmic product depth**. Degree three suffices on the cubic family. The exact vertex equations force degree five on a growing subfamily of the twins.

## Input and cost

Take a simple graph $G$ on $N$ vertices of fixed maximum degree at most $`\Delta`$. Use one Boolean bit per edge and the exact violation equations from [Austrin and Risse, page 13](https://theoretics.episciences.org/9848/pdf#page=13). At degree $b$ the equation in separate complement variables is

```math
1+\sum_{i=1}^{b} x_i \prod_{j\ne i}\bar x_j=0.
```

Include the field and complement equations. The alternate input with complements already substituted has vertex polynomial

```math
I_b=1+\sum_{\substack{A\subseteq [b]\\[0pt]|A|\ \mathrm{odd}}}\prod_{i\in A}x_i.
```

Indeed a nonempty set occurs with multiplicity its size. Use formal dynamic polynomial calculus over $`\mathbb F_2`$, with linear combinations and multiplication by one variable. Charge all intermediate products before cancellation. A new name defines a signed two-input XOR or AND of earlier bits and has its own field equation. Count multiplicative depth from the original inputs, with XOR and signs free in this depth measure only.

**Claim.** If there is no perfect matching, a polynomial-time procedure outputs a refutation with the following bounds.

* The degree is at most $`\max(3,\Delta)`$ with explicit bars. With complements already substituted, replace $`\Delta`$ by the largest odd integer at most $`\Delta`$ or zero when there is none.
* The number of fresh names, the number of arithmetic proof lines and the number of monomial occurrences are all $`O_{\Delta}(N\log(N+2))`$. The proof uses $`O_{\Delta}(N\log^2(N+2))`$ bits with binary indices. Its multiplicative depth is $`O_{\Delta}(\log(N+2))`$.
* With at least three old edge bits the fresh definitions can instead use proper ternary clauses within the same asymptotic bounds. The original matching axioms stay intact.

On a positive graph the same maximum matching algorithm supplies a checked solution. Every list of these definitions extends it. The size bound measures the proof, with polynomial time allowed to find the matching or the barrier. No oracle, hypothesis on complexity classes or unpriced change of original coordinates is needed.

I compared counting proofs of the pigeonhole principle, symmetric coefficients, schoolbook addition in proof complexity and rearrangeable permutation networks. I grant the counting approach to pigeonholes in [Buss](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/php_PolyFrege/), the [earlier coefficient construction](how-deep-binary-counters-must-be-on-the-signed-choice-pins.md), and the [graphic barrier proof](a-cubic-proof-for-odd-components-without-odd-labels.md). The abstract of [Krapivin, Li and Shi, ePrint 2026/2758](https://opencryptology.org/2026/2758) reports quasi-linear Extended Frege proofs for arithmetic laws including associativity of schoolbook addition. I checked the abstract only and grant that comparison. Here the obligations are a literal binary polynomial calculus degree bound, a permutation of occurrences at variable word widths, and the full proof cost on the hard graphs. I make no priority claim.

## A vertex supplies its parity and all conflicts

First derive the collected indicator at cost bounded in terms of $`\Delta`$ per vertex. In each summand replace the barred factors one at a time. The difference at each replacement is $`\bar x_j+1+x_j`$ times the remaining factors, including $`x_i`$. Expand the multiplier and charge its individual monomials. This takes degree at most $b$ even if the collected leading terms cancel.

For each incident subset $A$, use a name $`m_A`$ for its product. Take $`m_\emptyset=1`$, singleton names equal to their edge bits, and strip the largest index to obtain a binary AND definition. For every odd set derive equality with the raw product by multiplying the shorter equality by the last bit and adding the definition. Only prefixes up to the largest odd size are needed for this step. The indicator now gives the linear row

```math
1+\sum_{|A|\ \mathrm{odd}}m_A=0.
```

At degree three we can always derive $`m_A m_B=m_{A\cup B}`$. First take $`B=\{j\}`$. Appending a larger index is the definition. If $j$ is the largest index of $A$, use the definition times $`1+x_j`$ and the field row of $`x_j`$ times the shorter name. For a smaller index, move its multiplication before the last factor by multiplying the defining row by $`x_j`$ and the shorter identity by the last bit. In the general case remove the last bit of $B$, multiply its defining equation by $`m_A`$, and use the shorter identity times the last bit followed by the singleton case.

Multiply the lifted row by the name of any pair and use these product identities. The resulting linear expression in subset names is exactly the pair name. To see the cancellations, replace each name by its squarefree monomial for the coefficient calculation. The indicator times the pair is the pair on the whole Boolean cube, since two selected edges violate the vertex condition. Squarefree monomials are independent as Boolean functions. All reductions used in the actual proof were the named product identities. Thus each pair vanishes, as does its direct edge product. Every larger named subset vanishes by successive definitions. The remaining linear row is the vertex parity $`1+\sum_i x_i=0`$. An isolated vertex gives one immediately.

For the optional ternary presentation, the four wrong assignments of an XOR gate sum to its equation. For the AND $`z=ab`$ take the long failure polynomial $`ab(1+z)`$ and the two short ones $`(1+a)z`$ and $`(1+b)z`$. Obtain each short polynomial by adding the clauses padded with both signs of a distinct spare edge bit. Add the first two polynomials to $a$ times the third. This gives $`z+ab`$ at degree three, with $a$ possibly a complemented bit. Repeated or constant operands are simplified with their field equations before naming. These gates cost four or five clauses apiece. With the field equation retained, the additional line costs over a native gate definition are six for XOR, nine for AND with positive first literal and ten for AND with negative first literal.

## Exchanging the inputs of two successive additions

In a word, add from low to high using a ripple adder. One column has bits $a$, $b$, incoming carry $p$, sum bit $s$ and outgoing carry $h$. Use signed two-input gates for all operations.

```math
s=a+b+p,\qquad h=d+(a+b)p,\qquad d=ab.
```

All polynomial identities here use characteristic two. Word additions and sizes in the counting argument are ordinary integers. Equality of two pairs of operand words implies equality of the sum words at cost linear in their length. Propagate the equality of the incoming carries, starting at zero. For products use $`xy+x'y'=(x+x')y+x'(y+y')`$ with the already derived input equalities. Commutative gates use the same names in either order.

Compare the low columns of $`(A+B)+C`$ and $`(A+C)+B`$. On the first side use $p$ and $q$ for inner and outer incoming carries, with $u$ and $v$ on the second. The required invariant is

```math
p+q=u+v,\qquad pq=uv.
```

The first row alone confuses zero and two carries. Add the outer input $c$ to $s$ with carry $q$, giving $`t=s+c+q`$ and $`k=sc+(s+c)q`$. Besides $d$ name $`e=ac`$ and $`f=bc`$. The two identities that avoid a quartic intermediate are

```math
hs=dp,\qquad hc=dc+(e+f)p.
```

For the first identity multiply the equation for $h$ by $s$ and use the equation for $s$ times $`d+(a+b)p`$. The extra terms are $`d(a+b)`$ and $`(a+b)^2p+(a+b)p^2`$. They vanish using the definition of $d$ times $`a+b`$ and field equations times single bits. For the second identity multiply the equation for $h$ by $c$ and use the definitions of $e$ and $f$ times $p$. Both derived rows have degree two. Now calculate

```math
\begin{aligned}
t &= a+b+c+p+q,\\[0pt]
h+k &= d+e+f+(a+b+c)(p+q)+pq,\\[0pt]
hk &= dc(p+q)+(d+e+f)pq .
\end{aligned}
```

For the last row add the equation for $k$ times $h$, the row for $`hs`$ times $`c+q`$, and the row for $`hc`$ times $q$. All products cost at most degree three, since $d$, $e$ and $f$ are single bits. In the other order $`eb=dc`$ follows from two defining equations times one bit each. The first incoming invariant can be multiplied by $`dc`$ and the second by $`d+e+f`$. Thus the output bits coincide and the two outgoing invariants hold. This proves exchange through any number of columns including truncation.

Use three exchanges, commutativity and one congruence of adders to pass through the following four word expressions at a common width.

```math
(A+B)+(C+D),\quad ((A+B)+C)+D,\quad
((A+C)+B)+D,\quad (A+C)+(B+D).
```

Each column takes a constant number of bounded-size lines. [The Lean check](../lean/ReorderingBinaryCountCarries.lean) verifies the Boolean invariant, induction over columns and a two-column counterexample to using parity alone. The symbolic degree calculation above and the polynomial checker supply the formal proof cost.

## Comparing two lists of the same bits

Count a power-of-two list by halving it recursively and adding the counts. A node of size $`2^j`$ gets $`j+1`$ bits, so even its largest possible count fits. Extending an adder of two $j$-bit children beyond these $`j+1`$ columns appends only zeros. At index $j$ both operands already have zero bits, and the outgoing carry is identically zero. Thus reusing a padded child at the parent width in the four-word exchange is valid at the gate level.

Given a permutation of $L$ slots, assign separate occurrence identifiers to equal bits and to all padded zeros. Use the pair recursion of [Beneš routing](https://homepages.inf.ed.ac.uk/rni/comp-arch/Networks/benes.html). Join the two occurrences in every adjacent pair of the source order and also of the destination order. The two perfect pairings give alternating even cycles, allowing double edges. Color the occurrences in two colors along the cycles. Every pair in either order contains one occurrence of each color.

In each of the two count trees prove equality with the sum of the counts of its two color subsequences, retaining their internal order. At a pair this is commutativity. At a larger node substitute the two child equalities and use the four-word exchange to collect like colors. At size $`2^j`$ the work per node is $`O(j+1)`$. Both orders give the same partition on identifiers, so the induction has two permutation problems on half as many inputs. The sum over one tree is linear in $L$ since $`\sum_{j\ge 1}(j+1)2^{-j}`$ converges. Recurse between the two orders for each color and add their equalities. This gives

```math
T(L)\le 2T(L/2)+O(L),\qquad T(L)=O(L\log(L+1))
```

where the final bound follows by summing over the levels. The cost includes every helper adder and every product used to compare carries. In particular there is no separate logarithmic surcharge for routing an entire long binary count through each switch.

Bit index $i$ of an arithmetic sum costs at most $i$ additional multiplicative depth above the initial leaf depth. Induct on the operations, using the same bound on an incoming carry at index $i$. The XOR of the two operands at the current bit and the incoming carry adds no AND layer. Both products for the outgoing carry use those same inputs and add at most one layer. Pair products used just to prove an identity can add one further layer. Recursive comparisons reuse bit equalities, with no arithmetic circuit on the truth values of the equalities.

## From a Tutte barrier to the last carry

Compute a maximum matching. If it is imperfect, take the vertices that can be left exposed by a maximum matching, detectable by deleting each vertex and comparing matching numbers. Their outside neighbor set $S$ is a barrier by [the Edmonds–Gallai decomposition, Theorem 2](https://math.mit.edu/~goemans/18438F09/lec3.pdf#page=2). Alternatively the compiler accepts any $S$ after directly checking the odd components of $`G-S`$. Choose exactly $`U=|S|+1`$ such components.

**One mark per component.** Sum the vertex parity rows inside the component. Internal edges cancel and the odd number of vertices leaves boundary parity one. An empty boundary ends the proof. Otherwise form a balanced parity tree on the boundary bits, padding with zeros to a power of two. Start with mark one at the root. For a node with mark $m$ and parity $r$, maintain $`mr=m`$. If the child parities are $a$ and $b$, define marks $`x=ma`$ and $`y=mb`$. The invariant and $`r=a+b`$ give $`x+y=m`$. From the definitions and field rows obtain $`xm=x`$, $`xa=x`$ and $`yb=y`$ at degree three. Multiply the sum equation by $x$ to get $`xy=0`$. This propagates the invariant to both children, and a marked leaf implies its edge. The mark at a padded zero is zero.

Going back up the tree, the binary count of leaf marks in a subtree has its mark as low bit and all higher bits zero. For a pair of such child words, adder congruence reduces their addition to the two low bits. Their carry vanishes by $`xy=0`$. The root count is one even when several original edges crossed the component boundary.

**One place per barrier vertex.** At any vertex of $S$ take the marks of the chosen boundaries incident there. For two such marks $u$ and $v$ on original edges $X$ and $Y$, we have $`uX=u`$, $`vY=v`$ and $`XY=0`$. Multiply the first relation by $Y$ and the last by $u$ to obtain $`uY=0`$, then obtain $`uv=0`$ by the second relation. Include one extra vacancy bit equal to one plus the parity of these marks. It conflicts with each mark by multiplying that linear equation by the mark. Now the whole block counts to one. Indeed parity sums on two disjoint halves have product zero by all the cross conflicts, so the same low-bit argument works recursively. A vertex with no such marks has just its constant one vacancy.

**Overflow.** Pad each block individually to a power of two. Within each list sort the blocks by decreasing padded size so their starts are multiples of their sizes and each occupies a complete subtree. Let $`L=2^j`$ be a power of two large enough for all the component blocks together, for all the place blocks together, and for the vacancies alone. The least such $L$ is $`O_{\Delta}(N)`$ because the total boundary uses each edge at most once. Pad by zeros to compare the following two lists.

* In the first $L$ slots put the component blocks, of known total $U$. In a further $L$ slots put the vacancies, of count $W$.
* Use $`2L`$ slots for the place blocks including their vacancies. Their total is $`U-1`$.

The known block counts combine by congruence with constant adders. Every actual mark and vacancy occurs exactly once on either side, so the permutation proof equates their $`j+2`$ low bits. It forces

```math
U+W\equiv U-1 \pmod{4L}.
```

Formally, use the root sum-bit equation, the known bit of $U$ and the already forced carry to derive the next bit of $W$. Starting with carry zero it must be one at every index, since the all-ones word solves this truncated addition and the next sum bit determines the summand bit uniquely. Use the carry equation and congruence with the forced constants to fix the next carry. The final bit of $W$ is the explicit zero used to extend the $`j+1`$-bit vacancy count. Its forced equality to one ends the proof.

All vertex work is constant for fixed $`\Delta`$. Combining raw parity equations and expanding balanced parity trees costs $`O_{\Delta}(N\log(N+2))`$ monomial occurrences, since each edge occurrence contributes boundedly per level. The downward mark tree adds logarithmic depth. The remaining count trees and comparisons cost at most the stated permutation bound, still at logarithmic product depth. Each reference, variable and line index needs $`O_{\Delta}(\log(N+2))`$ bits and each monomial has bounded length. This proves the claim.

## Necessary costs on the hard families

On the regular cubic inputs every old vertex polynomial has degree three in either presentation. A lower cap leaves only satisfiable old equations and total definitions. In the [four-permutation twin construction](why-an-even-matching-graph-can-require-exponential-binary-proofs.md#why-four-permutations-suffice) take the first permutation in each copy after deleting a hole. The single missed pigeon in each copy can use its second permutation edge to the same remaining hole if that image survived. Set all vertical bits to zero. Only those two copies of the hole have load two. With probability tending to one both have degree five. Indeed the second image survives except with probability $`1/h`$ on $h$ pigeons, and, given survival, the first two inverse images there are distinct. Each of the last two independent inverse images avoids the earlier ones except with probability $`O(1/h)`$. Intersect this event with the earlier high-probability lower bound conditions. Thus the axioms below degree five are simultaneously satisfiable, even with arbitrary total extension definitions. A low-degree combination of the original quintics cannot be taken for free, since the input rows used in a formal proof count toward degree.

On both hard families the linear ordinary degree lower bound requires $`\Omega(N)`$ ANDs at bounded extended degree by the [additive substitution bound](how-much-a-joint-affine-cover-costs-in-a-reused-binary-proof.md). For separate old bar variables, first substitute each by one plus its edge bit. This costs at most $`\Delta`$ to pass between the two vertex presentations and makes every new gate total on the old edge cube. If the product depth is $r$, substituting all gates directly gives old polynomials of degree at most $`2^r`$ per wire. At extended degree $D$ the simulation costs at most $`\max(\Delta,3,D)2^r`$ in degree. Multiply each simulated parent by the substituted multiplier one monomial at a time and reduce Boolean powers with explicit field multiples. New axioms reduce to zero. Hence $`r\ge\log_2 N-O(1)`$ at bounded $D$. The remaining gap for the number of products is a logarithmic factor. All these conclusions concern a proof system for matching.

## Reproduction and controls

Run the [control suite](../experiments/check_literal_tutte_counter_proofs_and_equal_degree_repairs.py) with Python and NetworkX. Pass `--out` and a new directory to retain the four JSONL proofs. Each header contains the vertex count, literal graph and cap. The [standalone reader](../experiments/read_a_binary_edge_count_proof.py) takes one file, numbers edges in lexicographic order, and checks the arithmetic steps without the barrier or a matching. It expands the collected vertex polynomials from the graph. Each sum references prior lines with monomial multipliers. The reader checks every parent product before cancellation, including repeated variables. The [arithmetic generator](../experiments/cubic_binary_counts_of_a_permuted_edge_list.py) also charges the successive variable multiplications and balanced binary sums. The [graph compiler](../experiments/proving_the_tutte_deficit_on_the_original_even_edge_bits.py) emits the fresh names in order. These executable files directly support graph degree through five. The four large controls use a supplied barrier checked by the compiler. The exhaustive small comparison obtains barriers by vertex deletion.

```sh
python3 -B experiments/check_literal_tutte_counter_proofs_and_equal_degree_repairs.py --out /tmp/edge-count-replay
python3 -B experiments/read_a_binary_edge_count_proof.py /tmp/edge-count-replay/cubic4.jsonl
"$HOME/.elan/bin/lean" +leanprover/lean4:v4.19.0 --trust=0 -DwarningAsError=true lean/ReorderingBinaryCountCarries.lean
```

The signed archive at `813cc85c8` gave the following results for the collected indicators and native gate equations. The line and occurrence totals count expanded operations, even when the file can reuse an earlier polynomial.

| Vertices | Edges | $`\lvert S\rvert`$ | $L$ | Degree | Product depth | AND | XOR | Lines | Occurrences |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 110 | 165 | 20 | 128 | 3 | 9 | 4,375 | 4,415 | 91,069 | 299,913 |
| 178 | 267 | 30 | 128 | 3 | 9 | 5,010 | 4,867 | 105,225 | 343,231 |
| 374 | 561 | 76 | 256 | 3 | 11 | 26,913 | 28,322 | 557,107 | 1,899,503 |
| 78 | 167 | 19 | 256 | 5 | 10 | 15,219 | 14,996 | 332,813 | 1,082,122 |

The two optional changes below were checked separately from serialization. The bar conversion includes one extra name, field row and complement equation per edge and replaces each collected input by its full derivation. The ternary conversion changes only the fresh definitions. Their additional line counts can be added.

| Vertices | Extra lines with bars | Extra occurrences with bars | Ternary clauses | Extra lines for ternaries | Native file bytes |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 110 | 2,970 | 11,605 | 39,535 | 66,286 | 1,243,975 |
| 178 | 4,806 | 18,779 | 44,518 | 74,805 | 1,449,149 |
| 374 | 10,098 | 39,457 | 247,853 | 414,418 | 8,133,232 |
| 78 | 13,426 | 63,197 | 136,079 | 227,486 | 4,694,201 |

In the last file, pigeon 18 takes the extra edge. Exactly vertices 26 and 65 violate their indicators, both of degree five. On all four files a spanning-tree assignment meets every vertex parity yet violates respectively 2, 2, 3 and 4 actual indicators. For a positive control leave the matching intact and switch two unused edges incident to the two exposed vertices, joining those vertices and joining their old neighbors. This preserves every degree. Adding the new edge between the exposed vertices completes the matching. All old vertex equations and all generated gate clauses hold on the extended positive words. Each frozen negative proof fails on the corresponding repaired graph.

All 1,099 labelled graphs on one through five vertices were classified, with 38 perfect matchings, 510 direct odd-component contradictions and 551 counted proofs. The column test verified 48 agreeing inputs and found 16 counterexamples to tracking parity alone. The suite also checked 69,904 four-word sums through four bits and the overflow test through six bits. A 32-slot random permutation used 50,292 formal lines at degree three and depth six. In Lean 4.19 the declarations `exchange`, `columns` and `parityAlone` have no axioms. The complete graph compilation and proof-size analysis remain mathematical arguments supplemented by executable checks.
