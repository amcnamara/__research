# A cubic proof for odd components without odd labels

The [graphic choice reader](which-graphic-menu-differences-allow-an-actual-choice.md) can reject a public signed file even when every requested parity is zero. Its failed perfect matching now gives a formal binary polynomial calculus refutation of degree three with binary extensions. The proof uses the original printed clauses. The [writer](../experiments/compiling_a_tutte_barrier_from_signed_graphic_menus.py) receives no chart, graph, positions or menu names. The [verifier](../experiments/replay_a_printed_cubic_extension_trace.py) receives the file and the proof alone.

Use the numbered parser and local full quadratic border of [the public Hall compiler](compiling-the-failed-matching-from-the-numbered-clauses-alone.md), including its pad and gate convention. Run the graphic reader on the same ranked names. Suppose period removal, realization and the affine span test all succeed, and the resulting matching graph has no perfect matching. For the Edmonds–Gallai set $A$ defined below put $`m=|A|`$. The writer takes polynomial time with labelled graphic recognition. It introduces $`O(n^2+m^3)`$ gate names at product depth at most $`\lceil\log_2\max(1,m)\rceil`$, for $n$ primary bits. Both cost bounds include the change of coordinates from the recovered places. Other exits may return no proof.

## A barrier consisting entirely of places

Grant the construction and reconstruction in `3204d2685`, including [Cornuéjols on general factors](https://doi.org/10.1016/0095-8956(88)90068-8) and [Bixby and Wagner on labelled graphic recognition](https://doi.org/10.1287/moor.13.1.99). At the matching stage there is one vertex per residual place and one dummy per label requested with odd parity. Two places are adjacent if they share a label. A dummy is adjacent to all places offering its label. There are no other edges.

I checked Tutte–Berge barriers, factor-critical decompositions, binary matching refutations, and the [triangle packing use of matching components](triangle-packing-quotients.md). [Goemans, 18.438, Lecture 3, September 2009, Theorems 1 and 2(i)](https://math.mit.edu/~goemans/18438F09/lec3.pdf#page=2) gives exactly the needed vertex set. Use [Edmonds' maximum matching](https://doi.org/10.4153/CJM-1965-045-4) on $G$ and after each single deletion to find $D$, the vertices missed by some maximum matching. Take $`A=N(D)\setminus D`$. Writing $o$ for the number of odd components,

```math
o(G-A)=|A|+|V(G)|-2\nu(G)\gt |A|.
```

No dummy can be in $A$. Otherwise some neighbor $u$ is exposed in a maximum matching. The dummy must be matched to another neighbor $w$. Replace that matching edge by $uw$, available because both places offer the dummy's label. This exposes the dummy itself. Equivalently, in an arbitrary deficient cut one may restore deleted dummies successively. Their neighbors all lie in at most one remaining component, so each restoration loses at most one odd component while reducing the cut by one.

To each odd component $C$ assign a set of labels $`Q_C`$, the union of offers at its surviving places and labels of its dummies. A label present at a surviving vertex belongs to exactly one component, because all its vertices form a clique. Thus these sets are disjoint. Labels offered only at deleted places and having even request can be ignored.

If a surviving place belongs to $C$, it always chooses a label in $`Q_C`$. Every other surviving place always avoids the set. Write $d$ for the requested parity vector. Its parity on $`Q_C`$ is the parity of the number of dummies in $C$. Subtract the automatic contributions of surviving places. The remaining parity requested on $A$ is one, by oddness of $C$. Each deleted place can serve at most one such set. Pick the first $`m+1`$ odd components. This is the deficient family even if $d=0$.

## Pull the component equations back before merging any names

Let $`M_i`$ be the original syndrome menu at place $i$, and let $y$ be their required sum. During period removal, applying $`x\mapsto\min(x,x+p)`$ sets the leading coordinate of $p$ to zero by adding $p$ exactly when that coordinate of $x$ is one. Keep the composition $P$ of these linear maps and the forward images of every original menu entry. A singleton after this step still has its own original place. Choose $`a_i\in M_i`$ mapping to the reference entry used by the reader. A residual place has a reference unit vector $`v_i`$. Set it to zero for a collapsed place. The reader's incidence injection $R$ acts on the span of the projected differences. The image of an original entry $s$ at place $i$ and the required image are

```math
e_i(s)=v_i+R(P(s+a_i)),\qquad
d=\sum_i v_i+R\left(P\left(y+\sum_i a_i\right)\right).
```

Every $`e_i(s)`$ is a label unit vector, or zero on a collapsed place. The argument defining $d$ belongs to the span by hypothesis. For each $C$, summing the coordinates in $`Q_C`$ gives a linear functional on the incidence image. Pull it through $R$ and extend it linearly to the full projected space. Compose with $P$ to obtain $`\ell_C`$ on original syndromes. Let $`h_i`$ indicate surviving membership in $C$, zero on removed or collapsed places. Then the following constants and indicators work over the binary field.

```math
\begin{aligned}
b_{iC} &= \ell_C(a_i)+\sum_{u\in Q_C}(v_i)_u+h_i,\\[0pt]
f_{iC}(s) &= \ell_C(s)+b_{iC},\\[0pt]
\ell_C(y)+\sum_i b_{iC} &= \sum_{u\in Q_C} d_u+\sum_i h_i=1.
\end{aligned}
```

On removed places $`f_{iC}`$ indicates a choice in $`Q_C`$. It vanishes everywhere else, including all preimages of a collapsed entry. The [Lean calculation](../lean/TaggedTutteDemand.lean) checks the simultaneous change of constants and target from the component parity and the two surviving membership conditions. It takes the incidence equations as hypotheses.

The code solves for the row directly. With a distinct formal tag $`t_i`$ for each original place, give the transposed system one input $`(s,t_i)`$ per entry, prescribing the indicator above, and one input $`(y,\sum_i t_i)`$ prescribing one. The calculation proves consistency. Only the tag coefficients are used as constants. This process adds no tag variables to the proof. Repeated points of a menu having the same syndrome give the same prescription, even when a period has merged several syndromes. If $A$ were empty, every prescribed entry would map to zero, impossible if the tagged target is in their span. Membership follows because each projected period removed comes from an original within-place difference modulo earlier periods, so $`\ker P`$ lies in the original difference span. The span test therefore puts $`y+\sum_i a_i`$ in that original span.

## Formal cost on the signed clauses

The recovered local coordinates are linear forms in the primary bits. Their original syndrome columns are the slopes of the public affine tests. Apply $`\ell_C`$ to the columns for each place, add the tag constant, and use the [local border calculation](compiling-the-failed-matching-from-the-numbered-clauses-alone.md#the-local-cost-of-a-missing-incidence) before using any product. The sum over all places plus one is a combination of the original affine tests by the tagged target equation. At each place outside $A$ the full local list certifies a vanishing affine form. At the places of $A$ the same calculation gives zero for missing incidences and for each product of two different component indicators. The cap remains three. In particular the proof does not assume that the graphic recognition, maximum matching or an integer comparison is a proof rule.

At the $m$ selected places give each indicator a fresh output even for a constant or a singleton. Derive its value with the old fixed pads and XOR clauses. There are at most $n$ local coordinates, so the dense coordinate maps and the $`m(m+1)`$ outputs use $`O(n^2)`$ XOR gates. The [balanced counter](how-deep-binary-counters-must-be-on-the-signed-choice-pins.md) checks each prefix extension by cancelling the cubic terms of an intermediate equation before multiplying it again. Each split of $p$ and $q$ places uses $`(p+1)(q+1)`$ AND gates and $pq$ XOR gates per singleton or prefix, for $`2m+1`$ distinct sets. Summing over the balanced tree gives $`O(m^3)`$ gates. Each AND adds three clauses and each XOR four, with a Boolean axiom per name. The standalone verifier checks every monomial before cancellation with the printed sign convention. The cubic monomial space and the explicit sequence of pivot operations and coefficient products are polynomial in the enlarged file.

The scope differs from ordinary polynomial calculus. [Austrin and Risse, TheoretiCS, Section 6.3, page 38](https://theoretics.episciences.org/9848/pdf#page=38) distinguish odd order parity from the question for even order over the binary field. Their input has one variable per edge. Here the input is a signed menu file and the extension gates are charged. [The subsequent spectral expander comparison, version two, Theorem 1.1](https://arxiv.org/pdf/2506.07700v2#page=3) assumes odd order and a different characteristic. No result on ordinary proof size is used here.

## Actual files

The [tests](../experiments/check_signed_tutte_proofs_after_quotienting_choice_menus.py) force the same CMR graphic recognizer as [the original comparison](which-graphic-menu-differences-allow-an-actual-choice.md), using its documented revision and `CMR_GRAPHIC` setting. They pass only the numbered triples to `compile_tutte`, serialize the resulting proof as JSON, and call `verify` on the decoded proof. For each file the rooted compiler declines. Counts in the last column are expanded elementary operations on the two signs.

| Test | Original clauses | Added clauses | Component sizes | Removed places | XOR | AND | Depth | Operations |
|---|---:|---:|---|---:|---:|---:|---:|---:|
| Three hubs and five leaves | 11,858 | 1,006 | Five singles | 3 | 199 | 70 | 2 | 51,822 and 51,845 |
| Two periods and one collapsed place | 19,362 | 1,294 | Five singles | 3 | 271 | 70 | 2 | 104,749 and 104,763 |
| Four triangles with two hubs | 39,865 | 1,600 | Four triples | 2 | 385 | 20 | 1 | 301,299 and 301,272 |
| Four places with six odd labels | 617 | 891 | Six dummy singles | 4 | 108 | 153 | 2 | 4,491 and 4,492 |

The first three obstructions have zero odd label requests. On the first sign the image of the residual syndrome after shifting by the reference entries is 25,361. Adding the reference units gives zero. On the second sign the intermediate value is 24,848 and the demand is again zero. Keeping the intermediate value instead would change the matching graph. The period control augments two earlier places by translated copies of one offer and adds a square absorbing the two directions. It merges entries before the graph computation. At the proof stage all nine original places contribute to the target equations. The four chosen components need 24 locally vanishing indicators and 18 pair products.

Each neighboring positive file changes the required parities. Verified words on 3,015, 4,917, 10,095 and 160 names respectively extend to the corresponding new gates on both signs. Each old proof fails on that positive, as required. On 22,400 smaller direct menu tests with up to four places and three labels, the barrier test agreed with 9,378 feasible and 13,022 infeasible assignments of the target, including 8,844 failures with no place in the cut before imposing a span test.

This extends the binary proof writer to the nonrooted matching exit. It gives no new witness algorithm or class implication.
