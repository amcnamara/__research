# When one more request restores an arbitrary formula

December 15, 2026 · Family 947 · FIND · `r1854`

This is a test of choosing one value from the **same public clauses** after seeing many independently verified witnesses. [The strip](programming-one-strip-of-disjoint-ternary-requests.md) is a proper signed three-literal formula. It already contains all the prescribed program positions. Its measured trits $Z,T$ are ordinary edge-colour choices, with a specific original literal for each value.

Fix a three-CNF $F$ with at most $H$ rows and $H$ variables, where $`H=2s^2`$. Use $H$ target trits and $L$ other trits with

```math
              L\ge 1,\qquad H\ge 2L(235(L-1)+1).
```

Padding to these dimensions is allowed. Take $`L=\Theta(\log H)`$ for a polynomial reader on all the tests below. The joint image is exactly

```math
 \{(Z,T):Z\ne 0,\ T\in\mathbb F_3^H\}
 \ \cup\ \{(0,T):T\in\{0,1\}^H,\ F(T)=1\}.
```

The following is a deterministic **exact search** result before the last request. A test can specify $j$ arbitrary original Boolean names and any list of affine equations on $Z,T$ over $`\mathbb F_3`$. Charge $r$ for the rank of the coefficient matrix **restricted to the columns of** $Z$. Whenever $`j+r\lt L`$, decide existence and recover a whole satisfying assignment if one exists, in time $`2^{O(j)}`$ times a polynomial in the input length. This includes all targets fixed, inconsistent observations, repeated rows, clauses encoding a false $F$ and both encodings of a trit one. One may ask polynomially many such questions adaptively. Count the whole conjunction in each question. No agreement between different returned words is presumed.

At $`j+r=L`$ there are questions equivalent to arbitrary SAT. In particular after $`L-1`$ zero requests even every fully specified $T$ still lifts, but the next zero requires $F(T)$. The raw-name and affine charges can be traded exactly in this example. [Polynomial measurements](routing-polynomial-questions-about-the-original-signed-word.md) include dense tests involving the private lifts. [The local obstruction](when-every-small-view-of-a-false-trial-still-extends.md) concerns what remains when all $L$ zeros have been requested.

## Why a modular sum

Directly putting a common switch in every original row would let a reader ask for that one raw switch. A tree computing the OR of all the switches would expose the same bit. Use local releases and the sum of many small nonnegative integers instead.

For an explicit graph take two copies of $`(\mathbb Z/s)^2`$. At each left site put a labelled edge to its right copy and one to each of the eight neighbours of the [Margulis graph, Construction 8.1 and Theorem 8.2](https://webusers.imj-prg.fr/~julien.marche/Ref_GL_GT/LinialHooryWigderson_expander_survey.pdf#page=65). These are the two shears adding twice the other coordinate, with and without a further unit increment in the changed coordinate, and their inverses. Count repetitions. The adjacency has off-diagonal blocks $`I+A`$, where $A$ is that eight-regular adjacency. Its second eigenvalue is at most $`\max(1+5\sqrt{2},7)\lt 8.2`$, using $`\lambda_{\min}(A)\ge-8`$ for the other sign. For $`s=1`$ check the two vertices directly. Applying the Laplacian to an indicator minus its mean gives

```math
        |\delta U|\ge (9-8.2)|U|(1-|U|/H)
                  \ge 0.4|U| \quad (|U|\le H/2).
```

The graph is connected, loopless and degree nine. A label $`y_e`$ modulo the odd integer $`M=2^b-1\gt 9H`$ contributes positively at its left end and negatively at its right. Use $`b=\lfloor\log_2(9H+1)\rfloor+1`$. Denote the local signed sum by $`\partial_i y`$.

At each site $i$ introduce Boolean pairs for $`X_i`$ and $`T_i`$, writing the latter as $`a_i+b_i`$. A trit is the ordinary sum of its pair. There is also a Boolean $`p_i`$. Pad $F$ with tautologies. Require

```math
 \begin{aligned}
   &(p_i\lor F_i(a)),\qquad(p_i\lor\neg b_i),\\[0pt]
   &X_i=0\ \Longrightarrow\quad
     \partial_i y\in\{p_i,p_i+1,\ldots,p_i+8\}\pmod M .
 \end{aligned}
```

If all releases $X$ vanish, the sum of the indicated integer representatives lies between zero and $`9H\lt M`$. Each labelled edge cancels in the modular sum. Thus every one of these representatives vanishes, so every $`p_i`$ vanishes. This gives a Boolean satisfying $T$. Conversely take all labels and all payments zero for such a $T$.

If some release is nonzero, choose it as a root, set all payments to one and require divergence one away from the root. Set non-tree labels to zero and process a spanning tree from leaves to root, choosing each parent label to solve the current vertex. The last equation is unnecessary. The same construction works inside any connected region with arbitrary fixed labels at its boundary, after subtracting their contributions.

## What is exposed

The [first implementation](../experiments/releasing_one_vertex_of_a_programmed_matching.py) at `483d99196` allows independent $X$. It uses $b$ bits for every label, allowing both zero and $M$ for zero. Bitwise complement negates the residue. Add the nine oriented words and $`M-p_i`$ in $`b+4`$ bits. Fold twice by adding the high part to the low $b$ bits. The first result is at most $`M+9`$ and the second at most $M$. Accept zero through eight and also $M$. Ripple carries, prefix comparisons, XOR and OR gates all have their full truth-table clauses. There are also three indicator literals per trit. The final check at each site is a disjunction of the two release digits and the computed acceptance bit. This is a circuit presentation of size $`O(H\log H)`$, clause width at most four, accepted by the strip matrix without any further split.

Now take $`2L`$ Boolean guards $`C_0,\ldots,C_{2L-1}`$. Identify the first release digit at $i$ with $`C_{i\bmod 2L}`$, using the first $`2L`$ sites as representatives. Force the second digit to zero with a unit row. This adds $`3H-4L`$ rows including both directions of each equality. Measure

```math
                  Z_\ell=C_{2\ell}+C_{2\ell+1}.
```

Each measurement is a single physical edge at a disabled rail between the first named bit and its complement in a positive complement row. Do the same for the target digits. This proves the claimed image, since a nonzero guard occurs at actual sites and any trit has a binary pair. Only the first $H$ matrix rows depend on $F$. On an unmarked input recover the signed matrix as in the strip construction, try possible $s$, read those rows and regenerate all other rows. The number of circuit variables strictly increases with $s$. The excess row count gives $L$. Verify every probe index and any requested reading. The entire program including the matrix encoding has polynomial length, even with each local gate represented by a separate row. The number of squares is $`O(H^2\log^2 H)`$.

For a direct, smaller proper CNF of the arithmetic circuit, remove tautological rows, split a row of width four with a private Boolean and pad short rows with every sign choice on fresh names. This optional print is used for gate checks. The theorem on arbitrary raw names refers to the strip print.

## Preserving an arbitrary raw request

Use [the restricted lift](../experiments/lifting_arbitrary_partial_words_on_a_programmed_strip.py) at `c4891379e`. Names internal to a pin pad are free once that pin holds. Each of the other names belongs to one edge of the physical graph. On a touched edge try its nine Boolean names against the thirteen private clauses, the raw requests and each of the three possible selected options. Keep a list of permitted colours and a private witness for each. The external clauses use only the selected-option indicators.

Mark the vertical Boolean bit of the touched piece if it has one. For a piece of the middle run mark also all the enabled bits of that row. Take the union. This marks at most $`5j`$ matrix bits, counting complements by their originals. **Any** completion of those marked bits satisfying the matrix has the same feasibility under the raw requests. Indeed take a lift that succeeds and keep the boundary flags along each touched middle row. The enabled values are unchanged. A disabled entry has exactly the same flag transitions at either value of its vertical bit. Keep all touched internal paths and rechoose the others, including splits and merges. Their vertical values agree with the new vector. The fixed ends separate all the other pieces. Equivalently run the nine-state cyclic closure with the colour lists enforced at their actual columns, then fill the private witnesses. Thus enumerating assignments on the marked bits needs only **one** compatible matrix witness per assignment. Restore the shuffled names and signs and check every clause.

An important second count is that at most $`2j`$ **different guards** are read by these markings. An enabled row names at most one guard, including the two sides of an alias and every gate for a release indicator. Arithmetic windows use the release only at their final disjunction. One other guard can be read by the vertical rail. These counts include the case of reading the option for a measured sum itself.

## An earlier completion algorithm

Here are the details for one marking. The implementation combines [the digit search](../experiments/answering_small_public_views_of_the_matching_program.py) at `07fe21dc7` and [the paired reader](../experiments/keeping_one_unseen_release_in_the_ternary_strip.py) at `4628dd86c`.

1. Remove from the arithmetic graph the owners of marked names. A payment, trit digit, trit indicator or gate of a window has one owner. An edge digit has two. The forced constant has none. At most $`10j`$ vertices are removed. Keep the largest remaining component $G$ and write $S$ for its complement, including the removed vertices. All the smaller components have size at most $`H/2`$. Summing expansion and bounding their total boundary by $`9\cdot10j`$ gives $`|S|\le235j`$. Every guard occurs in $G$ by the size assumption.
2. It suffices to seek a nonzero guard. If an answer uses all zeros, freeze the directly marked guards and keep all targets, payments and labels. There are more than $`2r`$ free guards. The columns of their effects on a basis of the restricted equations have a nonempty zero-sum subset in $`\mathbb F_3^r`$. Indeed the product of one minus the square of each of the $r$ linear forms on Boolean subset indicators has degree at most $`2r`$. Its alternating sum on the Boolean cube vanishes by pairing on an omitted coordinate. It cannot be supported at the empty subset alone. Turn on the resulting guards. This can only relax windows, and it leaves every marked bit and every affine answer intact. Use the restricted lift above. This argument is existential and the search below does not enumerate subsets of all the guards.
3. Enumerate the two release digits and the payment at each vertex of $S$, and both target digits there and at every index used by its formula rows. There are $`O(j)`$ such bits. Check the short rows, marked digits and indicators, alias consistency and the forced zero second release digits. In particular do not allow a trit one encoded in the wrong order to stand for a guard.
4. Complete the guards and targets with the affine answers and some nonzero guard. For every partially fixed guard pair enumerate its missing member. That costs $`2^{O(j)}`$ even if $L$ is large. The remaining unrestricted pairs give arbitrary trits. Solve the linear system over $`\mathbb F_3`$ including all fixed trits. If a particular solution has all $Z$ zero, try fixing each free coordinate in turn to one. A nonzero homogeneous projection would realize one on some such coordinate by scaling. Decode the pairs, preserving the chosen digits. If no nonzero solution exists here, discard this enumerated case. The zero-sum argument was made **before** enumerating unmarked digits.
5. Solve the windows at $S$, keeping every incident label including its actual digit encoding. The digit search scans bit positions from low to high. At most constantly many words per site and a constant number of carries per adder cross a cut. The folds add only a bounded number of high-to-low connections, since the first high part has four bits and the second one. The final comparisons are prefix gates with a constant number of extra wires. Retain earlier names still needed in a clause, try both values of the next name and merge identical frontiers, or memoize unsuccessful frontiers. Frontier size is $`O(j)`$ bits. This solves arbitrary markings in time $`2^{O(j)}`$ times a polynomial and recovers actual digits.
6. Set all payments in $G$ to one. A nonzero guard has a copy in $G$. Use it as the tree root, keeping the chosen boundary labels. Evaluate all gates and lift. All constraints at $S$ were tested. These are the only places independent of the root where a marked name could fail.

For independent releases $X$ the corresponding test uses the rank $r$ on their columns. If $`r+235j\lt H`$, after step 3 a nonzero release in $G$ can always be obtained from a consistent system by a homogeneous variation supported in $G$. No alias or zero-sum argument is needed. If the rank exhausts $G$, the optional complete search charges $`2^{O(r+j)}`$ by including every vertex in the digit search. It is not used as a polynomial continuation at unbounded rank.

## Where selection is left

For any split $`j+r=L`$ use $j$ **single raw rare literals** demanding zeros on different measured $Z$ positions, and $r$ equations setting the other positions to zero. Existence is equivalent to SAT on $F$. If $F$ is satisfiable then every linear image of the trits of full row rank at most $L$ is full. In fact a fibre fixing all $Z$ to zero needs at least $L$ independent equations, and with exactly $L$ this leaves all of $T$ unrestricted. Even for a false $F$, all lower-rank images are full. This difference concerns joint compatibility.

Consider a total polynomial rule that, given all $Z$ zero, a Boolean target prefix and the original clauses, must choose the right **next bit whenever exactly one value extends**. It may answer either bit if both or neither extend. On any three-CNF form this one program and call the rule at most $H$ times, retaining all choices. On a satisfiable input, induction preserves a witness. On a false input every final Boolean string fails the original verification. Invalid replies or failure of the specified polynomial clock may reject. Thus such a rule even on this family gives deterministic polynomial SAT. The converse uses ordinary SAT tests. This needs no uniqueness of witnesses behind a value. If a rule can loop at a dead prefix and has no uniform polynomial bound applicable to this use, the reduction has not established a decider.

The implication remains true if the rule calls the earlier search polynomially often within its stated budget, since those calls have a uniform implementation. For rows of width at most two the residual problem does have a total solver, by checking each specified target, adding binary units and solving the implications. The code otherwise returns `None` at an unsupported step. The unrestricted choice is open.

[Ham and Jackson, Theorem 17](https://arxiv.org/pdf/1611.00886#page=10) concerns robust satisfaction under bounded local conditions. Here even a false source has a total earlier reader, and the prescribed last zero is essential. I also grant the separate [signed public hash](which-word-survives-the-mixed-public-hash.md) and [nearby right-side](solving-every-nearby-right-side-of-a-signed-hash.md) tests. The present construction prices conjunctions on one fixed strip and does not infer agreement between queries from those results.

## Reproduction and sizes

* [Circuit tests](../experiments/checking_the_same_ternary_list_before_and_after_the_last_release.py) checked 960 gate inputs and 60 single-release repairs. At $`H=2`$ with one satisfying target there are 73 of 81 trit vectors and every one of 780 independent pairs of projective directions has all nine answers. The signed direct circuit prints reach 255,319 clauses. The sparse matrix at $`H=72`$ has 117,506 rails and 304,635 rows. Its expanded base would have 601,360,255,800,900 clauses. I did **not** materialize that strip.
* [Raw assignments](../experiments/checking_partial_words_on_a_signed_matching_program.py) were checked on actual 80,472-clause strips under both signs, including eleven successful cases requiring a different lift from the default. [The independent-release tests](../experiments/checking_true_views_of_the_same_ternary_history.py) include 480 affine cases, 108 fixed targets and a 519-name digit scan with frontier 39.
* [The paired tests](../experiments/checking_the_last_pair_of_hidden_release_bits.py) checked 6,561 comparisons with exhaustive truth, 2,896 zero-sum tests, fourteen boundary cases, all fifteen ways of freezing two among six guards and both signed proper circuit prints of size 54,556. The small dimensions test particular calls, even when below the sufficient size bound. Regeneration of the sparse matrix, arithmetic and unmarked strip acquisition were checked separately. Their uniform composition above is a mathematical argument.
