# One public selector before completing the multiplication table

**A small space of polynomials can single out an assignment even when no polynomial cap suffices for the full table.** For a fixed degree the procedure below is deterministic on both outcomes. It returns all assignments that evaluate some member of the computed space to one. This is a sufficient condition for producing the first public pair. The condition can fail on a satisfiable input. The proof also gives a sharp one-degree comparison between left and right eigenvectors.

This is a family 947 test on the [public two-promise print](verifying-a-public-pair-without-a-supplied-lift.md). Only the signed source and the prescribed construction are needed. Count every rejection as a failed attempt and require both addresses to pass the physical verifier. No general production probability follows.

## Stop before the full border

Use the Boolean polynomial ring over $`\mathbb F_2`$, reducing squares. Let $`P_j`$ denote the space through degree $j$. In $`P_D`$ start with the input rows and close their span $`R_D`$ under $`r\mapsto x_i r`$ for every $`r\in R_D\cap P_{D-1}`$. Take $D$ at least the maximum input degree. This restriction matters for the sharp example. In a degree-ordered elimination the low pivots span exactly the required intersection. Process each new low pivot just once. For the next step any sound larger relation space with this closure property also works.

Write $`V=P_D/R_D`$, and $U$ for the image of $`P_{D-1}`$. The maps $`A_i:U\to V`$ given by variable multiplication are well defined by closure. Compute

```math
W_0=U,\qquad W_{a+1}=\{w\in U:\ A_i w\in W_a\text{ for all }i\},\qquad W=\bigcap_a W_a.
```

This is the [first Wong sequence in Ivanyos, Karpinski, Qiao and Santha, Propositions 5 and 6](https://arxiv.org/pdf/1307.6429#page=6) for the inclusion and the span of the multiplication maps. The decreasing sequence gives the largest simultaneously invariant subspace of $U$. The [implementation](../experiments/closed_public_products_below_the_last_degree.py) extends each map by zero on the remaining basis and propagates the annihilator of $U$ by transposed actions. The common kernel after $a$ rounds is $`W_a`$ by the displayed recurrence.

Grant [Mourrain and Trébuchet, Theorem 3.9](https://arxiv.org/pdf/0812.0067#page=9) for a complete border connected to one and the [previous surviving-monomial algorithm](how-many-public-monomials-survive-before-the-first-verified-pair.md). Here $1$ need not belong to $W$, the operators on $W$ can fail to commute, and the whole border can exceed the cap. A genuine assignment $z$ induces an evaluation $`e_z`$ on $V$. If its restriction to $W$ is nonzero, this restriction satisfies

```math
e_z A_i = z_i e_z\qquad\text{on }W.
```

Branch on the two possible eigenvalues for each coordinate, keeping precisely prefixes with a nonzero common **left** eigenvector. Distinct prefixes give independent vectors by the earlier separating-product argument. To isolate one chosen vector, for each competitor multiply by an operator or its complement fixing the chosen one and killing that competitor. Commutation is unnecessary on simultaneous eigenvectors. Hence there are at most $`\dim W`$ live prefixes at any length. Test each complete word against all equations. This retains every visible truth, meaning one with $`e_z|_W\ne 0`$. Empty $W$ need not mean impossibility. With no equations and $`D\le n`$ every nonzero degree below $D$ can be raised to degree $D$ by multiplying variables missing from one highest monomial.

The initial dimension is at most $`\sum_{a=0}^D\binom na`$. All row closures and all eigenspace systems have polynomial cost for fixed $D$, including when nothing verifies. One may instead take the largest quotient of $W$ on which the operators are commuting idempotents, by killing the images of commutators and idempotence defects and closing under the actions. Every simultaneous left eigenvector factors through this quotient. Validation remains necessary.

## Why one extra degree suffices

Map $W$ by $q$ to $`P_{D+1}/R_{D+1}`$ via representatives, using the specified closure from the same equations. Every old relation still holds. The kernel respects every $`A_i`$, since a killed prior representative can be multiplied by a variable in the larger closure. For $w$ of prior degree and $`u_i`$ a prior representative of $`A_i w`$, one has $`x_i w+u_i\in R_D`$. Multiply this row by $`x_j`$ at the next degree. This gives

```math
q A_j A_i w=[x_j x_i w]=q A_i A_j w,\qquad q A_i^2 w=q A_i w.
```

For a visible truth $z$, start with $`e_z(w)=1`$. Use $`B_i=A_i`$ when $`z_i=1`$ and $`B_i=I+A_i`$ otherwise. The product of these selected operators preserves the evaluation and is fixed modulo $q$ by every selected operator. Its image is nonzero and is a simultaneous **right** eigenvector with label $z$ in the next stable space. Indeed $qW$ is invariant there by the same product identities. [OneMoreDegree.project_fixed](../lean/OneMoreDegreeOfPublicBooleanProducts.lean) checks the product argument for a map $q$ with the stated hypotheses, under Lean 4.19 at trust zero with no axioms. The polynomial identities and the algorithm are mathematical arguments.

For sharpness take five variables indexed from zero. Put $`p=x_0+x_3`$ and $`r=x_2+x_4`$. Impose the two rows of identities

```math
(x_i p)_{i=0}^4=(p,r,0,0,0),\qquad (x_i r)_{i=0}^4=(0,r,r,0,0).
```

The [direct control](../experiments/checking_left_and_right_actions_before_monomial_completion.py) gives nine points. At degree two the stable space has basis $p,r$. Its only left label is mask 1, a genuine point. The only right label is mask 6 and fails the equations. Even allowing multiplication of top rows by individual variables whenever the multilinear product stays in degree two leaves the same seven independent relations on this test. Degree three gives label 1 on both sides. If one grants closure under **all affine multipliers** whose reduced products fit, then already at degree two the argument with $`x_i`$ above applies to the multiplier $`x_i+x_j`$ squared. Its square is itself, so the two mixed products agree on $W$. The same reasoning gives individual idempotence. This stronger closure removes the gap.

Among 640 additional bounded systems, every one of the 475 visible truths was returned. There were 4,899 invisible truths and five rejected false leaves. The simpler parity test $`p=1+\sum_i(x_i+t_i)`$ with $`p(x_i+t_i)=0`$ already singles out $t$ in degree two. Guessing the displayed parity ties it immediately.

## Grow the subspace and hide the displayed parities

Take $k$ copies of the two rows above. For every variable outside a copy set both products with that copy's $p,r$ equal to zero. The degree-two stable space is the span $S$ of the $2k$ displayed forms.

To see this, use $p,r$ per copy as part of a linear coordinate system. Multiplication involving either form is prescribed consistently. In particular $p^2=p$, $r^2=r$, and $pr=0$ by either expansion. Products across copies with one such form vanish. These are all the symmetry and diagonal requirements on the prescribed products. Thus one can take a linear normal form with independent constant and linear coordinates and free quadratic products on the $3k$ remaining directions. No low pivot occurs, so this already describes the specified closure. A linear part outside $S$ gives a nonzero free quadratic term by multiplying by an independent remaining direction. After subtracting $S$, the constant cannot be stable either, since its products include all linear directions. Each block acts independently with the two matrices of the five-variable example and zeros outside it. This gives $k$ true left labels and $k$ false right labels. The remaining $`2^{3k}`$ assignments form the common zero space of $S$. Solving those linear equations gives a cheaper true point on this particular family.

Every invertible affine change preserves the degree filtration and replaces the tuple of operators by the corresponding affine combinations with the identity. This preserves the largest stable space and transports the labels bijectively in both tests. Changes exist making every nonzero linear part in $S$ have support greater than $k/2$. For a uniform invertible change each one lands uniformly among the nonzero vectors. A union bound costs at most

```math
(2^{2k}-1)\,2^{5kH_2(1/10)}/(2^{5k}-1)=o(1)
```

by the binary entropy bound. Thus trying only bounded-support forms for membership in $S$ misses even the first one. This does not prevent arbitrary linear algebra.

The [dense controls](../experiments/two_dimensional_actions_inside_a_hidden_sum_of_public_cells.py) reached $k=8$, with minimum linear support seven among 65,535 nonzero vectors. All eight accepted words at $k=8$ lie outside the large affine space. A table representing the whole quotient needs dimension at least the true count, since distinct point evaluations are independent. The truncated computation here used dimension 317.

## Exclude the common zero space, even with one genuine solution

Keep one copy on five variables, append $t$ fresh bits and introduce three indicators $`c_{va}`$ per vertex of a graph $G$. For every new bit $u$ impose $pu=0$ and $`ru=b_u r`$. Here $b$ is zero on the fresh bits and selects the first color at every vertex. Impose the following additional equations.

```math
\sum_a c_{va}=1+p,\qquad
c_{va}c_{vb}=0\ (a\ne b),\qquad
c_{va}c_{wa}=0\ (vw\in E(G)).
```

At a point the two original rows force $r=0$, since $r=1$ implies $`x_1=1`$, then $p=1$, contradicting $pr=0$. With $p=1$ the unique extension is mask 1 on the first five bits, all others zero. With $p=0$ a proper three-coloring is required and all $t$ fresh bits are free. At degree two the span of $p,r$ still maps into itself by every variable, even if the relations reduce its dimension. Evaluation at the known mathematical point reads $p=1$, so the procedure finds it without being told $p$. When that parity is given, imposing $p=1$ and using the displayed products also suffices.

For fixed $`D\ge2`$, including $D=20$, choose one non-three-colorable $G$ with no degree-$`(D+4)`$ polynomial calculus refutation of three-colorability over the binary field. Such finite graphs exist by [Conneryd et al., Lemma 2.8 and Corollary 6.2](https://arxiv.org/pdf/2503.17022#page=21), taking a sufficiently large fixed-degree random regular graph with degree at least six. The at-least-one color clause and the same-vertex exclusions imply the displayed parity at $p=0$ through degree three by expansion. Squares can be reduced using the Boolean axioms.

Consider the **compressed quadratic variables** after acquisition. For each assignment to the fresh bits set all first five bits to zero and retain the graph indicators as formal variables. A degree-$`D`$ proof with those quadratic inputs becomes a bounded-degree consequence of the graph equations. Substitution only fixes variables. Allow one extra degree for a product that stays within the degree bound after reduction and three for obtaining the parity rows. Even after an invertible affine change of coordinates, substitution of affine polynomials followed by reduction has this same allowance. Thus a linear functional taking 1 to 1 and killing the graph consequence space through degree $D+4$ annihilates all the substituted rows.

Each resulting coordinate has a linear response in the $t$ fresh parameters, plus a term independent of the parameters. The coefficient of every fresh bit is constant before applying the functional. Consequently the top degree of each product response is the squarefree top product of its linear parts, even though the functional need not respect multiplication on graph variables. These parts span dimension $t$. As in the [earlier leading-term argument](how-many-public-monomials-survive-before-the-first-verified-pair.md), take the first $t$ independent parts greedily. Every other part reduces to no later ones. In any degree-compatible monomial order an earlier squarefree term cannot supply a chosen product of the same degree, by multiplicativity and degree loss on repetition. Hence through degree $D$ no known leading term is supported on the chosen variables. Every one of their $2^t$ products avoids divisibility by these leading terms. This defeats the initial table cap even on the unique-solution case. The estimate is about the compressed presentation, with no assertion about every extension by new high-degree coordinates. The graph choice is an existence argument. The finite $`K_4`$ check below is much easier and does not witness high refutation degree.

## Signed acquisition and the address tests

The [reader](../experiments/acquiring_a_partial_multiplication_space_from_signed_triples.py) sees only signed proper triples. Take sole-survivor pins and simplify. Recognize a gate with literals $a,b,c$ from one ternary clause and the two binaries excluding $a$ with $b$ and $a$ with $c$. Then $a=(1+b)(1+c)$. Require a unique choice of output, no repeated output, no output reused as an input to another product and every binary accounted for. Four forbidden corners of one parity on a triple give the opposite XOR. Eliminate auxiliary XOR variables first, substitute the quadratic gates on the remaining rows and compute $W$ at degree two. Extend any returned input by the gates and back substitution, setting free auxiliary variables to zero. Test **all** original signed clauses. Anything outside the grammar is an inconclusive refusal.

For the [forward controls](../experiments/testing_public_signed_triples_without_a_complete_border.py) use a fixed zero from a seven-clause triple for binary padding, a separate gate for each distinct quadratic term with independently complemented input legs, and compensate the resulting linear and constant terms in each parity. Encode a sum of at least four distinct names by a chain of triple XORs using private wires. Permute and complement the final names and shuffle both rows and positions. Such a chain has no extra restriction after elimination and gives a unique extension when the sum is satisfied. Every primary used here occurs in a quadratic term, hence is recognized.

One can require that no individual recovered equation be a product of two affine forms. The polar matrix of the quadratic part has its off-diagonal coefficients as entries and zero diagonal. A product has rank at most two. The finite controls mix independent equations by invertible row operations until each polar rank is at least four and there are at least four quadratic terms. The generator has a fixed retry cap. In the growing graph construction take the sum of seven disjoint within-vertex pair exclusions, of polar rank fourteen. Include it in a basis and add it to every other basis row of polar rank below eight. The new ranks are at least eight by the rank inequality and evenness of alternating rank, so each row has at least four quadratic terms. This leaves the span unchanged and avoids any random success assumption in the construction. All these encodings have polynomial length.

At $k=2,3$ the dense changes gave 3,154 and 15,414 clauses, respectively. The algorithm recovered two and three true words. The sole-survivor pins fixed three names. The [local affine reader](../experiments/local_prime_equations_for_a_first_public_prism_pair.py) with integral projection at either prime left 3,147 and 15,407 clauses. The greedy two-way unit test reached a contradiction on both next trials. The [uniform capacity reader](real-capacity-at-both-branches-of-a-hidden-public-switch.md) declined. Its [weighted extension](weighted-exclusions-on-irregular-public-triples.md) is useful given recovered disjoint demand scopes. These parity gates do not supply that premise. No failure of arbitrary weighted preprocessing is claimed.

The one-copy tests used both signs on four sizes, through 3,583 clauses. Each gave one verified left label and one invalid right label. With $`K_4`$ and two extra bits the two orientations had 2,947 and 2,847 clauses. Unit and capacity tests again failed to return a word. The prime-two projections left 2,834 and 2,762 clauses, and prime three left 2,940 and 2,840. These measured comparisons concern those specific readers only. A supplied decomposition, direct guessing on the small controls, or finding the displayed activating parity can tie the search.

For any checked word choose the real public guard, construct the compatible records and follow the [verified split](verifying-a-public-pair-without-a-supplied-lift.md). Put half of each active chain into the first word and take its actual syndrome $s$. Require status `verified` on $s$ and $`s+\sigma`$ for the same public matrix and prescribed shift. Fixed order twenty, the polynomial field and the bounded list keep both the YES and NO clocks polynomial. This makes one deterministic hit on the covered family. It gives no address on NO and no guaranteed hit on the other YES instances.

On the two $`K_4`$ orientations the [original coefficient and row queries](../experiments/reading_projected_matching_chains_on_the_original_selector_rows.py) used 1,953,720,007 and 1,953,718,357 labels at field size $`2^{38}`$. Both lead and central stitch probes gave $(1,1)$. Complete verification at that size uses the theorem. In the separate shortened comparison the recovered bit selected the rank-one word against the already fixed shift of each sign. All 3,144,952 rows were used. Both verifications passed with costs 270,336 and 306,240 or 306,242 under 393,119. This smaller experiment tests the verifier with the acquired bit, without encoding the entire original assignment in the small table.

Run the three checks from the repository root.

```sh
python3 -B experiments/checking_left_and_right_actions_before_monomial_completion.py
python3 -B experiments/two_dimensional_actions_inside_a_hidden_sum_of_public_cells.py
python3 -B experiments/testing_public_signed_triples_without_a_complete_border.py
lean --trust=0 -DwarningAsError=true lean/OneMoreDegreeOfPublicBooleanProducts.lean
```

The remaining issue is obtaining a visible evaluation from public inputs beyond these examples. The parallel affine-product test already finds a space with only a false eigenleaf. Even granting all degree-preserving affine products need not make a true point visible.
