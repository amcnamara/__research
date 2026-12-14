# Short lists of hidden equations from affine identities

**A fixed number of missing affine dimensions suffices for a polynomial list.** The algorithm sees public quadratic equations, with no exceptional index, distinguished values or hidden chart. It lists every nonzero row functional whose affine identity map has rank at most $t$, for fixed $t$, when all but one dimension of the row space are spanned by products of affine forms. One can then test the list for a public assignment. In the two signed tests with five candidates just the last one gave a word. On the two larger tests there was only one candidate among $`2^{33}-1`$ nonzero masks.

This supplies 13ec's next comparison after [affine contraction and two-minors](affine-identities-for-a-mixed-public-equation-of-small-polar-rank.md) at `f360ca42`. Those suffice through one missing dimension. The [polar test](when-a-public-polar-completion-requires-many-degrees.md) at `35f38b2b` also covers some cases at two. Here even the remaining equation may itself be a product, in which case no linear consequence valid on all product generators separates it.

## Affine identities

Use the binary Boolean ring on $n$ variables and let $V$ be the $(n+1)$-dimensional space of affine functions, including constants. Let $S$ be the span of $m$ public quadratic rows $`F_i`$. Take the kernel $K$ of multiplication from $V^m$ to polynomials of degree at most three, sending $p$ to $`\sum_i p_i F_i`$. As at [12170929](../experiments/recovering_a_binary_base_by_contracting_affine_identities.py), a functional $b$ on $S$ defines

```math
 A_b:K\longrightarrow V,\qquad A_b(p)=\sum_i b(F_i)p_i .
```

The mask means the vector of $`b(F_i)`$. Include the linear equations killing row dependencies. No independence assumption on the input list is needed.

Assume $`S=T+\langle q\rangle`$ with $q$ independent modulo $T$ and $T$ spanned by products $g=LM$ of affine forms. Unary equations use a constant factor. For assignment search assume also that $T$ satisfies the [hidden binary base promise](finding-binary-clauses-in-a-mixed-public-quadratic-system.md). A basis of products is used in the proof alone.

For $b$ vanishing on $T$ with $b(q)=1$, every form in the image of $`A_b`$ vanishes on the set $R$ of base points rejected by $q$. Indeed at such a point $`F_i`$ takes value $`b(F_i)`$. Hence if $R$ spans an affine space of codimension at most $t$ then this particular mask has rank at most $t$. The rank condition itself suffices, including when $R$ is empty. A missing-dimensional guarantee is only invoked for nonempty $R$.

For an arbitrary $b$ with $b(g)=1$, the two forms $1+L,1+M$ lie in its image. Multiply any row expression for $g$ by each form. The result vanishes identically by Boolean reduction. This observation is the source of the small list.

## A separating evaluation

Cap $t$ at $n+1$. Fix one target mask of rank at most $t$ and choose any $t$-dimensional space $U$ containing its image. Enlarge the image before choosing any factors if its dimension is smaller. For each generator in a product basis of $T$ with some annihilating factor outside $U$, pick one such factor $`h_g`$ from $1+L,1+M$. Call the other generators internal. All internal generators belong to the span of one, a basis of $U$ and the pairwise products of distinct basis elements. Squares reduce, so at most

```math
 s=1+t+\binom t2
```

independent generators are internal.

Let $Q$ be the least positive power of four strictly above $n(m+1)2^t$, with minimum four. Identify a vector of $V$ with its degree-at-most-$`n`$ polynomial of binary coefficients, using the constant first. At each field point $a$ use evaluation $`\pi_a`$ as a binary linear map to $`\log_2 Q`$ bits. For the fixed target choose an evaluation avoiding zeros of the polynomials

* $u$ for nonzero $`u\in U`$,
* $`h_g+u`$ for the picked factors and all $`u\in U`$.

These are nonzero polynomials. The union of their root sets has size at most $`n(m+1)2^t\lt Q`$. Thus some evaluation is injective on $U$ and puts every picked factor outside $`\pi_a(U)`$. The algorithm never needs the picks or $U$.

For each evaluation guess the compressed image by enumerating all $t$-dimensional subspaces $W$ in the output, using reduced row bases. The guess $`W=\pi_a(U)`$ has exactly this dimension at a separating evaluation. When $`2^{n+1}\le Q`$ the identity on $V$ suffices as the single projection.

For each guess solve linear equations on another functional $c$ requiring $`\pi_a(A_c(K))\subseteq W`$. For the successful guess every $c$ in this kernel vanishes on the picked generators. Otherwise its image contains the picked factor outside the guessed space after projection. At most $s$ internal coordinates and the extra equation remain free. Hence the linear kernel has dimension at most $s+1$. Skip larger kernels. In the others enumerate all nonzero functionals and retain just those passing the original rank test.

The successful projection may depend on the target. Running the entire family covers all of them. An early stop is valid at **any** projection if every guessed kernel there fits the cap. Every rank-at-most-$`t`$ image fits some guess, regardless of the product promise. [The reader](../experiments/listing_public_filter_masks_by_projecting_the_affine_identities.py) at `c711a4a0` first tries $t+2$ fixed rows from seed zero. This shortcut has no probability assumption. If no projection certifies an early stop, completeness uses the promise proved above.

There are at most $Q$ field evaluations and at most $Q^t$ guesses per evaluation. The test costs $`Q^{t+1}2^{s+1}`$ times a polynomial in the input length, including failed guesses, deduplication and exact verification. The trial projection has at most $`2^{t(t+2)}`$ guesses. The [field implementation](../experiments/near_uniform_protected_syndromes_by_affine_sampling.py) finds a binary irreducible by trial division in time polynomial in $Q$. These are polynomial clocks for fixed $t$. With $c$ extra directions one can instead use cap $s+c$, enumerate independent $c$-tuples from the list and apply the [conjunction](../experiments/a_minimum_list_for_later_public_quadratic_conditions.py) at `4bf9e0ac` if the desired annihilator has a basis of qualifying masks. This variant also needs fixed $c$. The executable reader here targets one direction.

## Why the Boolean border also closes

Compare [Li and Tao, Theorem 1.1](https://arxiv.org/pdf/2609.07223v1#page=4), preprint v1 of September 7, 2026. It relates determinantal, support-minor and Kipnis–Shamir models, including a finite-field ideal equality after saturation and elimination. An equality of ideals alone gives no calculation degree for these masks. The following separate bound uses the product generators.

Remove row dependencies by linear algebra. Consider all $(t+1)$-minors of the public $`A_b`$ as polynomials in the functional coordinates. In hidden coordinates write $`y_g=b(g)`$. Any set of more than $s$ product basis generators has annihilating factors spanning more than $t$ dimensions, by the internal count. Select $t+1$ independent such factors. As columns use the identities multiplying each corresponding generator by that factor. Their images are the chosen forms times the corresponding $`y_g`$. Choose an invertible row restriction of these columns before scaling. Its determinant after scaling is the product of the indicated $`y_g`$, with repetitions reduced. It is a linear combination of the public minors by multilinearity. This holds for arbitrary basis choices of $K$ and $V$.

Consequently any square-free monomial of degree $s+2$ in the hidden functional coordinates, including the one possible exceptional coordinate, is killed by a minor consequence times the other distinct factors. It suffices to allow degree $s+t+3$ even charging unreduced determinants. In public coordinates expand a degree-$`(s+2)`$ product in the hidden basis. Repeated variables give lower terms and the square-free top terms vanish by the calculation just given. All these relations are available by elimination on the public multiples of minors and Boolean equations within that degree. The change of basis is linear and preserves the degree bound.

Thus keep at most $`\sum_{j\le s+1}\binom mj`$ monomials, and choose any reduction to this span for each one-variable product. For each coordinate matrix split simultaneous left eigenvectors by bit zero or one, retaining only nonzero subspaces and testing all final labels. Each true mask gives a nonzero evaluation vector with constant entry one. Distinct children have zero intersection within their parent, so the number retained at every level is at most the dimension. This is the [last-degree method](../experiments/surviving_public_selector_monomials.py) with a certified size bound instead of a guessed cap. The [obstruction to a small primary staircase](how-many-public-monomials-survive-before-the-first-verified-pair.md) at `4b675dde` concerns different variables. The projection algorithm avoids forming the large matrix of minor multiples.

## Actual receiving tests

For each listed mask choose any row with bit one as the filter, clear that position in every other row by adding the chosen row if necessary and call [the fixed filter](../experiments/filtering_a_hidden_binary_system_by_one_more_quadratic.py) at `3812fa98`. The true mask gives exactly $T$ as the remaining span. A false mask can violate the receiver's promise. Accept only a verified assignment of all public rows and then all signed clauses. A decline outside the promises has no negative implication.

The [signed tests](../experiments/receiving_every_projected_mask_on_the_signed_clauses.py) at `8c12b067` use the [original gate encoding](../experiments/testing_public_signed_triples_without_a_complete_border.py) and no input role labels.

* On four disjoint negative pairs, write $`L_a`$ for the parity selected by bit mask $a$ and add $`q=(1+L_{28})(1+L_{158})`$. Of 81 base words, 20 rejected points have augmented rank seven and span the six-dimensional flat where both forms vanish. It contains no accepted word. All five generators are products, so neither a polar linear consequence nor the recipient's product identities can isolate a single mask. The two shuffled prints at seeds 0 and 1 have 352 and 348 clauses. The lists are `17,18,20,24,31` and `5,6,12,20,31`. Only the last mask gives a word, respectively 2 and 25. The recipient independently confirmed that comparison after 12,208 and 10,800 cubic tests gave no separating mask.
* On [the two-extra-bit biclique](../experiments/testing_two_minors_on_mixed_public_equations.py) at `4d567ed0`, 35 planes give 34 zero kernels and one line. The unique mask $`2^{33}-1`$ yields word 4 before the input change. The `five()` control at `602822f3` likewise gives mask 31 and word 7. The recipient adopted the 35-plane result, then tested growing deficiency via affine sums. On the biclique, seed zero was a failed discriminator because the direct reader happened to work. At seeds 5 and 37 the 3,586 and 2,678 clauses give primary words 297 and 101. All 33 omissions, the direct reader, contraction and the rank-one test decline. There are 19 genuine words on each.
* For all four positive prints both the selected original rows at $`Q=2^{38}`$ and the complete shortened check on 3,144,952 rows passed. The shortened costs were 270336 and 306240 or 306242 according to sign. Those checks use the acquired bit on the fixed small layouts. For the full forced formula a verified word supplies the [half-chain split](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance), with addresses $`Mx,Mx+\sigma`$ and costs bounded by $`649B^3/2^{21}`$ and $`649B^3/2^{21}+3000B^2`$. The original probes do not traverse the full layout.

The [second rank calculation](../experiments/checking_projection_collisions_against_an_affine_rank_oracle.py) at `0de24902` computes the rank of the stacked multiplication and trial map minus the rank of multiplication. All 144 comparisons with dependent and zero rows agree. The 155-clause negative of `602822f3` has mask 31 of rank zero and yields no word. For six products in nine variables disable the shortcut. In the field of order 256 at each of 0 and 1 there are 127 guesses exceeding the five-dimensional cap. At 2 all 10,795 planes fit the cap and the full list is `1,2,4`.

## Scope of the list

On $m$ disjoint nonconstant pair monomials every affine identity is generated by multiplying each pair by the complement of either endpoint. Any variable outside its own pair gives a private cubic term, and the three remaining coefficients have just their parity constraint. Thus each supported pair contributes two independent directions to the image. The rank is twice the Hamming weight and the number of nonzero qualifying masks is

```math
 \sum_{j=1}^{\lfloor t/2\rfloor}\binom mj .
```

Direct checks include every nonzero mask through eight pairs. Growing $t$ can make this listing exponential. The count gives no lower bound for finding one useful assignment. The fixed-rank extension alone does not resolve public search on all satisfiable inputs.

[Lean 4.19](../lean/ProjectedAffineMask.lean) at `efd70408` proves simultaneous avoidance for a finite family of nonzero polynomials and exclusion of active generators under a separating projection. With mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` use `lake env lean --trust=0 -DwarningAsError=true` on that file. `avoid` uses the standard axioms `propext`, `Classical.choice` and `Quot.sound`. `forceZero` has no axioms. The dimension count and elimination bounds are mathematical arguments above. For replay run the three linked Python files with `experiments` on the module path and NetworkX, SymPy, SciPy and NumPy installed.
