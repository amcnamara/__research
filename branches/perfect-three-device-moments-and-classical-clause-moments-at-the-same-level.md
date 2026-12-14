# Perfect three-device moments are classical clause moments at the same level

For the three-copy shared-variable SAT game with singleton answers, **the first level of the quantum word hierarchy ruling out perfection equals the first level of the classical clause-assignment hierarchy ruling it out**. The equality holds at each word level $`t\ge2`$, on every proper exactly-five-occurrence input. The classical variables are the legal local answers to individual printed clauses. The result allows a different measurement on every device and every three-clause question. It requires no prescribed measurements, tensor dimension, or rank condition on the moment matrix. [Game, hierarchy and linear lower bound on the expanding NO print](the-first-detecting-quantum-moment-level-for-singleton-clause-answers.md)

For row $r$ and one of its seven satisfying assignments $a$, introduce a classical indicator $`p_{r,a}`$. Impose commutation, orthogonal idempotence and completeness for each row. Whenever two local assignments conflict on a named site, impose $`p_{r,a}p_{s,b}=0`$. The classical level has the same normalization, degree-$`2t`$ moment constraints and positivity on polynomials of degree at most $t$ as the quantum level. Every defining relation is imposed with arbitrary left and right multipliers within the cutoff. Changes of degree caused by a different choice of classical variables matter for this comparison.

## Truncated projectors on their represented prefixes

For a normalized feasible quantum functional $L$, form the finite Hilbert space $`H_t`$ of word polynomials through length $t$ with $`\langle u,v\rangle=L(u^*v)`$, quotienting by vectors of norm zero. Denote the unit vector of the empty word by $`\psi`$. For one fine measurement $E$, the subspaces spanned by $`|E^a u\rangle`$ over $`|u|\le t-1`$ are mutually orthogonal by the word relations. Take their orthogonal projections and add the unused orthogonal complement to one chosen outcome. This is a genuine projective measurement on $`H_t`$. Its projection for $a$ sends $`|u\rangle`$ to $`|E^a u\rangle`$ when $`|u|\le t-1`$, since the displayed orthogonal vectors sum to $`|u\rangle`$. Sums of outcomes give the corresponding action for any coarsening. In particular left multiplication of equal represented vectors by another projector preserves their equality whenever the resulting expressions fit. Two different-party letters can be interchanged inside any vector word of length at most $t$. Indeed the two vectors' squared difference vanishes by the degree-$`2t`$ relations. The completions on all of $`H_t`$ can fail to commute.

## Transport through a third party

Fix any second and third clauses. For each first clause $r$ measure only its three reported bits on this line. Write $`C_x,A_x,B_x`$ for the coarsened projectors of the three parties, with $x=(r,a)$ the first-row outcome. At zero rejection

```math
        C_x\psi=A_x\psi=B_x\psi.
```

The equal question and every hidden site of the first clause have positive probability. Different triples would disagree on one of them. Summing the same-label probabilities and using the projector norm identity gives the displayed vector equality for each outcome. If $x,y$ conflict on a shared site then $`L(C_x A_y)=0`$ by that site's positive sampling probability on this line. The word relations give $`\|C_x A_y\psi\|^2=L(C_x A_y)=0`$, hence $`C_x C_y\psi=0`$.

For any $C$-word $W$ of length $`\ell\le t`$ one can replace its rightmost letter on $`\psi`$ by the corresponding $A$ letter, move it to the left by different-party commutations, and repeat. Thus $`W_C\psi=W_A^{\rm rev}\psi`$, with the same labels in reverse order. For $`\ell\le t-1`$ this implies

```math
            C_x W_C\psi=B_x W_C\psi .
```

Transport $`W_C`$ to $A$, commute $`C_x`$ past that suffix, use $`C_x\psi=B_x\psi`$, and commute $`B_x`$ back. Transport the suffix back to $C$. This is where three parties enter. Inside a vector word of length at most $t$, interchange adjacent $`C_x,C_y`$ by replacing $`C_y`$ at its suffix by $`B_y`$, commuting it past $`C_x`$, and changing it back using the preceding identity. Any remaining prefix acts by the honest projections just constructed.

An additional interchange is needed in a scalar moment of full length $2t$. Swapping only within the two Gram words would miss their two central letters. For $C$-words $W,Z$ of length at most $t-1$ the identity is

```math
\begin{aligned}
 \langle C_x W\psi,C_y Z\psi\rangle
 &=\langle B_x W\psi,C_y Z\psi\rangle
 =L(W^* B_x C_y Z)\\[0pt]
 &=L(W^* C_y B_x Z)
 =\langle C_y W\psi,B_x Z\psi\rangle
 =\langle C_y W\psi,C_x Z\psi\rangle .
\end{aligned}
```

The middle step is a scalar relation of degree at most $2t$. It never applies two extra operators to a vector of length $t-1$. Splitting any scalar word into halves of lengths at most $t$, these within-half and central swaps implement every adjacent transposition. Thus $L$ restricted to first-row $C$ outcomes defines a well-defined classical commutative moment functional. It inherits positive semidefiniteness from the quantum Gram. The row measurement equations hold throughout the cutoff. For each conflicting pair, permute its two letters to the rightmost positions, with at least two letters on the ket side; the product on $`\psi`$ there vanishes as proved above. This also gives every allowed conflict equation inside a longer moment. We have constructed a classical solution at level $t$.

## Tensoring independent copies without a level loss

Conversely take a classical feasible functional $`\ell`$ at level $t$. In the tensor product of three independent copies map a singleton measurement at $`(r_1,r_2,r_3)`$ with legal answer $`(a_1,a_2,a_3)`$ to

```math
                p_{r_1,a_1}\otimes p_{r_2,a_2}\otimes p_{r_3,a_3}.
```

Give every party this same polynomial image and use $`\ell^{\otimes3}`$. In each coordinate a word of length $j$ has degree at most $j$. The half-word Gram is a restriction, allowing repeated indices, of the tensor product of three positive classical Gram matrices. Orthogonality follows from the coordinate where two answers differ, completeness from the product of three sums of outcomes, and the required commutations from the classical relations. All identities hold inside the full word budget. A disagreement on a named site has a zero conflict factor in that coordinate. Each tested pair therefore passes perfectly. The construction uses independent copies even when some input row names coincide across coordinates.

One immediate consequence sharpens the numerical lower bound on the twelve-layer print. The legal output for a *single* printed clause depends on at most three base bits with the same local satisfying fallback. Substituting its indicator in the signed character Gram gives a classical clause solution through $`6t\le w`$. Two rows together depend on at most six sites, whose affine law makes every conflicting pair indicator zero. With a multiplier, an entire word depends on at most $6t$ sites, and their affine law still annihilates the conflict. Tensoring three copies proves perfect quantum feasibility through $`\lfloor w/6\rfloor`$. The earlier $`\lfloor w/18\rfloor`$ construction additionally ties all three copies to one base assignment. [Signed growth and the actual print](the-first-detecting-quantum-moment-level-for-singleton-clause-answers.md)

If the clause intersection graph has a tree decomposition with at most $b$ rows per bag, $`t\ge\max(2,b)`$ suffices to detect every unsatisfiable input on this graph. In each bag, a complete outcome has moment equal to the squared norm of the product of its indicators. These nonnegative probabilities sum to one. They give zero weight to conflicts and agree on bag intersections by completeness. Sample the root bag and extend down the tree by the child conditionals on their intersections. Zero-mass intersections are never reached. The resulting local assignments agree on every common name and satisfy every row. A single bag of $M$ clauses gives the universal upper $M$. In particular the first detecting level on the growing $15360n$-clause NO family is $`\Theta(M)`$. This concerns the ability of this particular hierarchy to rule out perfect responses on the actual signed string.

An exact boundary check uses coordinate flips on a truncated Boolean cube. Each party completes missing flips independently on the top degree. All 15,881 central scalar interchanges passed, although 144 analogous two-letter interchanges failed when applied as operators to one deeper prefix. On a connected 25-clause exactly-five-occurrence formula, 420 tensor words matched direct enumeration of 215,040 triples of old-word seeds. The list includes repeated row names in different copies and 63 zero atoms. [Middle-letter and tensor tests](../experiments/check_central_interchanges_of_three_device_word_moments.py)
