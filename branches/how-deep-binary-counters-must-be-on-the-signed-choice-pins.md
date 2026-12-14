# How deep binary counters must be on the signed choice pins

On the [same signed clauses](the-degree-of-both-choices-on-the-hidden-pigeonhole-guards.md), one can now compile the integer capacity argument into a **degree-three** binary polynomial calculus proof. The cost is in the new names. For $k$ holes, a path through their definitions needs $`\log_2 k+O(1)`$ binary products at constant proof degree. This holds on the good trial as well as the contradiction. At five holes the [trace](../experiments/counting_holes_by_binary_gates_on_the_signed_words.py) needs 286 binary products in total, 473 XORs and three product layers. The original degree-three calculation fails on all three targets.

## Statement

Start with a completed signed file at `d56cef8de` with no duplicate choices. Grant the writer the affine input chart and its grouping into holes. The checker uses the actual clauses. A proof may add any feed-forward list of binary AND and XOR gates with signed inputs, sharing names arbitrarily. Each output is a fresh bit, defined by the proper ternaries for the gate. The two shorter AND clauses use an original forced zero literal as padding. Signs and XORs cost no multiplicative depth. An AND costs one above the maximum depth of its inputs. Printed variables start at depth zero. All fresh definitions, names and Boolean field equations count. Use formal dynamic binary polynomial calculus as in the parent, with no free multilinear simplification.

Let $`D_h`$ be the minimum degree over extensions of multiplicative depth at most $h$, separately for each of the following original targets. Use $1$ on the wrong trial, the bit $`x_{k0}`$ of the last label in hole zero on the true trial, or the mark $z$ on the open parent. A bit target is the affine function in the original signed coordinates and the goal is to derive its vanishing. Set $`r=\lceil k/2^h\rceil`$. Then

```math
\max(3,c k/2^h)\le D_h\le 2r+1
```

for an absolute positive constant $c$. The upper endpoint at $`h=\lceil\log_2 k\rceil`$ is exactly three. A polynomial number of fresh names suffices at every depth, and polynomial proof length suffices for bounded $r$. We do not give a polynomial length bound at every intermediate degree. On the wrong trial the constant-degree refutation bounds the last fall and graded solving degrees as well, since the derived unit can be multiplied to form every ideal member. On the other trials the result concerns the specified target.

## Comparisons and lower bound

I checked extended polynomial calculus, bounded-depth counting, elementary symmetric polynomials and multilinear pigeonhole proofs. Raz and Tzameret prove polynomial-size depth-three multilinear formula refutations for the functional principle in [Theorem 7.1 of their author copy](https://www.doc.ic.ac.uk/`itzamere/multilinear_proofs.pdf#page=25) and for the ordinary principle in [Theorem 9.10](https://www.doc.ic.ac.uk/`itzamere/R-lin.pdf#page=40). The respective journal versions appeared in [Computational Complexity](https://doi.org/10.1007/s00037-008-0246-0) and [Annals of Pure and Applied Logic](https://doi.org/10.1016/j.apal.2008.04.001). Those statements use characteristic zero and measure the depth of formulas representing proof lines. Here the proof lines have formal degree over the binary field, and depth counts products along paths of new binary definitions. The [Impagliazzo, Mouli and Pitassi lower bounds, CCC 2023, Theorems 1 and 2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol264-ccc2023/LIPIcs.CCC.2023.7/LIPIcs.CCC.2023.7.pdf#page=2) apply to their selected formulas and extensions local in the original variables. Our definitions can reuse previous gates and can depend on all the inputs. These comparisons leave the price on the particular signed files open.

Use the existing [gate substitution](shared-gate-names-in-native-polynomial-resolution.md) with the [degree lower bound](the-degree-of-both-choices-on-the-hidden-pigeonhole-guards.md#hard-restrictions-on-both-trials) at `519943176`. The multilinear polynomial of every added name on the whole original cube has degree at most $`2^h`$ by induction. Under this substitution each defining clause vanishes on the whole cube. This remains true for padded AND clauses because the unpadded definition already holds. A Boolean polynomial vanishing on the cube is derivably zero at its formal degree by square reduction and uniqueness of the multilinear representative. For a proof of degree $`d\ge3`$, substitution therefore costs at most $`2^h d`$ including every defining axiom, multiplication and reuse. Since the targets remain unchanged, this proves the growing lower bound regardless of the number of gates. Below degree three no original proper ternary can be used. The extension equations alone have a solution above every input, ruling out any of the three nonzero targets.

## Count by holes on every label prefix

Use the original writer's primary XOR forms to name the choices. The [signed gate analysis](the-degree-of-both-choices-on-the-hidden-pigeonhole-guards.md#transporting-through-the-actual-gates) derives each core guard and parity at degree three. With fresh aliases the same cap applies by replacing the factors in each product one at a time using the affine defining equalities. Derive every forbidden pair in one hole by descending the tail guards. This leaves, for every hole $j$, at most one of the bits $`x_{ij}`$ available. For each label set $A$ consisting of one label or an initial segment of labels, and a set of holes $H$, consider

```math
S_{Aj}=\sum_{i\in A}x_{ij},\qquad
P_{A,H}(t)=\prod_{j\in H}\bigl(1+(1+t)S_{Aj}\bigr).
```

Here $t$ is a **formal index for a list of coefficient rows**. There is no extension field evaluation or Boolean axiom for $t$. Multiplication of lists is convolution. Every displayed identity means a separate derivation for each coefficient, including high coefficients that should cancel.

Name the prefix sums using binary XOR chains. Initially use a balanced tree on the holes all the way to the root. For each label set and internal node name the convolution of its child lists. Use one binary AND for each pair of entries and XORs to assemble each output. Thus all listed coefficients are linear in the augmented names and the depth is at most $`\lceil\log_2 k\rceil`$. Each defining equality for the lists follows by adding the gate equations, available from their physical clauses at degree three.

For disjoint $A$ and $B$ with $A$ an initial segment and $B$ its next singleton, prove

```math
P_{A\cup B,H}=P_{A,H}P_{B,H}.
```

At a leaf this follows from the prefix equality and $`S_{Aj}S_{Bj}=0`$, using the forbidden pairs. For an internal node denote the three lists for $`A,B,A\cup B`$ at the left child by $`x,y,l`$ and at the right by $`u,v,r'`$. Write $`a,b,c'`$ for the respective parent lists. We have

```math
l=xy,\quad r'=uv,\quad a=xu,\quad b=yv,\quad c'=lr'.
```

Direct four-factor expansion spends degree four. Instead multiply the equation for $`r'`$ by $y$ and the one for $b$ by $u$. The cubic parts cancel. Reuse the resulting **quadratic** equation $`yr'=ub`$ to derive

```math
c'=lr'=xyr'=xub=ab.
```

The first implementation at `59631361b` introduced a mixed convolution for $yu$. This cancellation removes it. The [Lean trace](../lean/BinaryHoleReassociation.lean) checks this inference in a commutative semigroup with equational proofs. It permits scaling only a proved equality with two endpoints of degree at most two by a linear element. In the application, the semigroup consists of coefficient vectors under convolution. Each allowed scaling expands into products of the previous coefficient rows by linear polynomials. The interpretation, gate derivations and counting argument are separate written steps.

## Force the targets

At every node $`P_{A,H}(1)=1`$ follows from the children and the parent definition. At a singleton label $i$, multiplying the constant term $`P_{\{i\},H}(0)`$ by any $`x_{ij}`$ in those holes gives zero. The leaf uses the Boolean axiom. At a join multiply the child equality by the other child's constant term, and multiply the parent definition by that bit. This never exceeds degree three.

At the root each of the first $k$ labels has parity one. Multiply its parity equation by its singleton constant term and use the just-derived zeros. Thus each such constant term vanishes. Build prefixes in label order. All coefficients below index $i$ vanish for the first $i$ labels, since each convolution for an index below $`i+1`$ uses a previous low coefficient or the new singleton constant term.

For the final label, multiply the last prefix identity by $`x_{kj}`$ for one hole $j$. Through index $k$, each product now contains either a zero coefficient of the first $k$ labels or the final singleton constant term times $`x_{kj}`$ already proved zero. The full polynomial has length $`k+1`$, so all its coefficients times the bit vanish. Evaluating at one forces that bit to zero. Do this for every $j$. The last parity forces $z$ to zero, contradicting the wrong pin. For a requested positive target remove its alias by its derived affine equation.

## Less depth and actual size

Split into $r$ consecutive chunks of size at most $`2^h`$. Name the same balanced trees within chunks and stop naming at their roots. Above the chunks use the expanded coefficient products. A list spanning $s$ chunk roots has coefficient degree at most $s$. At an unnamed join of $p$ and $q$ roots the definitions by convolution hold identically. The two child identities have endpoints of degrees at most $`2p`$ and $`2q`$. The intermediate derivation of $`yr'=ub`$ uses at most $`p+2q`$, drops to $`p+q`$, and the displayed reassociation uses at most $`2(p+q)`$. The same charge covers evaluation at one. The singleton annihilations cost at most $`s+1`$ at an unnamed node. At the root the final product by a bit costs at most $`2r+1`$, as claimed.

For a dense input chart on $`n=k(k+1)+1`$ bits the XOR aliases cost $`O(n^2)`$ binary gates. The prefix sums cost $`O(k^2)`$. For every one of the $`2k+1`$ distinct label sets, a named split of $p$ and $q$ **holes** costs $`(p+1)(q+1)`$ ANDs and $pq$ XORs. Each unordered pair is separated at just one split within its chunk. Summing the product costs is therefore $`O(k^3)`$ over all sets and splits. Each AND prints three ternaries, each XOR four. New Boolean axioms are one per new name. Coefficient identities iterate over polynomially many indices and factors. A proof at bounded $r$ has polynomially many monomials per expanded line, with polynomially many linear combinations and variable multiplications. In general the direct expansion costs at most the augmented input length to a power $`O(r)`$.

The checker admits a row only after summing actual earlier rows times explicit polynomial multipliers. It retains repeated powers. For a nonzero row times a polynomial it charges one variable multiplication per factor of each multiplier monomial, then additions to accumulate the terms, including the reuses after a fall. Input axioms are counted separately. The signed choices at five holes gave the following counts for the two physical signs in order. Each row of the table uses 2,750 new proper ternaries, down from 3,340 in the first version. Both versions include the primary aliases.

| Trial | Original clauses | Multiplications and additions | Target terms |
| --- | ---: | ---: | ---: |
| Open | 28,047 | 232,816 and 233,116 | 13 and 13 |
| True | 27,607 | 216,550 and 216,650 | 10 and 10 |
| False | 27,607 | 216,550 and 216,650 | 1 and 1 |

The [checker](../experiments/counting_holes_by_binary_gates_on_the_signed_words.py) ran both signs and all three targets at two through five holes, also lifting the public positive words through every new clause. At three holes the extra partial tests at depths zero and one used caps seven and five. These are costs of this construction. The [smaller raw degree tests](../experiments/dynamic_degree_on_both_exclusive_choice_pins.py) already succeed there at degree three. The five-hole comparison changes the degree-three decision. This does not bound the cost of obtaining the source chart from clauses or settle a complexity class implication.
