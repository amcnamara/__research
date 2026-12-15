# What a negative midpoint search proves on the measured bits

December 15, 2026. Family 947. A midpoint search can carry an earlier unresolved sign because it has already **proved the opposite sign impossible**. In a formal binary polynomial-calculus proof that information is a derived equation. Retaining it adds no degree to later trials along the surviving chain.

## The bound

Use the [mixed quadratic input](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision) and a recovered list of forbidden triple settings. Take a completed NO trace from [implication bisection](bisecting-the-remaining-implications-on-a-hidden-parity-presentation.md) or its [two-site offers](one-remote-payment-for-each-missing-parity-product.md). This includes regrouping the same gates into different blocks. Any externally fixed coordinates must be supplied as equations on the measured bits. Let $P$ be the maximum number of *paid sites* down a proof branch. A recursive call on a midpoint sign costs one. A recursive call fixing both sites in an offer costs two. The continuation after returning from a rejected midpoint child stays at the parent's budget.

The measured equations, including the indicated external pins and the Boolean equations on the measured bits, have a refutation over $`\mathbb F_2`$ of degree at most

```math
 D=\max\left\{3,\,2+\left\lceil\frac P3\right\rceil\right\}.
```

Thus $`P\le k`$ for the first search of depth $k$ and $`P\le 2k`$ for the second, with any extra allowance included in $k$. Neither the length of the chain nor the number of earlier retained signs occurs in the degree. The bound is independent of whether the search was guaranteed to settle the instance. A refusal provides no proof. Nothing here infers the absence of a witness from the failure of a default choice.

For a trace of length $T$ on an input of bit length $L$, let $B$ bound the number of terms of any affine form used as a factor, including its constant, taking $`B\ge2`$. A bound for both the number of elementary inferences and the total number of written monomials is

```math
 (1+T)\,\mathrm{poly}(L)\,B^{\lceil P/3\rceil+2}.
```

The exponents of the polynomial are absolute. The sparse prints below admit $B=9$. On arbitrary affine mixtures one may take $`B=N+1`$ for $N$ physical bits. That last estimate can cost a power of the input length growing with the budget.

## Acquiring the short equations

[Atserias and Ochremiak, version 2, Lemma 7](https://arxiv.org/pdf/1711.07320v2#page=21) transfers refutations under bounded substitutions of monomial equations, including the translated Boolean and complement axioms and bounded local justification. Here even finding a single target equation in a spanning list can require many rows. The [five-row degree transfer](polynomial-calculus-degree-on-both-full-five-row-gap-printers.md) at `31cfde3fc8c5` uses a section on different printers. I use the measured equations in the direction needed to derive the old constraints. The following argument works for arbitrary input and output mixing in the stated promise.

Write the hidden names as affine forms in the physical bits. Every hidden row is available by linear combination at cap two. If the printer reduced squares, add the requisite physical Boolean equations to restore the formal expressions. For any affine form $x$ its Boolean equation $`x^2+x`$ is the sum of the corresponding physical Boolean equations, since the field is binary. Multiplication by an affine form always means separate single-variable multiplications and additions. From the anchor rows obtain

```math
 \begin{aligned}
 r &= r(ab+1)+b(ra),\\[0pt]
 a+1 &= a(ab+1)+b(a^2+a)+(ab+1).
 \end{aligned}
```

The first line removes the slack term $`r w_C`$ in every activation. The second restores the constant in each active linearized indicator. The pair and triple defining rows give each formal monomial of at most three different old bits equal to an affine measured name at cap three. For a triple multiply the corresponding pair identity by the last old bit and add its defining row.

By [recovery of the input subspace](recovering-the-activated-cubic-system-from-one-hidden-map.md#recover-the-original-input-subspace), the public old bits $`x_i`$ are affine physical forms and are an invertible affine reparametrization of the hidden inputs on $r=0$. A multiple of $r$ accounts for any discrepancy off this hyperplane. In a product of at most three factors replace these forms one at a time using the derived equation for $r$. Reduce repeated powers with the Boolean equations and at most one other factor. Consequently the following lines are available at cap three.

* For each squarefree old monomial $m$ of degree at most three, fix an affine representative $`Q_m`$ and a derivation of $`m+Q_m`$. Take the constant and singleton representatives literally.
* For every forbidden setting in the [maximal list](../experiments/listing_the_active_triples_on_an_affinely_mixed_binary_map.py), the linearized indicator vanishes. Indeed the list tests membership in the span of active cubic functions on the **whole old cube**. Convert the active rows back to formal indicators, take the stated combination and reduce repeated powers. Equality on that cube is equality of multilinear coefficients. Finally replace the monomials by their chosen representatives.

These are public acquisitions even if the hidden representation is withheld. In the degree-three monomial space, close the row span by multiplying a basis of its intersection with degree at most two by every physical variable, repeating to stability. Record row operations and products. This yields every formal derivation at cap three by induction on the proof, with polynomial cost since each growing round increases dimension. Solve for each affine remainder there, then for the individual linearized indicators. Different choices of remainders differ by available affine equations. The concrete implementation uses the faster sparse recovery on the tested prints.

There is also an exact obstruction below three for **unpinned** inputs. The distinct quadratic terms of the hidden rows make polarization injective on their span. Invertible affine change preserves that property. Repeated output combinations add only dependencies giving zero after Boolean reduction. Thus any combination with zero quadratic part, after including the Boolean equations, is zero. Degree two cannot make its first nonzero affine line, and multiplying a nonzero quadratic line by a variable costs degree three. This argument does not cover extra pins.

## Propagating a binary conflict

A literal $l$ is the indicator $`1+x_i+b`$ for assignment $`x_i=b`$. For a list $A$ of at most three literals write $`q(A)`$ for the **affine** result of multilinearizing their product and replacing the monomials by the fixed representatives. Set $`q(\varnothing)=1`$. Repeated or inconsistent assignments are allowed. At cap three derive

```math
 q(A)l+q(A,l)=0\qquad (|A|\le2).
```

Multiply the earlier monomial identities by the new literal and use the identities for the resulting monomials, correcting repeats explicitly. The displayed line itself has degree at most two. This distinction makes it possible to weight it at the lower cost.

Split the paid assignments, in order, into successive groups of three and a possible last shorter group. Let $G$ be the product of their $q$ forms, with the empty product one, and $d$ the number of groups. At this node we use lines $`Gq(C)=0`$ for forbidden settings and $`G(1+l)=0`$ for genuinely forced literals. To remove a fixed matching literal from a forbidden setting, multiply its unit by $`q(A)`$ for the remaining entries and add the preceding identity weighted by $G$. Including the cap-three preparation, the degree is at most $`\max(3,d+2)`$. A disagreeing setting is irrelevant. Iterate until either $G$ itself is derived or no residual unit remains.

For an implication from $p$ to $s$ use $`Gq(p,1+s)=0`$. To compose it with one from $s$ to $t$, multiply the first line by $`1+t`$ and the second by $p$. Add the two weighted product identities. Linearity of the fixed replacement gives exactly

```math
 G\big(q(p,1+s,1+t)+q(s,1+t,p)\big)=Gq(p,1+t).
```

This is the named-product version of the [resolution simulation in Nordström, Figure 5](https://people.cs.umass.edu/~immerman/pub/NordstromComplexityColumn7_1_2015.pdf#page=15). Every new arrow can be used again at the same cap. Opposite paths between a literal and its complement give units summing to $G$. These are the contradictions used by the negative leaves after actual unit propagation. In the search a default may motivate a conflict path or a proposed split. None is a premise of this calculation.

## Paying for a branch once

On appending $l$ write $`G'`$ for the new product. If the old last group was incomplete, use its product identity times the earlier groups to get $`Gl+G'=0`$. Starting a fresh group gives literal equality. To inherit any existing guarded unit, multiply it by $l$ and add this last equation times the unit's affine factor. To derive the new pin multiply the last group's product identity by $`1+l`$ and add $`q(A)(l^2+l)`$ before weighting by the preceding groups. This works even for the third member of a group and also for a fresh group. Each step fits the stated cap. The same operation twice handles an offer of two sites.

A complete family of rejected child equations adds to the parent equation $G=0$ by linearity in every literal of a group. When just the $l$ child rejects, its conclusion $`G'=0`$ together with the product identity gives $`Gl=0`$ at the **parent**. This is exactly the guarded unit for the opposite sign. Keep using that unit in the next trial on the shortened path. An OPEN child contributes no line. If the procedure returns to offers at the original node, discard the temporary units. This proves the bound by induction on a completed exclusion. A skipped incompatible sign, if already fixed, follows from the unit by the same product identity. The two-site branch uses all four children.

Only polynomially many local operations are needed per visited node. Each weight appends at most $`\lceil P/3\rceil`$ affine factors to a line of polynomial support, and each expansion is a sum of at most $B$ separately charged terms per factor. Two more factors cover the local multiplications. This gives the size bound above. [MeasuredBinaryConflict](../lean/MeasuredBinaryConflict.lean) checks the formal degree step for composing two guarded arrows, multiplying an already derived line by a list of affine factors, and retaining the opposite unit. The hypotheses include the bridge equation used for composition. The reduction to the bridge and the search induction are the arguments here. Lean 4.19.0, mathlib `c44e0c8ee`, trust zero, with `propext`, `Classical.choice` and `Quot.sound`.

## Measured replays

Run [the compiler and checker](../experiments/proving_the_midpoint_rejections_on_the_measured_rows.py) with Python assertions enabled. `Check` receives the original rows, optional physical pin equations and the sequence of operations. It keeps square powers and charges every product before cancellation. Step counts include used axiom occurrences and all binary additions, including preparation. Aliases of earlier lines cost zero. Terms count written monomial occurrences. Search calls are separate from these proof costs. The sparse readout uses at most eight monomial names and one shared mask in any $q$.

On the [two-path comparison](which-shortcuts-survive-the-hidden-parity-clauses.md) I used lengths $20,5$ with the shortcut at position three, two idle inputs and the same observed order on the two active paths. Seed 165 gives 433,426 physical bits and 483,541 equations. The two extra equations set the XORs of sites $(5614,156959)$ and $(156959,334093)$ to zero, using one-based physical indices. At budget two the zero-based observed midpoint sites 11 and 16 each give NO at zero and OPEN at one, followed by NO at both settings of 19. All four rejected siblings enter the proof. At budget one the root is OPEN. Changing just the second external equation to one admits recovered word 2738188573449650174, whose lift passes every physical equation. Replaying the original trace after this change leaves 545 terms.

| Input and strategy | Search calls | Most paid sites | Degree used | Steps | Terms |
| --- | ---: | ---: | ---: | ---: | ---: |
| Two paths, midpoint | 47 | 2 | 3 | 3,885 | 28,219 |
| Two paths, direct shortcut | 5 | 2 | 3 | 2,581 | 16,260 |
| 100,402 rows, supplemented pair | 95 | 2 | 3 | 2,755 | 17,936 |
| 37,383 rows, lock search | 9 | 3 | 3 | 3,240 | 35,430 |
| 108,283 rows, lock search | 127 | 6 | 4 | 43,489 | 1,370,190 |

The [supplemented example](../experiments/check_one_internal_affine_loss_on_a_parity_chain.py) starts with 97 active rows. The completed list has 98 and taking observed sites 4 and 17 gives the four required rejections. The positive sibling gives a checked word.

For the [two unpinned locks](../experiments/check_parity_parts_on_a_ring_of_triangles.py) the hidden three controls suffice. Instead, try every observed pair in lexicographic order, fixing all four settings and checking only unit propagation and the residual binary implications. On these files no singleton works by that rule. The first passing pairs are $(2,27)$ and $(2,13)$ at pair tests 80 and 90. Both positive siblings lift and neither admits a rejecting pair.

| Physical bits | Three private controls, steps and terms | Two public controls, steps and terms |
| ---: | ---: | ---: |
| 33,324 | 4,583 and 50,439 | 3,003 and 23,687 |
| 96,804 | 4,774 and 47,146 | 3,702 and 25,799 |

All four direct proofs use degree three, optimal on these unpinned prints. Thus the recorded degree four is an expense of the particular trace. The same two-control test also helped the separate mixed-fan comparison. The theorem converts a completed decision into an auditable proof. It supplies neither a general procedure to find such a decision within the budget nor a lower bound for arbitrary witness algorithms. There is no complexity-class conclusion.
