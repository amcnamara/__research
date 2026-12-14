# What rejected cubic projections say about a marked SAT bit

**Every rejected projection gives a correct parity equation. Even together with the exact linear space of normalized diagonals, all those equations can miss the marked bit.** On the signed 121-clause example, for either forced sign, every feasible diagonal has a partner with the opposite sign. The argument works even if arbitrary binary forms are allowed in addition to every actual encoder row. With $h$ forced variables the ambiguity can have dimension at least $h$.

## What the rule reads

Use the ordinary SAT syndrome in [the original projected test](when-local-syndrome-projections-agree-on-the-wrong-sat-tensor.md), 72a1eca5. Its input includes the written proper 3-CNF and hence every label and conflicting pair. Let $`S_3`$ consist of the symmetric binary cubic tensors with zero entries on conflicting pairs of labels and equal sums over every label block in any one slot. The two records at a variable and the seven local satisfying records at a clause form the respective blocks. Work over the binary field throughout.

Write $`\mathcal A`$ for the affine part with total one over a product of three blocks. A true selector $a$ gives $`a^{\otimes 3}\in\mathcal A`$. For $`T\in\mathcal A`$ write $`p(T)_i=T_{iii}`$. Think of $T$ as a trilinear form on masks, with $`e_i`$ the singleton mask of label $i$ and $c$ any fixed block mask.

For an encoder row $x$, define the rejected set $J$ by

```math
x\in J \quad\Longleftrightarrow\quad
\text{there is no } T\in\mathcal A
\text{ with } T(x,s,t)=0\text{ for all }s,t.
```

This is precisely an erased position of 72a1eca5. The valid initial linear representatives differ by a homogeneous tensor. A nonzero projected error has relative weight at least $`(63/128)^2>37/200`$, leaving only exact agreement as a possible report. In the [regular three-check construction](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md), every layer has that same dense projection for the ordinary SAT syndrome, with block totals one at both cores and all other right sides zero. The delay is $N/8$. The genuine selector gives a reached syndrome. All tests below concern this source and these syndromes.

Every true selector satisfies $`x\cdot a=1`$ for $`x\in J`$, since a zero dot product would give an annihilated cube. The proposed reader takes the entire affine system

```math
A\in\mathcal A,\qquad
x\cdot p(A)=1\quad (x\in J).
```

It reports the marked coordinate if constant, and can abstain when no such conclusion follows. Each test for rejection is one consistency check on $O(L^3)$ binary unknowns, with $L$ the number of labels. For the original field order $`64L\le Q<256L`$, at most $Q^2$ such checks and two final marked consistency checks suffice. This is deterministic polynomial time by elimination. Projection onto the diagonal retains every affine consequence of the normalized constraints on those coordinates.

If the residual diagonal dimension is $r$, one can also enumerate its $2^r$ vectors and check the original clauses, as in the [bounded diagonal algorithm](reading-inner-product-from-one-protected-regular-syndrome-bit.md), b524cb89. A large $r$ measures the cost of exhausting this list. It gives no lower bound on a different search or on reading an easily recognized source.

## A change of coordinates that survives every rejection

Let $`P\in\mathcal A`$. For one nonzero direction $u$ assume that its parity in each block is zero. For every conflicting pair $i,j$, impose the following extra premises only when at least one position of the pair belongs to $u$.

* If exactly one belongs, the slice of the other in $P$ is zero.
* If both belong, their two slices sum to the constant slice $P(c,-,-)$.

For any mask $x$, put $`D_x s=s+(u\cdot s)x`$ and $`P_x(s,t,r)=P(D_x s,D_x t,D_x r)`$. This is the simultaneous action of $`I+ux^\top`$ on the three coefficient indices. We claim that $`P_x`$ is normalized and legal for **every** $x$.

All block masks are fixed. The symmetry and block equations persist immediately. To check conflicts, use the identity

```math
P(x,x,t)=P(c,x,t).
```

Indeed mixed terms in the expansion cancel in pairs. For a repeated label $i$, replace the first singleton by its own block, using the within-block conflicts, and then by $c$ using the block equation. This proves the identity on every mask. If just one label of a conflicting pair changes, the other has zero slice. If both change, the two cross terms at the transformed third argument $r'$ sum to $P(c,x,r')$. The double change contributes $P(x,x,r')$, cancelling that sum. These cases establish the claim.

If $`u\cdot x=1`$, then $`D_x x=0`$, so $`P_x`$ certifies acceptance. Every rejected $x$ therefore annihilates $u$. To switch a diagonal, take the same construction at $x=c$. The identity above twice gives $P(s,s,s)=P(s,c,c)$, so $`p(P_c)=p(P)+u`$. In particular

```math
A'= A+P+P_c\in\mathcal A,\qquad p(A')=p(A)+u.
```

Consequently every candidate obeying all rejected equations has a second candidate obeying them. There is no dependence on the choice of initial representative or on a computed rejection list. The statement holds simultaneously for the entire binary dual space.

The [Lean proof](../lean/RejectedCubicProjection.lean), 12aabc94, gives `preserves`, `rejected_even`, `switched` and `wrong_bit` on finite binary masks. `Legal` includes the idempotence identity proved above. `Free` encodes the conflict and block hypotheses on $P,u$. The identification of these hypotheses with the concrete clauses and the reduction to the physical syndrome are mathematical steps outside these declarations.

## Applying it to the signed clauses

Take [the signed constructor](../experiments/normalized_cubic_slices_on_a_signed_three_sat_input.py) with no appended formula. The variable $b$ activates the impossible four-vertex ternary charge, $f$ is forced zero, and $y$ occurs in just one clause

```math
b\lor [y=\eta]\lor f.
```

For each $`\eta`$ there is one real solution, with $b=0$ and $`y=\eta`$. Use either of the two normalized local tensors $P$ in the $b=1$ sector, verified in [the independent construction](extra-agreeing-sat-slices-at-full-degree-field-points.md), 15462685. Their marker is a deterministic zero or one. Choose $u$ consisting of the two records for $y$ and the two records on the displayed clause having $b=1,f=0$. These are positions 2, 3, 104, 106 in zero-based order on both inputs.

There are two changes per affected block. A conflicting record outside $u$ must prescribe $b=0$ or $f=1$ and has zero slice. A conflicting pair inside $u$ prescribes opposite $y$ values. One slice is zero and the other is the constant slice, since the deterministic record is the only live one in its block. Thus all hypotheses hold. On a real diagonal, toggling $u$ changes $y$, retains one choice per Boolean variable, and gives **three** selected labels on the displayed clause. The resulting tensor still obeys the required binary equations. Checking a single choice per clause directly detects this particular impostor.

For a growing example use $h$ markers, each with one such clause and its own sign. In the inactive sector the markers are all forced. The false tensor extends by using one deterministic record in each new block, equivalently substituting $c$ for this record and the zero mask for the others. Any conflict of a new live record with an old label is at an old zero slice. Each direction $`u_j`$ satisfies the same test using the same tensor. Their supports are pairwise disjoint. All $2^h$ diagonals obtained by adding a subset to the real diagonal remain legal and satisfy every rejected equation, with exactly half wrong at any chosen marker. The input gains nine labels and two blocks per additional marker. Thus $r$ can remain linear in $L$ after all these equations.

This also supplies many accepted positions with no known true word. Every row odd on one $`u_j`$ is accepted. For the original $E$, such rows span the **full** space. For any two nonzero masks $v,w$ the number odd on both is

```math
\frac{|Ev|+|Ew|-|E(v+w)|}{2}
   \ \ge\ (63/128-1/4)Q^2.
```

So no nonzero $v$ annihilates all the rows odd on $w$. The earlier full-degree correction held the pair marginal $H=P(c,-,-)$ fixed by requiring $Hx=0$. This change can move $H$. On both signs at $z=2$, functional $1024$, the true selector and $u$ are both odd, while $Hx$ has weight 310 or 375 depending on the local tag. Applying the change gives an annihilated normalized tensor in both cases.

## Where the complement does succeed

Take the independent 108-label control, now with both signs for variable 2. The scopes $(1,2,3)$ and $(3,4,5)$ each forbid every assignment except their restriction of $`(0,\eta,0,1,1)`$. Start from the clauses without a supplied assignment. If label $i$ has no compatible label in one block, then $`T(e_i,e_j,-)`$ vanishes for every $j$ of that block. Hence the pair row $`T(e_i,c,-)`$ is zero. If a label has no compatible neighbor with a surviving pair row in some block, its diagonal is zero by summing that pair row over the block. There are 24 survivors after the first pass and 19 after the second. Exactly one remains per block and the records are jointly compatible. This determines the full normalized diagonal $a$ by the original equations, even in the presence of nonzero alternating cubic directions.

Here $`x\in J`$ exactly when $`x\cdot a=1`$. Indeed a zero contraction forces $`T(x,c,c)=x\cdot p(T)=0`$ and the converse is witnessed by the real cube. The odd span bound therefore gives a full-rank rejected system, compared with rank 19 from the block totals alone and rank 108 from the normalized diagonal constraints. On this input the latter already attain the same result.

## Reproduction and scope

[Python checker](../experiments/check_rejected_cubic_projections_of_a_marked_sat_word.py), signed 1b02414c. Run with `python3 -Bu`, NumPy and the Z3 Python bindings. The two controls for projected membership and full-degree evaluations also passed from the same signed archive.

* At 108 labels the checker found the two full bases of rejected forms through field point 11 and solved for the original signs. The rejected mass in each case was 134,217,728 of $16384^2$ positions.
* At 899 labels both signs gave 2,147,418,112 of $65536^2$ positions odd on the same $u$, with an accepted basis through point 72. For each sign all 808,201 ordered fibers were checked on each original false tensor, each changed tensor, and the real cube plus both original false tensors. The latter diagonal had weight 149 on 147 blocks.
* At 980 labels both signs gave ten independent directions. The test enumerated all 1,024 diagonals per sign and counted 512 wrong markers. The tensor statement on arbitrary subsets follows by linearity. The full regular file was priced by the earlier compiler and was not materialized at these sizes.

For Lean use the pinned 4.19.0 in a clean directory containing the toolchain file and the two sources. Build `lean --trust=0 -DwarningAsError=true -o ShortParityBoundary.olean ShortParityBoundary.lean` and then `LEAN_PATH=. lean --trust=0 -DwarningAsError=true RejectedCubicProjection.lean`. All four new axiom reports list only `propext` and `Quot.sound`.

The obstruction concerns the **scalar** implication of rejection added to all linear constraints on the diagonal. A true cube also obeys stronger pair equations $T(x,-,-)=T(c,-,-)$ at rejected positions. Their effect needs a separate test. The signed construction itself reveals the answer. There is no lower bound here for unrestricted decoding of the marked phase, computation from the original clauses, or a private circuit on arbitrary reached syndromes.
