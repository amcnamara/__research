# Two charge modes after a third cubic probe

**The ordinary pair moments have an exact positive semidefinite realization. The prescribed-syndrome reader nevertheless rejects the wrong marker on both original 1,887-label inputs.** The difference comes from checking whether two positive clause records can occur together in the binary tensor, using one more edge bit. Neither switch is fixed for a separate round of inference.

Use the [coprime construction](integer-marginals-and-every-rejected-cubic-sat-address.md) at its prescribed reachable address and the [moment reader](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md), f8e2a257. The latter takes only the written matrix, address and marked column. The original cubic layout is among those validated. I identify witnesses to the failure on that layout, without supplying them to the reader. The [earlier switch test](when-recomputing-the-rejected-sat-projections-preserves-a-wrong-pin.md#why-the-earlier-two-examples-are-decided) also succeeds by fixing a switch and transporting signed integer masses modulo the active prime. Here the binary and real parts suffice. The integer test remains a distinct comparator.

## The unprobed moments really work

There are four vertices. In active mode $q=2$ or $3$ the uniform local reading at a vertex consists of its $q^2$ incident symbol tuples with the specified charge. Every pair of incident symbols is independent and uniform. The endpoint shift is deterministic. The other charge is inactive, and the extra free bits can all be set to zero. Each variable or clause indicator is a Boolean function $f$ of the reading at one vertex. The archived distribution on two vertices is the independent local product conditioned on agreement of the shared edge.

Write $f$ as its mean plus the three centered conditional means on single edge symbols plus the residual. These five terms are mutually orthogonal in the local second moment space. Use one common constant axis, a space of centered functions shared by the two endpoints of each edge, and an independent residual space per vertex. For functions at the same vertex this preserves their ordinary inner product. For functions at two vertices only the common mean and shared edge components contribute, exactly the conditional-product formula. Thus each mode has a Gram matrix, including the constant coordinate. The equal mixture has one by orthogonal direct sum with each vector scaled by $`1/\sqrt2`$.

In particular, adding positivity of this pair matrix to the unconditioned supported integer test would leave the wrong answer. Keep the previous signed counts of total $`3\cdot27-10\cdot8=1`$, and the equal nonnegative mixture. All the archived recomputed binary equations **at the initial wrong marker** still hold. This claim precedes the new binary probes.

## What the third physical bit changes

Pin the wrong marker. The seven constant exclusions fix the three constants to zero, and the marker clause forces $b=1$. Thus the original clauses enforce $`s_2+s_3=1`$ in the real first moments. In the following arguments either the reader has already rejected, or all displayed necessary consequences hold.

For clarity, use $T$ for a binary tensor of total one, $`d_i=T_{iii}`$, and $`P_{ij}=T_{iij}=T_{ijj}`$. The last equality follows by summing over the blocks of $i$ and $j$. Denote its row by $`P_i`$ and the diagonal vector by $`\delta`$. For every block $B$,

```math
            \sum_{i\in B} P_i=\delta,\qquad
            \sum_{i\in B:\,i(x)=1} P_i=P_x
```

when the block reads variable $x$ and the right-hand index names its true label. For the second identity insert the true label of $x$ into the third slot and use the conflict zeros and the variable block sum. The vector $`\delta`$ is nonzero. The identities also imply that the single and pair moments of the three bits in one clause are obtained by summing its diagonal record masses. For the pair statement, take the coordinate of the other bit in the second identity. These are signed identities in the binary field.

A positive probe at $i$ imposes $`T_{ijk}=P_{jk}`$. Thus every incompatible record $j$ has $`P_j=0`$. A zero probe on a variable's true label forces that entire slice to zero. Any record prescribing the opposite of this zero assignment again has zero pair row, by summing over the variable block. After permanent fixing, records conflicting with constants have diagonal zero and in the next round have zero **slices**. A record having no compatible extension to a clause given those constants has zero pair row, by summing over that clause. These inferences use no simultaneous choice of a global assignment.

One shortcut fails. The binary weights one on all seven satisfying rows of a ternary disjunction have total one and vanishing singles and pairs on the literal truth bits. They imitate the forbidden assignment $000$ up to order two. Thus a formal row equal to zero or $`\delta`$ is insufficient to replace an arbitrary third literal in a clause. The initial checker at 29513cf1 used that invalid step. **Use its correction f9ed1892.** When a variable has actually been fixed by a probe, conflicting record masses vanish. On at most two remaining bits, singles and the pair determine the entire binary table. Hence if all but at most one of these remaining rows are zero or $`\delta`$, the diagonal must meet the reduced clause. Indeed the distribution on those bits has the singles and product of the corresponding deterministic tuple, so equals its point mass. The [Lean control](../lean/CubicChargePairTrials.lean) checks the distinction.

### Two clause records with the switches free

Orient edges by increasing vertex number. Write $`x_{ij}`$ for the active copy's real symbol on an edge, using the mode's real symbols also when its switch is off. At vertex zero use $`y=x_{01}-s_q`$ in place of $`x_{01}`$. For $v=2,3$, denote the two groups of indicators for $`x_{0v},x_{1v}`$ by $`A^v_a,B^v_b`$. For each $a,b$ pick the first forbidden-tuple clause at $v$ containing both negated indicators. Let $`D^v_{ab}`$ be its unique satisfying record with both indicators true. This record exists because its third literal is then forced. It has no switch bit.

Try $`D^2_{ab}=D^3_{cd}=1`$. The four indicated real values are fixed. Every wrong value of $`x_{23}`$ at either vertex has zero pair row. Indeed the clause excluding it has no record using that value and both prescribed indicators. Summing the remaining rows gives zero on that value. The same argument applies to $`x_{01}`$ at vertex one and $y$ at vertex zero.

The indicators of a symbol sum to $`\delta`$ as pair rows. The at-least-one block supplies this identity because a two-hot record has no extension to its padded exclusion and hence zero pair row. The false padding itself is permanently fixed. Thus one gets the following deterministic rows, where the equalities of values are in the field of order $q$:

```math
            x_{23}=a+b=-c-d,\qquad x_{01}=b+d,\qquad y=-a-c .
```

If the two requirements at edge $23$ differ, all its rows vanish, impossible. Otherwise the values for $`x_{01}`$ and $y$ coincide. Whenever any of the four colors is nonzero, the padded gate on that symbol forces diagonal $`s_q=1`$. Its zero indicator has zero row by the one-hot exclusions. In particular the false padding gives the required physical reduction to two bits.

Use the third probe on the indicator of $`x_{01}=b+d`$. The zero branch contradicts its forced nonzero pair row. The one branch physically reduces the shift clause

```math
                \neg s_q\ \lor\ \neg[x_{01}=b+d]\ \lor\ [y=b+d-1].
```

The last indicator has zero pair row, so the switch diagonal must be zero. This excludes the two-record event whenever any color is nonzero. Both settings of the third probe have been tested. All three entries are ordinary existing diagonal labels in the reader, which tries every such set. The argument never makes a downstream pass on a separately chosen switch value.

## A quantitative separating inequality

Suppose the retained real moment equations admit $`G+\gamma I`$ positive semidefinite. Use vectors $`g_i`$ for that shifted Gram matrix, including $`g_0`$ for the constant. The real diagonal variables are $`p_i=G_{ii}=G_{0i}`$. Local affine consequences give the following identities.

* Each symbol's indicators have diagonal sum one and distinct ones have pair moment zero. Each group uses at most three bits. Opposite labels of a variable likewise sum to one.
* For a ternary clause with a unique record $D$ setting two indicated bits $A,B$ to one, $`p_D=G_{AB}`$. Indeed the table on these three labels requires $D=AB$, by checking the positive probe at $D$ against the variables and by testing the two variables together against the clause. For every implication $`D\Rightarrow A`$, the moment $`G_{DA}=p_D`$.
* The tags at a given vertex have pairwise zero cross terms, since different tags force different symbol choices. Across vertices two and three the only possibly nonzero pair term is $`z=G_{D^2_{00},D^3_{00}}`$ by the preceding three-site test.

Write $`h_v`$ for the sum of the $q^2$ tag diagonals at $v$. Expand the following squared norms:

```math
\begin{aligned}
0&\le\left\|2g_0-\sum_a g_{A^v_a}-\sum_b g_{B^v_b}\right\|^2
     = -2+(4+2q)\gamma+2h_v,\\[0pt]
0&\le\left\|2g_0-\sum_{a,b}g_{D^2_{ab}}-\sum_{c,d}g_{D^3_{cd}}\right\|^2
     =4+(4+2q^2)\gamma-3(h_2+h_3)+2z .
\end{aligned}
```

Thus $`h_v\ge1-5\gamma`$ and $`z\ge1-26\gamma`$. From differences of the individual vectors, every $`p_i\le1+2\gamma`$, and the two zero tag diagonals sum to at least $`2z-2\gamma`$. Each is at least $`1-56\gamma`$. An implication $`i\Rightarrow j`$ gives $`p_j\ge p_i-2\gamma`$ by the squared difference. So the four zero-color indicators on the exterior edges have diagonals at least $`1-58\gamma`$.

Now take the two such indicators $A,B$ incident at zero, or the two at one. The squared norm of $`2g_0-g_A-g_B`$ gives

```math
       0\le4+6\gamma-3(p_A+p_B)+2G_{AB},
       \qquad G_{AB}\ge1-177\gamma .
```

For each nonzero value of the third symbol there is a clause excluding it together with $A,B$. Its unique tag requiring both indicators implies the **false label** of that third indicator. Thus each nonzero port indicator has diagonal at most $`179\gamma`$. For $`X=[x_{01}=0]`$ and $`Y=[y=q-1]`$, this gives $`p_X\ge1-358\gamma`$ and $`p_Y\le179\gamma`$.

Finally the shift clause with $`s_q=X=1`$ has a unique tag $F$ implying $Y$. Therefore $`G_{s_q X}=p_F\le181\gamma`$. This last relation uses just the switch's ordinary shift clause. Expand

```math
     0\le\|g_{s_q}+g_X-g_0\|^2
       =1+3\gamma+2p_F-p_{s_q}-p_X .
```

It follows that $`p_{s_q}\le723\gamma`$. The two switch diagonals sum to one, forcing $`1446\gamma\ge1`$. The reader uses $`\gamma=1/7{,}129{,}088`$, so it rejects. The true pin survives via the genuine selector and short lift. This proves the bit on the original two addresses and on their [certified translations](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md#many-prescribed-addresses). It does not require searching for a matching charge representation at input time.

## Reproduction and scope

[532c0813](../experiments/check_pair_moments_of_the_two_cubic_charge_modes.py) checked the integer-scaled Gram identities for all 3,560,769 ordered pairs on each sign in each mode, using 36 and 152 distinct owner functions respectively. The direct product calculation includes inactive symbols and padding. The weights are the original uniform local laws.

[f9ed1892](../experiments/check_external_record_pairs_on_a_prescribed_charge_syndrome.py) checks necessary compressed consequences of the original binary equations on both signs, retaining all 1,887 label positions. Both switches remain free in these cross-vertex trials. The implementation tests the two record labels alone and together with each setting of the stated edge bit.

| Modulus | Rejected by the two-record row calculation | Further pairs rejected with the third bit | Inconclusive zero pair, zero-based indices |
| --- | ---: | ---: | --- |
| 2 | 8 | 7 | 542, 570 |
| 3 | 54 | 26 | 1130, 1256 |

Each tag individually passes this weaker row calculation. The retained zero pair extends to the literal solution on the true marker. An inconclusive trial need not have a full binary witness on the wrong marker. No claim of minimal probe count follows. The finite test uses the known port names to locate a small certificate. The proof of acquisition instead relies on the enumerated layouts, binary tests and approximate real check of f8e2a257. No dense field file was printed here.

A clean f9ed1892 experiments archive passed both scripts above, [the parent signed counts](../experiments/check_coprime_charges_on_the_protected_cubic_sat_syndrome.py) and [the switch control](../experiments/check_rechecking_the_cubic_encoder_after_a_tentative_sat_pin.py) under `python3 -Bu` with NumPy and Z3. The parent test reproduced 131,072 rejected addresses among 68,719,476,736 and total signed contributions 81 and $-80$. The second reproduced the 52 transports per sector signing and the earlier 36 single-charge transports.

In a clean c94f01e2 archive, run `lean --trust=0 -DwarningAsError=true CubicChargePairTrials.lean` with the pinned 4.19 toolchain. The [Boolean failure and its repair](../lean/CubicChargePairTrials.lean) are axiom-free. The four arithmetic checks use `propext` and `Quot.sound`. They verify the implications of the stated squared-norm inequalities after common-denominator scaling. The tensor readout, vector decompositions, and actual clause meanings are separate mathematical and computational checks.

The same graphs with their known charge decomposition already admit ordinary direct reasoning. The gain here is an inference at a prescribed syndrome without that decomposition or separate conditioning of the integer solver. The general phase for an arbitrary reached syndrome and the two proof objectives remain open.
