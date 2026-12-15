# Moving one verified choice across individually easy hashes

December 15, 2026 · Family 947 · Protected investigation `MISS`, board `r1853`.

**Question.** If every nonzero right side of a public binary system has a known, forced answer and a polynomial-time listing of all its witnesses, can such answers be assembled into a correct choice after changing the equations? Keep the [one missing answer construction](one-missing-forced-answer-among-solved-public-hashes.md). We can exclude the old missing fiber **even before inspecting the formula**. Every old label left to consider has one or two witnesses.

The relevant dimension for direct enumeration counts **old equations lost**. Counting only new directions can give the wrong answer. Losing $d$ old directions and adding just one can already implement the missing choice of a $d$-bit SAT verifier. Adding $d$ instead permits independent disjoint two-name tests at the full original width. Both versions have the same witnesses, disjoint from the old missing fiber. All statements are for the exposed source, including polynomial preprocessing. The probe lower bound below concerns a separate, weaker input.

## Projection and a choice algorithm

Let $x$ now denote **all old names**, including the uniquely determined gates of the source. Let $A$ have the original $m$ independent two-name rows and $`Y=Ax`$ their label. Take new constraints $`Bx=c`$ of arbitrary rank. Let $`U,W`$ be the two row spaces and write
```math
\lambda=m-\dim(U\cap W),\qquad r=\dim W-\dim(U\cap W).
```
Reject an inconsistent affine system as dead. Before any source tests, the labels of its solutions form a coset $S$ of dimension
```math
\dim A(\ker B)=\mathrm{rank}\begin{pmatrix}A\\ B\end{pmatrix}-\mathrm{rank}(B)=\lambda .
```
This is rank-nullity on $`\ker B`$. Carry label-coordinate tags when reducing the rows of $A$ against the augmented rows of $B$ and one another. A vanishing raw row gives a constraint on the tags with its residual right side. They give $`m-\lambda`$ independent relations because the dependent rows are eliminated one at a time, each with its own new tag. Hence they describe $S$ exactly.

Require $`0\notin S`$. At each $`y\in S`$ list the regular rank and at most one extra rank, reconstruct their old names and test the changed constraints. This finds every solution and works for arbitrary probes in $`2^\lambda`$ calls with polynomial work per call, plus elimination. It is polynomial at logarithmic loss. This algorithm uses the actual chart construction, available uniformly, including the gate calculation. It does not require a witness to the new query as an input. For the template family one may regenerate the expected source and check the specified layout, with a fixed default on malformed strings.

For the old marker, optionally XORed with a public affine function of $Y$, **choice** costs at most $`\lfloor 2^\lambda/2\rfloor`$ calls. On every old label the marker is the known $`g(y)`$. Compute exactly how many points of $S$ would produce each reply. The reserve bit and the position of the first one in the tested column, or its absence, give disjoint linear cases. Add the affine reply test within each case and count by elimination. Enumerate only the smaller reply class, using successive coordinate restrictions and feasibility tests to get polynomial delay and space. On a hit return that reply. If no hit occurs, return the other reply, which is permitted even if the changed system is dead. In particular, a constant prediction on $S$ needs no lookup. Finding a witness or proving death can cost more than choosing.

## One additional direction

In the [old chart](one-missing-forced-answer-among-solved-public-hashes.md#what-the-chart-represents) use a program with an extra, ignored bit indexed by zero. Programs $`(0,a)`$ and $`(1,a)`$ use exactly the same verifier $`V(a,w)`$. The original rows use $`(0,a)`$ at right side zero. Each program coordinate has a matrix row of length $`d+1`$. Its candidate entries are its disagreement bit times $`(1,w)`$. The validity row is the failure bit times the same vector. Thus $`Y=0`$ originally selects precisely the candidate words for $`(0,a)`$ and $`V(a,w)=1`$.

Make the following choices of the deterministic mask wires when printing the **common source**. In the ignored row set $`Z_1=1`$ and all other $Z$ bits there to zero. Index its columns by $`0,\ldots,d`$. As before, $D$ masks the unprogrammed value by $Z$, and $T$ masks the payload by $Z$. The payload is $`(1,w)`$ on candidates and zero otherwise. The original tests there are $`D_j+Z_j=0`$.

1. Keep all other rows. Change the ignored first-column equation to $`D_0+Z_0=1`$. Remove the other $d$ equations of the ignored row.
2. Put $`Z_1+T_0=0`$ in slot one. This is precisely the candidate test. For any $`1\le r\le d`$ also put $`D_j+T_j=0`$ in slots $`2\le j\le r`$. Use zero rows in any remaining slots to keep the original width selector.

All nonzero equations are disjoint pairs. The candidate requirement rules out the regular and spare ranks. The first column forces the stored program to be $`(1,a)`$ and the verifier to accept. Every optional equation cancels a copy of the witness bit. Consequently the new query has **exactly** the candidate ranks
```math
((1,a),w)\quad\text{with}\quad V(a,w)=1 .
```
Their original labels have only the ignored matrix row nonzero, equal there to $`(1,w)`$. This proves the disjointness and the preservation of both signed answers, including dead and flexible queries. Each such label has a regular old word and at most one candidate. The regular word always fails the new test.

The kept $`m-d`$ rows are independent. Each of the $r$ added pairs uses a different $T$ name outside the entire old support, so it adds a new direction even modulo the old rows and marker. The new rank is $`m-d+r`$ and $`\lambda=d`$. The raw projection is the full affine cube of labels with $`(1,w)`$ on the ignored row and zero elsewhere. This follows from the retained equations and its dimension $d$. At $`r=d`$ there are $m$ independent pairs with $`2d+1`$ changed header positions in each numbered trial, counting one right side and two coefficient bits per replaced pair. This cost is minimal for algebraically excluding zero and losing $d$ directions at full width with an original homogeneous system and two names per row. At least $d$ rows must change supports, and at least one right side must change since the all-zero raw word otherwise still solves both systems.

The source, marker and width stay fixed. The trials use the original sign and the same public construction throughout. As in the previous reduction, program a proper 3-CNF with prefix pins and a requested next bit. The question on the new rows is an exact public choice problem, polynomially solvable on every forced input in this family if and only if $`P=NP`$. This also explains the earlier [affine restriction](one-missing-forced-answer-among-solved-public-hashes.md#which-other-affine-questions-have-an-easy-answer). Without any direction outside the old labels and marker, every such affine choice with zero excluded was already easy.

## Where the exact probe transfer breaks

Keep the rank labels of this same construction. In the hidden model replace the verifier by a function which tests equality with an unknown $d$-bit string $s$, ignoring the entire program. Permit direct membership probes and the **complete ordered list of old ranks** at any nonzero label. The rank data include the marked bits and the public chart fields. The internal evaluation of the hidden function is private. The nonzero label can have at most one possible candidate address by its leading column and any nonzero row. Checking the validity coordinate costs at most one equality probe. The other chart checks cost none. The old affine choice questions on label and marker also have the previous regular choice rule independent of $s$, except for the missing question and its equivalents. Uniform correctness with arbitrary legal replies permits this particular rule.

Along the all-negative transcript every untested singleton can still be the true one. To stop with one answer the reader must have addressed every singleton with the opposite first bit. Equivalently, after fewer than $`2^{d-1}`$ such probes both answers are still possible on genuine forced inputs. This handles adaptive algorithms and needs no running-time promise on the empty function. The projection rule attains this exact worst case. The result is about the number of calls and grants all other computation free.

Now restore the **actual public gates**. Encode the same equality test by signed comparisons with the bits of $s$ followed by conjunction. The sign of the first comparison already gives the answer. Even if its syntax is withheld, revealing one internal comparison bit of one **extra** old word suffices. Ask the nonzero label with only the validity entry of column zero equal to one. Its only potential candidate is the original program with $`w=0`$. If that candidate is absent, $`s=0`$. Otherwise its stored first equality bit is $`1-s_1`$. Thus even replacing a list of old ranks by their complete original named lifts can invalidate the lower bound.

On general signed formulas the reader can recover the original program directly from the unaffected partner columns. It can decide the trial with the requested next bit pinned by one ordinary 3-SAT call. Even the elementary branching rule on the first true position of a remaining clause gives
```math
T(d)\le T(d-1)+T(d-2)+T(d-3)+\mathrm{poly}(\lvert a\rvert+d)
```
when the chosen clause has length three, with the last terms dropped for shorter clauses. Simplify after fixing the prefix and remove repeated literals and tautologies. This already beats the hidden-probe exponent. As stronger external upper bounds, [Liu, version 7, Theorem 6.7](https://arxiv.org/pdf/1804.07901v7#page=14) gives $`O^*(1.32793^d)`$, and [Cui, Liu and Yu, version 1, Theorem 4.1](https://arxiv.org/pdf/2611.16814v1#page=18) reports $`O^*(1.32736^d)`$. These are comparisons at the **decoded** variable count, with polynomial work on the printed instance. We do not rely on the recent preprint. Neither the public algorithms nor the hidden lower bound decide whether some public method always runs in polynomial time.

## Checks

The signed [public checker](../experiments/crossing_an_easy_public_partition_by_one_new_direction.py) retains the physical and projected inputs separately.

- On the original 31-name source it checked 16,616 systems from every affine subset of old labels excluding zero, both programs and zero through three supplementary raw tests. There were 3,286 dead and 6,793 flexible cases, 3,212 forcing zero and 3,325 forcing one. The maximum number of minority calls for losses zero through four was 0, 1, 2, 4 and 8.
- The larger chart cases used the actual paired wire equations with $`1\le d\le8`$, all added ranks and all four statuses. Each status occurred 36 times. They used the ignored program bit without printing the full CNF. The hidden two-, four- and eight-address tests exhausted the orders on the empty transcript. The eight-address case first resolved after 4, 5, 6 or 7 probes on respectively 1,152, 4,608, 11,520 and 23,040 orders.
- The signed equality subcircuit and one comparison bit were checked at 136 choices through 100 witness bits. Across all possible hidden singletons at widths two through four, the complete ordered rank lists at 9,341 nonzero labels each distinguished at most one singleton from the other possible inputs.
- For the earlier 31-name **physical** control the single program bit is active and $`V(u,w)=[u=w]`$. Therefore it flips the bit between copies. In the five original pairs change the first right side to one and pair name 25 in the second row with 10 or 6 according to program zero or one. The projected old labels are 1 and 3. The sole survivors are old rank 34 at label 3, or rank 31 at label 1. Relative to the original zero queries, positions 12, 54, 59 or 12, 50, 74 changed in each trial, counted from zero. The solver made one old nonzero call. A direct template reader used the public partner instead. Both signs and eight full trial returns passed the original verifier comparison, including rejections. This realizes the minimal three-position cost at one lost direction. The known complement here is separate from the ignored-bit preservation proved above.

The [Lean file](../lean/PublicLostDirections.lean) imports [the original chart](../lean/PublicMissingSyndrome.lean). It proves that the moved positions are nonzero and injective in the witness, the exact surviving words `exact_word`, disjointness `disjoint` and the signed equivalence `same_signed_answer`. The last uses the candidate requirement and the retained and optional equations as stated, with an arbitrary subset of optional columns. The counting step `hidden_half` takes as a hypothesis that unaddressed singletons get the transcript reply. The reduction of rank queries to membership, the transcript argument, the Gaussian elimination costs and the actual compiler are handwritten.

Clean archive checks passed with Python 3.14.2 and Lean 4.19.0. From the sibling math workspace, with a separate empty output folder $P$ supplied as a shell variable, use

```sh
lake env lean --root=../pnp/lean --trust=0 -DwarningAsError=true -o "$P/PublicMissingSyndrome.olean" ../pnp/lean/PublicMissingSyndrome.lean
lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --trust=0 -DwarningAsError=true ../pnp/lean/PublicLostDirections.lean' sh "$P"
```

`nonzero` uses no axioms. `independent` uses `Quot.sound`. `copied`, `exact_word` and `disjoint` also use `propext`. `same_signed_answer` and `hidden_half` use those two and `Classical.choice`. No unrestricted reader error follows here. A proof using the probe bound would still have to replace the missing indistinguishability step with a constraint on computation **from the public formula itself**.
