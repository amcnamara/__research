# What the old clauses still allow at every measured address

December 17, 2026. BIAS, family 947, r1876. Working proof.

**A consistency score can lose its entire signed gap on the actual two-word problem.** Fix the [odd-power generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $c=1$. Clamp the outer guard to zero. Test a proposed address by asking whether the resulting proper signed clauses survive polynomial calculus through degree $d$. On the old sources below, except with probability at most $`m2^{-k^2}`$, every address survives. This holds simultaneously in every field, for growing $d$, even on the same clauses under extra trials fixing old positions. In the latter test the survival answer is precisely that of the old formula with those extra trials **alone**. Both answers may then be negative.

The obstruction is already present before adding the outer guard. The old source is proper and has one genuine solution. Its unconstrained part can include arbitrary uniquely satisfiable clauses. The proof does not replace the real address by a solution to false clauses. It bounds how much a specified test can tell those settings apart. The test can be charged as a polynomial computation at fixed degree, for example over the binary field. Allowing the full answer as an oracle for larger degrees only strengthens the limitation.

## The missing observation

The [direct comparison](../metrics/2026-12-17-rp-gap.md#the-exact-comparison) uses the difference between the score at the true aggregate and the score at an independent uniform aggregate, with the same public data. The generator has $`t=26k`$ measured bits and $`R=(s+2)t`$ individual rows. Their right sides are unknown. Just imposing the proposed right sides on the aggregate rows does not give the random-sign refutation hypothesis of [Basu, Lin and Manohar, v1, Theorem 3.1](https://arxiv.org/pdf/2611.08114v1#page=12). With full row rank every vector of signs fits exactly. Changing offsets in private XOR chains and computing forward does not fix this problem. The original dense row widths also exceed the constant-width regime of that theorem's stated polynomial time bound.

Looking at a satisfied old triple gives a real marginal statistic. Take signs so that a forbidden assignment makes all three signs positive. The product of one plus each sign is zero. Consequently the mean of the **negatives** of the seven nonempty sign products is $`1/7`$. But a fixed nonempty product takes both values on the seven legal assignments. Even the same clause can be included in proper unique sources realizing each such assignment by pinning its three positions. A sampler depending only on that clause and the chosen subset cannot have positive conditional agreement bias on both completions. See the [independent masking checks](../experiments/peeling_the_clause_subsets_from_address_measurements.py) at `1f846c328`. I test the stronger use of the whole old instance below. I do not import a recovery conclusion from the marginal.

## The old instance

Use $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$ old positions and $`W=R+k^2`$. Let $B$ and $N$ grow. We will use $B$ disjoint blocks. The following parameters leave ample room for all large $k$.

```math
 B=N=\left\lfloor(n/(32W))^{1/3}\right\rfloor .
```

Each block contains the [three-matching pigeon formula](what-a-rejected-prefix-proves-about-the-unfinished-clauses.md#a-live-source-hiding-an-impossible-branch) $P$ on $N$ holes and $`N+1`$ pigeons, with functionality and no onto axioms. That note gives the existence argument and the following choice of one collision. The assignment $e$ using the identity matching and sending the extra pigeon to zero violates just the binary collision $C$. Write $a$ for a new activation. Replace $C$ by $`C\lor a`$. Require $e$ when $a$ is true. Also require every filler bit of this block to be zero when $a$ is true. Those are individual implications. There are no other requirements on the fillers.

Impossibility of $P$ forces $a=1$. Thus the complete block is unique. At $a=0$ it leaves precisely $P$ and the fillers are free. The construction also takes a disjoint proper unique payload $H$ on up to $`BN`$ old variables. For every short clause use all sign paddings on enough distinct spare names within the block. Summing the violation polynomials recovers the short clause at degree three. Multiplying by the padding factors recovers each padded clause within that degree. One can use this simplification for physical gates as well.

A slot consists of one nonfiller, then one run of $W$ fillers from each block. For a block-owned nonfiller put its own run first. Include every nonfiller exactly once. Put an additional complete set of $B$ runs at the end. There are at most $`BN+B(3N+4)`$ slots, each of length $`1+BW`$. The extra $`BW`$ positions also fit. Append any spare positions to the first filler run as additional fillers of its own block. This specifies an order for the old chains. The eventual permutation and signs of the whole printed file are arbitrary.

Choose the expanding graphs from the cited construction. Their unique-neighbour expansion is at least $`4/5`$ through $`u=\lfloor\gamma N\rfloor`$ for an absolute $`\gamma\gt0`$. The left degree is three. By [Mikša and Nordström, Theorem 5.8](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38), $P$ has no polynomial calculus refutation in the following range over any field.

```math
                     3\le d\le 2u/15.
```

For the $R$ raw measurements let $E$ mean that **each** designated run spans all $R$ binary coordinates by its columns. Each nonzero linear combination of rows vanishes throughout one run with probability $`2^{-W}`$. There are fewer than $m$ runs. Thus

```math
                  \Pr[\neg E]\le m(2^R-1)2^{-W}\le m2^{-k^2}.
```

No conditioning on the true word, the late promises or a successful test enters the estimate. It concerns the generator law. Deliberately chosen coefficients need not pass. All conclusions on $E$ are simultaneous for every permitted choice of the later data.

## Removing a factor from a mixed proof

Use squarefree Boolean polynomials as functions on the Boolean cube with values in the chosen field. Work in the space of degree at most $d$ with the input violation polynomials, arbitrary linear combinations and multiplication by a variable when the parent has degree at most $`d-1`$. Products can then be reduced using the Boolean equations without leaving degree $d$. Conversely ordinary formal proofs evaluate to proofs under these rules. The parent in a nonzero formal multiplication has room before reducing squares. Across any signing, a complemented variable just costs multiplication and subtraction.

We will transfer a proof into two disjoint systems on assignment spaces $A$ and $D$. In each factor let the lines be its degree-capped closure and the low space consist of all polynomials of degree at most $`d-1`$. Suppose the substituted input lines are available separately on either side, or zero. A wire may be a sum of terms each affine in the first argument times affine in the second. This permits a product between arguments. A substituted parent with room to multiply stays low in each argument separately. If the constant one is unavailable as a line on $A$, every conclusion depending just on $D$ must already be available there.

Here is the argument for arbitrary cancellation and reuse. Take any weights $p$ and $q$ annihilating the two line spaces respectively. Each substituted proof line $f$ satisfies

```math
                     \sum_{x\in A}p_x\sum_{y\in D}q_y f(x,y)=0.
```

The claim holds initially and under linear combinations. For multiplication on the first side the inner sum, as a function of $x$, belongs to the first line space by separation against all $p$. It is low by linearity. So its allowed product still belongs to that space. Interchanging the sums proves the rule for the other side. A product with a factor from each side works in succession since multiplying on the first side does not increase degree on the other. At the conclusion choose $p$ with nonzero sum by separation from the constant one. Then the conclusion pairs to zero against every $q$, as required.

[OldAddressProjection.noNewLines](../lean/OldAddressProjection.lean), `f47e55d98`, proves this implication for a restriction with the stated axioms, multiplier and room hypotheses. The proof uses finite duality on evaluations. It generalizes the [binary degree-three projection](how-many-independent-parities-can-rule-out-one-missing-colour.md) without requiring a normal-form map as input. It does not establish expansion, check the printer or assume a genuine solution on $A$.

## The literal substitution

Fix any list of old bit trials touching fewer than $B$ blocks. It may fix arbitrarily many payload bits. Choose an untouched block $j$. On its variables take the zero activation and the unfixed graph variables of $P$. Fix fillers outside $j$ to their prescribed values if tested and to zero otherwise. A tested bit can always be substituted into a ternary clause at cap three by multiplying its unit by the other factors. Setting an untested filler to zero just drops all its own implications. Thus the resulting retained old instance on the remaining variables uses only lines available from the original old instance with the trials. It may be inconsistent. Conflicting units are immediate.

For clarity, the graph variables in the other blocks and all the payload variables can remain formal. At a slot the incoming $R$ raw readings are constant. Before the run belonging to $j$ they change by a constant vector and a vector times the slot bit $x$. All the other filler contributions in that slot are known constants. To impose any prescribed constant exit vector we need the contribution $`b+cx`$ in binary arithmetic for two fixed vectors $b,c$. A matrix $U$ on the $j$ run has full row rank on $E$. Choose preimages $v,w$ of $b,c$ and use the bits of $`v+wx`$. Each bit and every intermediate raw prefix is now constant, $x$, or its complement. This is a literal substitution even in odd characteristic. The final complete runs allow arbitrary terminal values by the same argument.

Use any raw answers summing to the proposed measured bits. Set the outer guard, its variables and all markers to zero, or just remove that construction and use zero markers. Evaluate the sums, powers, address change and all later gates. The later raw chains have zero coefficients on old positions and old prefix names. Their values are constants. Either endpoint of the array works even at a repeated reading. The first high-list premise on a promised print makes the endpoints distinct for every proposal, since the group totals of the changes are nonzero. Give every alias its defining value, then apply the arbitrary physical renaming and polarities. For an XOR triple even a repeated surviving variable creates no new constraint. The substituted violation vanishes on the Boolean cube and its reduction uses at most degree three.

The only nontrivial lines left are the retained old system and $P$ in $j$. The preceding lemma removes $P$. Hence every projected line on retained nonfiller variables already follows from the old system with the trials. The reverse inclusion is by using the old clauses. In particular **refutability is identical for every proposal**, whether or not any true word extends the extra trials. This includes testing the original raw answers individually and conditioning on both recomputed endpoints in two copies sharing all common inputs. The same argument works with no private core whatsoever.

Let $g$ be any bounded score using the proposed address only through these answers. All computation using the printed input itself may be held fixed during this comparison. Adaptive calls and postprocessing with coupled coins give identical results on $E$. In the notation of the [matched experiment](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress), the bound for $`|g|\le1`$ is

```math
                      |\Delta|\le 2m2^{-k^2}.
```

There is no multiplication by the number of old trials. The same bound holds for comparing a coupled pair of labels by any bounded test of the answers. For the single survival bit without extra trials the gap is nonnegative and at most $`m2^{-k^2}`$. Conditioning on a generator event of probability at least $p$ instead would cost at most a factor $`1/p`$. These estimates concern a real address in the same experiment as the independent proposal, including the true old solution. The proofs of nonrefutation at false proposals do not give solutions there.

If the procedure also uses the proposed address directly, the narrower statement is an oracle replacement. On $E$ the same transcript results from testing the old system without adding **any** measurements to the old trials. The difference between the two signed gaps is at most $`4m2^{-k^2}`$. A score using the address and clauses in other ways could have an entirely different gap.

## What if one probes a private wire?

Over the binary field there is a stronger exact comparison. First simplify all complete short-clause paddings. Regard an old position as belonging to a block if it is a filler, graph bit or activation of that block. A transition of a private chain belongs to the old position it reads, even at coefficient zero. The names of copies can be replaced by their originals.

For one block $j$ delete its old clauses and cut its transitions from the $R$ chains. More precisely, delete the gates in each of its runs, including the immediately preceding nonfiller step when that position belongs to $j$. Retain the entrance and exit variables of each cut interval even though the exit no longer has a defining gate. Delete its intermediate variables. Keep all other clauses. Ask for any projected consequence or add any additional test equations on the retained positions within the stated degree cap.

**The binary line space on those positions is unchanged.** Inclusion from the cut system is immediate. In the other direction take the zero activation and $P$ of $j$ as above. The required filler contribution now has *variable* entrance and exit values. A binary right inverse gives affine forms for all needed fillers. Every intervening prefix is affine, even when it uses variables from both systems. The mixed proof lemma applies. In particular the program may expose many raw prefixes and fix their values in a wrong trial. No consistency assumption on these observations is needed.

Here are two ways to use the cut.

- For one early signed probe, choose $j$ avoiding the probed old name or the transition defining the probed prefix. One probe excludes at most one block. In the last group of runs an exit from $j$ can take any value. By adding constants from that exit to the end of an unobserved share in each changed aggregate we can change the aggregate arbitrarily. This is a literal isomorphism on the retained chain equations. Toggle the corresponding partial sums and copies. If the probe itself is on a sum missing some share, choose an absent share. A sum including all shares is already the aggregate since the marker is zero. With the aggregates fixed, substitute all the deterministic later gates and either consistent endpoint. The forward restriction gives a proof on the retained early system whenever there was a refutation. In the other direction the early system is a subsystem. The tested value is thus accepted at every proposal or at none. A probe directly on an aggregate or on a later computation can of course distinguish its *proposed* value.
- For several early probes avoid all their old and transition owners. Keep the prescribed true or false values, or any additional constraints on the probes. The argument applies to every shift of the free exit vector fixing these probes. For instance, if there is an unobserved share in each changed bit, with no observed partial sum downstream of its changed answer, the same comparison holds. Observations constraining all answers to a bit can reveal it directly.

With no probes on internal prefixes there is no ordering requirement in the binary version. Simply remove the entire defining chains, retaining all raw answer names. Solve for the fillers of one unused block from their full-rank matrix, leaving every other old bit untouched. This is an affine restriction for **any** old-coordinate order, since a prefix of a binary affine computation stays affine. The rest of the proof is unchanged. A varying order based on arbitrary changes to the coefficients need not preserve the rank hypothesis.

## Two signed checks and their scope

[The test](../experiments/checking_the_old_clauses_under_every_proposed_power_address.py), `1f7a5a76c`, uses the [reduced calibration printer](../experiments/checking_eight_equal_gains_on_the_signed_public_diagonal.py) at `f54ad2515` with the same four protected steps and the smaller private core. There are five measured bits with five shares each. One old block suffices for testing the unconditioned score. Both actual words pass every signed clause on each file. There are 1,236,892 names and 5,118,666 clauses per file.

| Row construction | Old seed and signing | Physical name for the positive outer guard | True aggregate in integer order | Largest number of graph variables in a substituted name |
| --- | ---: | ---: | ---: | ---: |
| Paired columns | 37 | $-440882$ | 6 | 1 |
| Independent columns | 38 | $-23740$ | 4 | 22 |

The paired control duplicates the coefficient of each graph bit immediately afterward on a filler. Ten terminal fillers have full rank on the five *aggregate* rows. This suffices for those literal substitutions, a smaller requirement than the growing construction. The independent control has full rank on the 25 individual rows across its fillers and uses the binary version. The test computes all 32 proposals and both endpoint substitutions at once. It checks the image of every actual triple by enumerating the span of the three-bit columns of its coefficient matrix, including shuffled padding and copies. Exactly the same 69 clauses on 27 graph bits remain each time. Their dynamic binary cubic closure has rank 2,930 on 3,304 columns and misses one. Thus the fixed cubic consistency score has gap zero on each of these two prints. Replacing the graph by the next order in the script gives a cubic refutation, a check against applying the asymptotic lower bound at arbitrary small sizes. Neither print is used as evidence for the growth rates of the full generator.

The degree cap, the sampling law and the trial restrictions matter. For example, forcing the activation of **every** old block makes its graph and fillers explicit. With a trivially pinned payload, this already fixes the address. An algorithm reading the clauses can recognize this example by using information outside the proposed test. Nothing here rules out searching for the two words, changes the required advantage on every genuine pair, or settles either direction of the class comparison.

For reproduction use Python with `python3 -B experiments/checking_the_old_clauses_under_every_proposed_power_address.py --full`. For the projection lemma use Lean 4.19.0 with Mathlib v4.19.0 on the import path and `lean -t0 -DwarningAsError=true lean/OldAddressProjection.lean`. The three axiom reports list `propext`, `Classical.choice` and `Quot.sound`.
