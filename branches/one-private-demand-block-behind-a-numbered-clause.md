# One private demand block behind a numbered clause

**A fixed-width SAT print carries the row-query lower bound.** Reading one clause returns all three variable names and signs in order. On the [anchored family](one-private-multiplier-per-normalized-demand-row.md) at `8eecf77f3`, deciding satisfiability of this print with worst-case error at most a third costs $`\Omega(D)`$ classical or coherent clause queries. The physical upper bound here is $`2sH=O(N)`$ reads followed by unrestricted computation. A single changed secret leaves all unsigned addresses fixed.

This is a new layout of the base signed clauses. The [earlier emitter](one-private-multiplier-per-normalized-demand-row.md#verification-and-the-numbering-obstruction) admits a packet count change from 3,665 to 3,678 on the very same five check rows. The lower bound below makes no assumption about how to find a clause in that older stream.

## Filling the zero coefficients

Keep the [two-bank assignment and affine signals](choosing-a-protected-marker-in-two-affine-demand-kernels.md#actual-clauses-and-the-two-separate-field-trials) and the [fixed selector header](one-fixed-pair-of-demand-matrices-for-all-formulas-of-a-size.md). At each of $N$ groups keep its ordered 133 signed site names. Two banks inject sixty distinct tokens apiece into opposite polarities. Thus exactly the integers $`60\le T\le73`$ occur as the number of true signed sites. The coordinate $`w=T-59`$ runs from one to fourteen. The two prescribed residues determine such a coordinate uniquely just when they are not both zero.

Append the negative and then the positive literal of the same constant-zero header name to the group. Its 135 bits have sum $`T+1`$, congruent to $w$ at both primes. Complementing all literals gives the negative contribution. Use the same copy count $L$ in each coefficient slot at prime $q$, either $`L=q-1`$ or $`L=q`$. For coefficient $c$ put the positive copies first, numbering

```math
          p=((c+L)2^{-1})\bmod q,\qquad 0\le p\le q-1 .
```

Follow with $`L-p`$ negative copies. Their total is $`(2p-L)w=cw`$ in the field. For zero, the short layout uses one positive and one negative at three, two of each at five. The long layout uses only negative copies. The short length is optimal **among fixed counts of whole copies modified only by a sign**, since the count of positive copies allows at most $`L+1`$ different residues.

Keep the $q$ initial signals. The first has neutral bit $`o=\mathbf1_{q=5}`$, replaced by the header switch when applicable. Of the rest, put $`(-y-o)\bmod q`$ true signals first, for public neutral right side $y$. This gives the original marker, frozen and clause-activation equations. Split into successive runs of forty signals with the last possibly shorter. Each intervening link contributes $q$ fresh bits at the earlier packet and their complements at the later one. Their combined sum vanishes. Conversely a running residue can always be canceled by choosing the required number of true outgoing bits. The last packet succeeds exactly when the whole row balances. Apply the original torus flow completion separately on each packet. Repetitions are legitimate because every literal clause of the packet has at most one shifted input position. All other variables in that clause are private or the separate fixed name 3.

Consequently every original pair covering all coordinates gives a full assignment by choosing the indicated positive sites, filling the banks, and solving the links and flows. Every satisfying word gives the two affine solutions and the same integer coordinates in reverse. This preserves old honest words on every draw and all earlier query offsets. It preserves the ranks and support of the **affine** checks. No assertion of equal numbers of private fillings is needed.

## Public decoding of an address

Count clauses and slots from zero and SAT variables from one. The [reader](../experiments/one_demand_block_per_numbered_clause.py) obtains public dimensions, neutral right sides, the positional shuffle and the selector settings. It has no matrix of private entries. The following accounting includes the two possible pin conventions.

* Each row at $q$ has $`B=q+135LN`$ signals, $`J=\lceil B/40\rceil`$ packets and $`q(J-1)`$ link names. Each packet has $u$ slots including its links. The three possible lengths are $`40+q`$, $`40+2q`$ and $`B-40(J-1)+q`$. The template counts are below. Use the prime-specific $J$ and lengths in every sum.
* Write $A$ for all link names together, $n$ for the number of marker choices and $M$ for the number of activation bits. The last initial name is $`133N+6`$. Links come next in prime, row and packet order, then $`5n+M`$ header controls. The first header part has $`10+A`$ clauses including one tautologically satisfied row per link under the fixed header. Round this part up to even. Add $`8n+b(3n+M)`$ clauses with $`b=1`$ for single pins or $`b=4`$ for balanced pins. Round that part up to even too, each time repeating the first invariant clause when needed.
* Private packet names and clauses follow in order. The final banks per group consume 31,680 names and 549,900 clauses. Each of two banks has sixty runs of 659 clauses on 264 new variables apiece, then 133 exclusions for each unordered pair of runs. No bank or header address depends on a coefficient.

| Prime | Clauses in one packet | Fresh names in one packet |
|---|---:|---:|
| 3 | $`4800+10u`$ | $`900+3u`$ |
| 5 | $`27200+34u`$ | $`2400+8u`$ |

The counts follow by enumerating the constant templates. For fixed prime and length, lookup gives the private-name offsets, shifted slots and signs. After the first packet, divide the remaining within-row address by the middle size up to the final packet. The same arithmetic gives the starting private name. Skip incoming links before dividing a signal index into its group, copy and literal. The only call to the coefficient source, if present, determines that copy's sign. The templates have exactly $`2q`$ occurrences of each shifted slot in distinct clauses. Thus changing one copy changes exactly $`270q`$ signed clauses and zero unsigned addresses.

With $`\Theta(N)`$ rows per field, both total names $U$ and total clauses $C$ are $`\Theta(N^2)`$. Use $`\lceil\log_2 C\rceil`$ input bits and three fields of $`1+\lceil\log_2(U+1)\rceil`$ bits for the answer, one sign bit per name. Out-of-range queries return zero. This costs $`O(N^2\log N)`$ printed bits. A literal text format with variable byte length for the sign is outside this convention. The reader may precompute the public site permutation, signs and switches in polynomial time. Quotients, table access, coefficient computation and reversible workspace are polynomial as well. No constant-time quantum memory preparation is assumed.

## Which decision costs queries?

Use the two bounded-tape laws of the [normalized comparison](one-private-multiplier-per-normalized-demand-row.md#which-computation-is-charged). There are $D$ blocks of length $m$, $`N=Dm`$, upper symbols of dimension $`s=99m/100`$, $d$ original blocks, degree parameter $K$, and $`H=D-d-K-2`$ private ternary multipliers. The quinary side is public. Fix the all-active inconsistent source and the first question. On the independent draw, except with probability at most $`3\cdot2^{-9N/10000}+2^{-N}`$, neither marker extends. On the planted draw both extend except with probability at most $`H/3^s+2^{-96N/100}`$. The decision here asks whether the **enlarged signed SAT instance** has an assignment. The original source is fixed throughout. An operation that need only identify a uniquely forced mark has no obligation to distinguish the typical cases.

The public data together with any $`t=K-d`$ private multipliers have identical laws. By the address calculation one reply is a deterministic function of public data and at most one such multiplier. This gives identical adaptive classical transcripts through $t$ calls. For binary XOR response in superposition each oracle matrix entry is a linear combination of single-symbol indicators, also when the index controls header settings. The [polynomial argument](how-many-joint-block-reads-can-miss-a-false-cover.md#query-consequences) gives identical average acceptance through $`\lfloor t/2\rfloor`$ coherent calls. This is a direct argument about the clause oracle. Simulating it with a separate multiplier oracle can cost two calls to compute and erase the symbol. No inverse call is assumed free. Since $`t\ge D/256`$, the separated satisfiability probabilities prove the bound.

To recover a scalar coefficient at three, query a designated occurrence of the last constant in each of the first two copies. The public template signs reveal their orientations. There are at most two positive copies in either convention. Now take one residual digit row of a private block $i$. Fix one public old-zero interpolation anchor $j$. Among its $m$ raw coordinate columns select $s$ on which the upper projection $V$ has full rank. Restricted to these columns the dependence on $`a_i`$ is the chosen digit of

```math
                  -a_i\,\ell_j(\alpha_i)\,a_j^{-1} V ,
```

up to a known additive row. Here $`\ell_j`$ is the Lagrange basis polynomial on the public anchors. It is nonzero at the distinct private point. Two different multipliers differ by an invertible multiplication map on the upper field, so some projected vector separates them in the chosen digit. Invert the resulting square base-field system. This uses $`2s`$ clause calls per private block, followed by arbitrary offline computation. It gives no polynomial-time algorithm for deciding the recovered instance.

## Checks

```sh
python3 -B experiments/check_private_blocks_on_a_fixed_signed_clause_layout.py
lean --trust=0 -DwarningAsError=true lean/FixedSignedCopies.lean
```

The [controls](../experiments/check_private_blocks_on_a_fixed_signed_clause_layout.py) at `55878d07e` compare the direct address computation with separate sequential emission at `81a378afd`. They check all forty terminal lengths and the interior length at each prime. Each one-group instance has two rows at either prime. The first coefficients are the indicated ternary value and quinary one. The second coefficients vanish. The short case also activates a header bit canceling the second ternary right side. Deactivation makes both marks impossible.

| Layout | Variables | Clauses | Changed from one to two | Changed from one to zero |
|---|---:|---:|---:|---:|
| Long with single pins | 149,692 | 1,647,022 | 810 | 1,620 |
| Short with balanced pins | 124,445 | 1,430,980 | 1,620 | 810 |

All three streams per layout agree on every unsigned variable. At the first mark the nonzero alternatives give coordinates five and ten and zero admits none. At the second mark both nonzero cases give six and zero permits one, six and eleven. Ten full assignments across the two layouts pass all clauses, taking eleven in the multiple-choice cases.

For the scaled 156-block fixture the first private change affects 1,025 coefficients of rows 1015 through 1019 at three. With short copies each of these rows has 11,584 packets, unchanged. The whole layout has 98,668,200,097 variables and 936,120,279,972 clauses. Probing the changed coefficients gives 1,394 reversed copies, hence 1,129,140 signed edits. The long layout has 17,375 packets per such row and 1,079,730 signed edits. At each length 530 different numbered calls recover all 53 private symbols. This test computes counts and requested clauses only. The full scaled file was never expanded.

[Lean](../lean/FixedSignedCopies.lean) checks `counts`, `tooShort`, `signedSum` and `links` under Lean 4.19 with trust zero and at most `propext`, `Classical.choice` and `Quot.sound`. Template inspection, the lift, the probabilistic comparison and query bounds are separate computational or mathematical arguments. This settles the address issue on base clauses only. Later occurrence regularization, anonymous projections and an unrestricted computation lower bound are separate questions.
