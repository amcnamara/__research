# Choosing many integer lifts before the first public pair

[A fixed matrix outside the graphic cases](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md) still permits recovery of the original Boolean formula from the signed clauses. Arbitrary activation of its center shifts gives the full SAT search problem, with the same signed pair counts throughout.

At prime thirteen, the [previous unique-lift procedure](a-first-public-pair-after-many-forced-changes-to-the-middle-planes.md#why-the-prime-matters) can encounter two legal integer demands at one vertex. On its balanced example there are four candidate vectors of lifts and only two have total zero. Trying both already solves that example.

Here a linear number of vertices have two choices. The [public reader](../experiments/choosing_the_prime_lift_before_the_first_public_pair.py) constructs a verified address pair, deterministically in polynomial time, on a growing family where essentially half those vertices must switch. There are exponentially many candidates after testing the total, even if opposite adjacent demands are paired first. On both this family and its negative companion, **every individual pair choice** still has a feasible flow if all other paired choices are relaxed to intervals. A single changed ternary table makes the second input unsatisfiable.

## Which step is new

Grant the [signed unit recovery and graphic test](a-first-public-pair-after-many-forced-changes-to-the-middle-planes.md#recovering-the-divergence-equations), [sparse enumeration of possible charges](sparse-clock-periods.md#sp-search-complete-exact-face-periods-and-integrate-the-word), the ordinary binary implication graph and [integer flow with fixed demands](https://msp.org/pjm/1957/7-2/pjm-v7-n2-p04-p.pdf). The question is how to **choose** a large number of the hidden integer representatives from the original SAT print. Known general existence guarantees for modular orientations have connectivity conditions. For comparison, an edge carrying an integer from $-2$ to 2 is equivalent to orienting four copies, with its signed amount equal to half the excess in its forward direction. The graph below has degree 16 after copying. [Lovász, Thomassen, Wu and Zhang, Theorem 1.12](https://math.wvu.edu/~cqzhang/Publication-files/my-paper/JCTB-2013-3-flow-LTWZ.pdf) requires edge connectivity at least $3k-3=36$ at $k=13$ for its uniform boundary conclusion.

The input gives signed triples and the public bit. Use the one-hot groups and hidden affine coordinates from [the five-plane construction](pinning-linear-sized-records-before-the-first-public-pair.md#central-equations-on-unlabelled-letters). Each ternary table admits five consecutive residues in its own affine coordinates. The window scores and the normalization of the common step up to sign still work at thirteen. Recover stars from the signed four-row dependencies, orient the graph and verify rank as in [the earlier reader](../experiments/recover_noncentral_prime_offsets_from_received_signed_dependencies.py). Write $B$ for the resulting incidence matrix. In the normalized system the residual problem asks for
```math
                 Bf\equiv b\pmod {13},\qquad f_e\in\{-2,-1,0,1,2\}.
```
The graph has degree four. For each vertex list all representatives of its residue in $`[-8,8]`$, at most two. Negating all charges and flows makes no difference.

Enumerate connected sets of one through four vertices. For each with at most two ambiguous vertices, try their possible lifts. Forbid a setting if its integer divergence sum has absolute value greater than twice the number of leaving edges, counting both directions. Zero-variable failures reject. A forbidden singleton or pair is a unit or binary clause. Propagate implications, ruling out a literal if it implies its opposite. Empty lists reject. If $a$ vertices are still undecided and $`2^a\le2n`$ for graph order $n$, try each remaining vector by the previous exact integer flow, back-substitution and complete SAT check. Otherwise decline.

All pruning is necessary for a feasible flow, so this is complete on the recognized instances with that bound on the residual choices. Connected sets have constant size. The graph, implication searches, final enumeration and affine operations take polynomial time on both signs. An unrecognized input obtains no guarantee beyond this clock and the final check. The test uses neither an ordering of the cycles nor their locations.

## The growing input

Take $`r\ge1`$ strips, each of odd length $`q\ge7`$, with $`13\nmid rq`$. Let $s=6r$ and $n=sq$. Use the [same circulation columns](a-first-public-pair-after-many-forced-changes-to-the-middle-planes.md#an-unbounded-family-of-full-rank-systems) on vertices modulo $n$, with $`H_i:i\to i+1`$ and $`V_i:i\to i+s`$. The graph is connected. It has $n+1$ independent columns after merging the two opposite faces with coefficients one and two. Indeed, the $`V_i`$ coordinates in a dependence of faces still force all consecutive face coefficients equal. The totals over each direction still detect the two additional columns because $`13\nmid n`$. As $`n/2>2s`$, every row still has its own scope of three groups.

Here the $`V_i`$ form $s$ cycles. To verify the star test again, a cut with no $`V_i`$ crossing is a union of full columns. A nontrivial such set has at least $2q$ horizontal edges crossing. Otherwise at least two edges in each direction cross. Exactly four would require a single interval in the $H$ order. As before, the number of crossing $`V_i`$ at interval length $j$ is $`2\min(j,n-j,s,n-s)`$, which gives four total edges only at singleton cuts. Thus the signed four-term relations are exactly the vertex stars. The change from a single vertical circuit preserves acquisition.

Lay out $q$ rows of $s$ vertices. A strip comprises six consecutive columns $E,C,A,B',D,F$. Write the following demands in a row. Here $B'$ names a column, distinct from the matrix $B$.

| Row | $E$ | $C$ | $A$ | $B'$ | $D$ | $F$ |
|---|---:|---:|---:|---:|---:|---:|
| Z | −2 | 3 | 5 | −5 | 1 | 0 |
| P | −2 | 4 | 5 | −5 | −4 | 2 |
| D | −2 | 1 | 5 | −5 | −3 | 2 |
| R | −2 | 3 | 5 | −5 | −3 | 2 |
| T | −2 | 4 | 5 | −5 | 1 | 0 |
| U | −2 | 3 | 5 | −5 | −4 | 2 |

On YES take the cyclic row string
```math
             \mathrm{ZPDP}\,(\mathrm{RP})^{(q-7)/2}\,\mathrm{DPZ}
```
on every strip, with independent rotations allowed. On NO replace the initial ZP of one strip by TU. Both totals are zero.

To write the public formula take the successive prefix sums of these demands along $H$ as offsets on the horizontal edges, with zero vertical offsets. Their divergence is the required vector. For NO use the YES prefixes and increase the vertical offset from the first $C$ site to the second by one. This gives exactly the stated TU change. Thus only one table changes. With the coefficient matrix $M$ from the circulation columns, use targets $Mw+z$ for arbitrary $w$ and these offsets $z$. This step needs no feasible bounded flow. It merely prints the allowed five consecutive residues around each target. For a word $x$, take $f=Mw+z-Mx$. Since $`\mathop{\mathrm{im}}\nolimits M=\ker B`$ over the field, any successful flow lifts back. The public chart may use the opposite sign convention. The Boolean signs and labels may be scrambled, and the unary and pair inventories agree across the two prints.

## Forcing the choice around a cycle

Only $A$ and $B'$ admit alternatives at these residues. At one row their demands are
```math
                 5-13u,\qquad -5+13v,\qquad u,v\in\{0,1\}.
```
They are adjacent. Six exterior edges permit absolute total at most twelve, forcing $u=v$. Call this common choice $`u_j`$ at row $j$. Total balance alone would permit $`\binom{2qr}{qr}`$ choices. Even after making all these identifications the total still permits every one of the $`2^{qr}`$ vectors. The nearest solution and the all-switched solution both fail.

Consecutive $A$ sites cannot both switch, since their total would be $-16$ at a pair of capacity twelve. When two consecutive $C$ entries sum to at least seven, the two $A$ sites also cannot both stay at five. The four vertices on the corresponding square would require at least seventeen with eight boundary edges. Likewise two $D$ entries summing to at most minus seven exclude two unchanged $B'$ sites. For clarity, if the latter test is used, its binary clause acts on the lower variables and the pair equalities transmit it to the upper ones.

The two tests together cover every consecutive pair in the YES string except the closing ZZ. In particular the small $C$ entry of row type D is flanked by rows where the lower test applies. On NO the TU substitution preserves all these tests and adds the closing one because the last Z and first T have $C$ sum seven.

Thus every nonclosing pair must alternate. Since $q$ is odd the endpoints agree. The closing pair cannot both switch, forcing both to stay. Only the pattern $`u_j=j\bmod 2`$ in the displayed order is possible. Its closure on NO is impossible. Implication search suffices because assigning a switched endpoint forces the same value around the entire path and contradicts the closing prohibition. Every other wrong literal implies the same conflict and then its own opposite by the reverse contrapositives. On YES exactly $(q-1)r$ of the $2qr$ ambiguous vertices must depart from their nearest lifts. Bounded exceptions and a strict two-color alternation around every adjacency both miss.

[The Lean file](../lean/PrimeLiftCycle.lean) checks the pair equality, the use of either square to force a complementary pair, the alternating path at length $2k$ and the closing contradiction. Its inputs are the displayed numerical inequalities. This is ordinary binary implication once those constraints have been extracted. A 2-SAT solver on the same clauses can do the same forcing.

### Realizing every positive strip

Use zero flow between strips, including at the horizontal wrap. The following internal assignment verifies existence. List the five horizontal amounts in column order, positive to the right.

| Type | $`E\to C`$ | $`C\to A`$ | $`A\to B'`$ | $`B'\to D`$ | $`D\to F`$ |
|---|---:|---:|---:|---:|---:|
| Z | −2 | −1 | 2 | −1 | 0 |
| P | −2 | 2 | −2 | 2 | −2 |
| D or R | −2 | 1 | 2 | 1 | −2 |

All P rows switch. Between each P row and its two cyclic neighbors, send two units into $A$ of the P row from each neighboring $A$, and two out of its $B'$ to each neighboring $B'$. Finally, on column $C$ send two from each end Z to its inward D through the intermediate P. All unused vertical edges carry zero. The resulting row divergences give the first four lines of the demand table with $5,-5$ changed to $-8,8$ exactly at P. This also works at $q=7$, where the two D rows are distinct.

## A continuous test with every single choice prescribed

For comparison give the continuous test even the pair equalities $u=v$, with one shared real parameter between zero and one per row. Each time prescribe **one** such parameter at either zero or one. All these LP tests are feasible on both inputs. Repeatedly deleting switch values that fail this test therefore deletes none. This relaxation does not additionally insert the integral binary consequences of the capacity inequalities.

Here is a finite certificate for all lengths. With demands initially unchanged, enlarge the capacity from $A$ to $B'$ from two to fifteen at free pairs. Any excess over two can be subtracted from that edge while moving the same excess divided by thirteen into the shared parameter. Conversely any relaxed choice can be absorbed in this capacity. At the prescribed pair keep capacity two in each direction and set the two demands exactly. The [certificate checker](../experiments/check_signed_prime_lifts_on_odd_cycles.py) verifies ordinary integer flows, capacities and divergences before and after this conversion. All patch boundaries have zero external flow.

* At lengths seven and nine use the whole cyclic strings on each sign and every single prescription. These account for 64 certificates.
* For $`q\ge11`$, if the prescribed row is within the first four or last four positions, use `RPDPZZPDPR` or `RPDPZTUDPR` centered at the closure. This is a ten-row path. Each of its eight interior positions admits either prescription on either sign, giving 32 certificates.
* Otherwise take the three-row path centered at the prescribed position, `PRP` or `RPR`. The four tests at their centers cover both values. Place the disjoint six-row path `DPZZPD` or `DPZTUD` at the closure without a prescription.
* In both path cases fill all unused rows by independent P and R patches. The two six-row paths and the two singletons give the last four certificates. They also fill strips with no prescription.

These 104 checks are independent of the length and number of strips. The single prescribed values extend over the whole graph by concatenating their patches. The impossibility on NO uses **joint** choices in the integral problem.

## Verification and limits

On the earlier 134,160-clause order-thirteen example the direct four-choice scan and this solver both succeed. It is a control for reuse. The seven growing checks range from one strip of length seven to three of length 23. In the last case the receiver obtains all 138 ambiguous choices or detects the contradiction on 414 vertices. These larger tests use the linear rows.

For one seven-row strip the [literal replay](../experiments/check_signed_prime_lifts_on_odd_cycles.py) starts with each of two scrambled 117,402-clause inputs on 992 Boolean names and 28,054 signed cross-group pairs. Both older readers decline both. Only the positive input produces a word, with 242 bits different from the arbitrary vector and its private completion used to prepare the prefix targets. The word itself is checked on all clauses.

Use the public forced bit and [the same half-chain emitter and verification bound](pinning-linear-sized-records-before-the-first-public-pair.md#producing-both-addresses). The word supplies a real forced selection. Zero support error and active fraction at most $`649/2^{20}`$ give acceptance by both original calls on the emitted pair, deterministically on these positive formulas. At 1,955,551,847 labels and field size $`2^{38}`$, the earlier point and direction at hash seven give symbols 261074483016 and 172345808499 for marks zero and one. The respective pairs of ties and stitches are $(0,1)$ and $(1,1)$. Full-length acceptance uses the proved bound. The separate `--shorter` control materializes 3,144,952 address bits with 1,408 ones for each mark and checks all four calls at costs 270,336 and 306,240 or 306,242 below 393,119.

The three Lean lemmas pass Lean 4.19 at trust zero with `propext` and `Quot.sound`. Graph acquisition, flows, the 104 finite certificates and the verifier transfer are independent arguments and tests. The construction leaves open large residual sets without a forced binary value and the general public producer.
