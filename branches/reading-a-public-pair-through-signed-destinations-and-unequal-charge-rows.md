# One public pair through signed destinations and unequal charge rows

**A single bounded trial on the signed triples produces both public addresses with probability at least one half on every YES in the class below.** The charge rows can be numerous and independently supported. The price is the product of three and five raised to their respective ranks *after* imposing both matching incidence systems. The construction uses one tape of random field elements. On NO it terminates within the same bound and never returns a word.

## The actual input

Use the [unmarked formula grammar](obtaining-both-public-addresses-after-recovering-an-unmarked-demand-sum.md#input-and-comparison) including arbitrary site flips and permutations. Make the following changes.

1. Keep the common seven-corner pad, marker with a tied copy, offset and optional copy pin. Use any positive number of independent connected charge tori per prime. Keep the actual three-letter and five-letter one-hot gates, shift clauses and ternary tables of the printer. Within each torus read distinct control names on its distinguished edges, optionally complementing a control at that torus. Require every control (marker, offset, each site) to occur in some torus. The resulting supports at the two primes need not coincide. Allow the old free dummy bits.
2. Each token has its own list of at least three distinct sites. Exactly one of its private leaves is selected, using the original running OR gates with pair exclusions and the final complementary pair. A chosen leaf forces a specified sign at that site. The sign can vary even within a single list. At one site require pair exclusions for every two contacts requesting the same sign. Opposite signs already conflict, and those exclusions may be printed too. No additional exclusions between separate sites are allowed.
3. There are $`n\ge1`$ sites. On the allowed bipartite edges defined below require $`3^{r_3}5^{r_5}\le m`$ where $m$ counts signed input clauses. The cap can be replaced by any fixed polynomial, with corresponding clock. If there is no saturating matching or the reduced constant tests reject all marker values, no rank cap is needed to reject.

The old [complete-list ranking](obtaining-both-public-addresses-after-recovering-an-unmarked-demand-sum.md#tokens-and-the-exact-fiber) at `1d012bbc` used identical supports and a constant sign at every destination of a token. Its count of placements by a falling factorial need no longer apply. Grant the [group-labelled matching algorithm](reading-a-public-pair-from-an-unanchored-active-chain.md#an-input-only-score-before-the-monomial-table) at `20d64686` once the labelled graph and return map exist. Its input recognizer expects cubic exact-one triples and binary parity tags. Its random isolation and doubled determinant already supply a general polynomial method for polynomial label groups. The task here is to construct the graph, reduce the actual number of needed labels and restore original names, including when a destination can take either sign.

## From triples to incidences

[Charges](../experiments/signed_token_destinations_with_separate_field_supports.py) at `43875dae` uses [orient_print](../experiments/a_first_public_pair_by_completing_an_unmarked_demand_sum.py) at `48dc1baf` with `multiple=True`. All fresh copies of the alphabets are disjoint. A repeated control at different copies has distinct private partners. Thus the signed-pair recognition proof is unchanged. After fitting the tables and eliminating their private columns, each torus leaves its own field equation on exactly its incident controls. The union of the supports now identifies the controls. The marker alone has a complementary pair of wires to one outside name. Distinct token leaves stay separate even when a site occurs just twice. Propagating the pads fixes the offset and any pinned copy.

The private triple components with the repeated terminal pair still identify individual tokens. Each cross-token pair occurs in at most one excluded corner. For a contact with residual clause $`(d\lor l)`$ the leaf is selected when $l$ is false and forces the site value $`[d>0]`$. This recovers the whole incidence list including the required raw bit. No orientation across two different field rows is required.

Try both consistent raw marker values. Substitute the marker and offset into the recovered equations. For the $`j`$th site let $`a_j`$ be its vector of coefficients and let $T$ be the vector of right sides, including the signs of all field offsets. Use tokens as the left shore and sites as the right. Reject if there are more tokens than sites. Complete the left shore to size $n$ using fresh rows with **two parallel edges** at every site, one per Boolean value. Every edge to site $j$ requiring bit $b$ has label $`b a_j`$. The exact requirement is

```math
                       \sum_{e\in M}\ell_e=T .
```

Every satisfying assignment supplies a perfect matching with this sum by assigning the fresh rows to unused sites in any order. Conversely each matching fixes every site and every token leaf. Use triangular substitution in each stored field basis with free columns set to zero. The residual equations are sufficient for this step. Propagate the unique prefix gates and copy, set unused dummy bits to zero, undo flips and verify every literal clause. The fresh rows are not part of this word. Each address pair is then generated by the [canonical split](obtaining-both-public-addresses-after-recovering-an-unmarked-demand-sum.md#the-two-verifier-calls-and-the-first-rows).

## What survives the matching equations

Use the [earlier allowed-edge and incidence method](independent-color-parities-in-a-received-three-shore-sat-matching.md#basis-and-witness-recovery) at `b3dcf30b`. Find one ordinary perfect matching or reject. Contract its pairs and direct every edge from its left pair to its right pair. Retain edges within a strongly connected component, including parallel copies. Each can occur by flipping a directed cycle, and the difference of two perfect matchings consists of such cycles. The code uses iterative augmenting paths.

Separately at $q=3,5$, insert both shores' incidence equations with right side one into an echelon basis on the surviving edges. Insert the label equations, propagating right sides for both candidate markers. Eliminate a candidate on a dependent row with inconsistent right side. Keep the **original** equations that increased rank. Their number is $`r_q`$. Equality on just these and the two shores implies every other test on a surviving candidate.

This is the actual rank of the matching variation over each field. Indeed any edge cost constant on perfect matchings can be made zero on the fixed matching by subtracting row potentials. Thereafter its directed sums around every simple cycle vanish by the flip. Such a cost on one strong component is a potential difference. Sum along a path from a root and use a return path to show independence of the chosen path. Undo the contraction to write the cost as left and right potentials. Conversely those sums are constant. Thus factoring out the incidence rows gives the exact space of variations. This statement concerns linear span, and the attainable residues can have holes.

## One coefficient and its witness

The existing group projection is enough for a polynomial algorithm. Here is a direct version for the odd orders in this input. Compare [Goel, December 2026 preprint, Proposition 3.1](https://arxiv.org/pdf/2612.04427v1#page=9), a Pfaffian circuit for the prescribed sum on an explicitly group-labelled graph. No deterministic identity test is being assumed. The [withdrawn bipartite preprint](https://arxiv.org/abs/2604.01571v4) supplies no premise. The argument below uses only a bipartite determinant and includes its probability bound.

Let $G$ be the remaining product group with orders $`q_j`$ and cardinality $H$. Choose the least positive power $F$ of 16 at least $2n$. Construct the binary field of size $F$ and a primitive fifteenth root $`\zeta`$. For example trial division finds a monic irreducible modulus, and power enumeration finds a generator of the cyclic multiplicative group. Both searches cost polynomial time in $F=O(n)$. Give each of the $E$ surviving edges its own independent uniform $`x_e`$ in this field, using exactly $`E\log_2 F`$ fair bits. For $h$ in the product group put

```math
 \chi_h(y)=\zeta^{\sum_j(15/q_j)h_j y_j},\qquad
 A_h(i,j)=\sum_{e:i\to j}x_e\chi_h(\ell_e).
```

Compute the Fourier projection

```math
        D(T)=\sum_{h\in G}\chi_h(-T)\det A_h
        =\sum_{M:\ell(M)=T}\prod_{e\in M}x_e .
```

Indeed the signs disappear in characteristic two. The matching with zero discrepancy gets multiplier $H=1$ in the field. Otherwise incrementing the character index in a nonzero coordinate permutes the sum and multiplies it by a scalar different from one. The [Lean check](../lean/SignedTokenCharacters.lean) at `43875dae` proves this projection from the permutation and scalar premises. It is independent of the determinant expansion. In Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` run `lean --trust=0 -DwarningAsError=true SignedTokenCharacters.lean`. Lean 4.19 reports `propext`, `Classical.choice` and `Quot.sound`.

Each perfect matching has its own squarefree monomial, including different completions of the dummy rows. Thus $D(T)$ is a nonzero polynomial of degree $n$ for every feasible target. By the Schwartz–Zippel bound its chance of evaluating to zero is at most $n/F$. For completeness, condition on all variables except the last in which it has degree $d$. The leading coefficient has degree at most $n-d$ and vanishes with probability at most $(n-d)/F$ by induction. Otherwise at most $d$ last values are roots. Use the same tape for both marker settings. On YES, consider any one fixed feasible setting to get the claimed success probability.

On a nonzero evaluation, expand by the first remaining row. For an edge $e$ to column $j$, its contribution is $`x_e`$ times the same projection on the smaller matrices with column $j$ removed and target $`T-\ell_e`$. Keep any nonzero contribution, delete that row and column and continue. Every chosen residual is nonzero on the **same tape**. There is no further probabilistic loss. If all full evaluations vanish the trial declines. Such a decline can occur on YES.

The implementation obtains all cofactors of a first row at once. If the other rows have deficient rank the whole vector is zero. Otherwise their one free column has minor equal to the product of elimination pivots. Normalize the kernel vector to one there. Multiplication by this minor gives the full vector by cofactor expansion with a duplicated row. This costs $O(Hn^4)$ field operations for all successive matrices, plus polynomial table construction and acquisition. Trimmed or untrimmed, $`E\le 2n^2`$. No exponential group table is allocated before the cap check. If constant tests already reject both marker values, the code can also decline at the cap. The parser uses constant-size gate truth tables, polynomially many propagation and matching operations and ordinary elimination on polynomially many columns. A nonempty result is checked on every received clause even outside the grammar. On NO every trial terminates within a deterministic polynomial bound.

The [paired verifier](verifying-a-public-pair-without-a-supplied-lift.md#which-verifier-to-run) adds its usual polynomial cost on each print. At the exact selected support the two chain costs are at most $`649B/2^{20}`$ in half-chain units. Thus both are below the incident decoding threshold, with physical weights at most $`649B^3/2^{21}+D<(B^3+8D)/8`$. The receiver can emit the first address rows, toggle the two public checks and submit each address separately. This step uses a genuine SAT assignment found by the preceding trial and supplies no lift to either verifier.

## A literal reversal and a missing residue

Use $15t$ cyclic levels with two tokens and two sites per level, $`t\ge1`$. Each token chooses either site at its own level with requirement zero, or either site at the next level with requirement one. There are $d=13$ or $14$ more sites, available to no token. Force the marker through its copy to zero and the offset to one. Use both in a ternary row reading the first $3t$ levels and the spares, and a quinary row reading all levels and the spares. Optionally change the requirement of just the first token to the first local site from zero to one. Include all pair exclusions at one site so this changes only one literal.

Every saturation uses all sites in the levels. If $z$ tokens leave a level, the next must send out the same number. Thus $z$ is constant. With $w$ spare ones and $b$ indicating that the **changed** link was selected (zero on the original), the two left sides are

```math
                 1+w+b+3tz,\qquad 1+w+b+15tz.
```

They vanish together precisely when $w+b=14$. With thirteen spares the unmodified graph admits both charges separately, every ordinary token matching extends for either single prime, and fourteen of fifteen joint residues occur. Zero is the missing pair. The changed link can be selected by the identity matching. Fourteen spares also repair the original. After the change at thirteen, any matching missing that edge still fails with **every** setting of the spares.

For fixed $z$ the number of placements is $`[2\binom2z]^{15t}`$. Choose the outgoing subset of each pair of tokens, then biject the two arrivals to the two sites independently at each level. Fraction $(2-z)/4$ of placements use the first local link. Multiplying by $`\binom dw`$ counts choices including spare bits, before torus extensions. This gives a direct deterministic check on this ring. The randomized reader does not need the level structure.

Another print splits the ternary levels into consecutive triples, the quinary levels into consecutive fives. At each prime only the first block reads the spares, marker and offset. The other rows have totals $3z$ or $5z$ respectively, so vanish identically on matchings. Their unprojected site rows at each prime are independent by disjointness. The remaining row at each prime varies with a single spare bit. The price falls from $`3^{5t}5^{3t}`$ to fifteen for the same trial. Rank alone still does not certify feasibility, as the thirteen-spare obstruction shows.

## Checked returns

Run [the signed generator and checker](../experiments/check_public_choices_on_incomplete_two_sign_token_rows.py) at `c8988102` with separate arguments `algebra`, `rings`, `many` and `physical`. Seed 1331 shuffles variable names and row and literal order and flips variable signs. The trial gets only the resulting clauses and a fresh random-bit interface, frozen independently to 1331 for the replay. Generator positions are used only by the checks.

| Levels | Spares | Changed | Initial rows | Clauses | Choices before flows | Returned variables |
|---:|---:|:---:|---:|---:|---:|---:|
| 15 | 13 | no | 2 | 34351 | 0 | decline |
| 15 | 13 | yes | 2 | 34351 | 268451840 | 3952 |
| 15 | 14 | no | 2 | 34395 | 1073807360 | 3964 |
| 15 | 14 | yes | 2 | 34395 | 4563681280 | 3964 |
| 15 | 13 | no / yes | 8 | 108191 | 0 / 268451840 | decline / 12424 |
| 30 | 13 | no / yes | 16 | 215711 | 0 / 288230376688582656 | decline / 24664 |

At thirteen on the 34351-row input only row 32654, column zero changed from $3437$ to $-3437$, using zero-based positions. The first augmenting matching took site one instead of zero for the first token and could not be completed even after the repair. The projected trial chose the necessary edge, one forward token per level and all thirteen spares. Retaining just the necessary same-sign exclusions gave the same result on 34231 and 34232 clauses. The prior complete-list reader and the original cubic exact-one parser declined each of the displayed inputs. All-one edge scalars failed on the first four trials because the dummy rows coincide. The randomized calls used 3664 or 4096 bits at fifteen levels and 4624 at thirty.

The small controls used 120 matrices through size six, retaining parallel identities. The old incidence trim and the earlier division-free group determinant agreed with direct enumeration. There were 10800 checks of reduced against unreduced conditions. Of the projected coefficients tested, 585 were empty, 113 nonempty but zero on the supplied tape, and 388 nonzero. Every nonzero led to a member of its exact list.

For the changed thirteen and unchanged fourteen, the full signed layouts had 1954228951 and 1954229679 labels, respectively. At hash zero the reconstructed $P(2)$ on the two signs was 101300457584 and 246809925137, then 129198909950 and 198277141328. All four varying-line tests also returned real nonzero lead and stitch coordinates. Full traversal of $`Q^{80}`$ uses the polynomial proof above. The [shortened hub projection](../experiments/check_odd_prefixes_before_generating_a_public_pair.py) for the two recovered marker settings ran both verifiers on both signs on 3144952 rows, with all eight statuses verified and maximum tested weight 371202 below 393119. Neither this test nor the rank reduction supplies a producer for arbitrary public 3SAT.
