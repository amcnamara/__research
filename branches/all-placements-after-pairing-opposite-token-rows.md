# All placements after pairing opposite token rows

**Given the shuffled signed clauses alone, count every satisfying assignment and recover the one at any specified rank in polynomial time on the paired family.** This also counts and indexes the corresponding canonical public address pairs for each forcing sign. There may be other verified pairs.

Use the precise [source promise and acquisition](two-public-addresses-when-token-choices-interfere.md#the-promised-source-and-the-older-procedures) at `d1af8712`. The earlier procedure counts site projections and gives one extension per projection. The [independent-injection count](obtaining-both-public-addresses-after-recovering-an-unmarked-demand-sum.md#tokens-and-the-exact-fiber) at `51a132e8` uses the same falling factorial for every placement of a given weight. Here even the counts after enforcing the two sets of holes separately can miss a strict difference.

On the three-group source take fifteen positive sites per group in token coordinates, offset zero. Use sites 0 through 14, 43 through 57, 73 through 83 and four in the final cycle. Compare $90,91,92,93$ with $90,92,94,96$. Every omitted pair has exactly the same signs in both examples. There are nineteen positive pairs, twenty-three negative pairs and three split pairs. Only the number of available forbidden contacts changes, from four to seven. Enforcing those contacts gives respectively $`7.13304862\cdot10^{123}`$ and $`6.76958318\cdot10^{123}`$ placements to the displayed precision. The checker prints the exact integers.

## A residual count

The [constructor](../experiments/ranked_public_words_with_paired_destination_conflicts.py) at `af38fbd4` handles arbitrary prefixes of assigned **pairs** of tokens, as required for unranking. Remove each placed pair and its two occupied sites. Write $p,n$ for the numbers of unused sites of the positive and negative signs, and $k$ for the number of row pairs still to be placed. Each side needs an injection. An active pair of rows has its own hole pair, meaning the same two sites are disallowed to both rows. Some holes may already be occupied.

A **contact** is a pair of available sites $`(x,\pi(x))`$ with $x$ positive and $`\pi(x)`$ negative. Here $`\pi`$ is the common permutation in the recovered orientation. There are $q$ such contacts. A violation assigns both destinations of a contact to the two rows of the same pair. Contacts are disjoint, and so are the hole pairs. On each hole pair the permutation is the transposition. This gives three restrictions.

* A row pair with one remaining hole of each sign is called mixed. It has exactly one internal contact. Write $m$ for the number of these rows, counting pairs.
* Other holes cannot occur in any contact. Thus among nonmixed rows, record the numbers $a,b$ with one or two positive holes, $c,d$ with one or two negative holes, and $k-m-a-b-c-d$ with no holes.
* Removing two destinations for a contact erases either both holes or neither from any mixed row. The remaining $q-m$ contacts are exterior to all active rows' holes. This includes contacts at the holes of previously placed rows if those sites are still free.

The [Lean checks](../lean/PairedDemandContacts.lean) `touch`, `requiresMixed` and `together` in `PairedDemandContacts` prove the transposition consequences from disjoint signs, injectivity and the contact definition. Lean 4.19 with `--trust=0 -DwarningAsError=true` reports no axioms for all three. The counting argument below is mathematical.

For one side with $P$ available columns and $K$ remaining rows, let $R(P,K,x,y)$ count injections when $x$ rows have one hole and $y$ rows have two. Inclusion-exclusion on forbidden entries gives the rook polynomial calculation

```math
 R(P,K,x,y)=
 \sum_{i=0}^{x}\sum_{j=0}^{y}
 (-1)^{i+j}\binom{x}{i}\binom{y}{j}2^j(P-i-j)_{K-i-j},
 \qquad (P)_K=P!/(P-K)! .
```

Indeed the selected holes must use different rows, and row disjointness already guarantees different columns.

Now include and exclude the **partner violations**, still respecting every row's holes. Select $s$ distinct row pairs required to violate and $s$ contacts bijectively assigned to them. Give this term sign $(-1)^s$. A completed assignment with $v$ violations has net coefficient $(1-1)^v$, as each violation specifies its own contact. Compute its unsigned term as follows.

1. Choose $r$ mixed row pairs among the $s$ selected. Choose $g$ internal contacts of unselected mixed rows. The factors are $`\binom mr\binom{m-r}g`$. There remain $w=m-r-g$ intact mixed rows. For the other chosen contacts and their bijection the factor is

```math
 \sum_i\binom ri\binom{q-m}{s-g-i}
       \sum_{j=0}^i(-1)^j\binom ij (s-j)! .
```

Here $i$ counts contacts belonging to the selected mixed rows. Each of those contacts has just one forbidden recipient among the selected rows. These prohibitions occupy distinct rows and columns. This is the inner sum.

2. Choose $s-r$ further rows among the five nonmixed types. If the respective chosen counts from the first four types are $a',b',c',d'$, the fifth is determined. Multiply by the five binomial coefficients. These selections are independent of step 1 because they have no internal contacts.
3. Delete the selected rows and both sites of each selected contact. Ignore further violations in this term. The remaining independent count is

```math
 R(p-s,k-s,w+a-a',b-b')\;
 R(n-s,k-s,w+c-c',d-d').
```

Sum over the choices. All indices range from zero to the number of physical sites, with a constant number of indices. The checker also counts the two introductory patterns by imposing holes in the opposite order. Add labelled dummy rows to each side to turn its injections into permutations. For a positive-only hole fixed as a violation, remove its row and column and leave its negative mate as an unrestricted dummy. For a mixed pair, subtract each one-hole occupation with the mate temporarily unrestricted. Both-hole occupation is incompatible with the partner test, so add back twice the term fixing both holes. The remaining unrestricted rows require only ordinary inclusion-exclusion over distinct assigned contacts. Divide by the two initial dummy factorials.

## Summing over the actual field groups

Return to the original $k=15m$ token pairs where $m$ now denotes the number of charge groups. Recover groups, both field rows on each group, paired lists and permutation as in `d1af8712`. The omitted pairs joining distinct groups form a path starting at the unique 43-site group. Indeed in the producer's order every intergroup boundary comes after an odd number of sites, and each crosses one consecutive pair. The remaining thirteen sites outside all pairs form one oriented cycle in the last group.

Recover the order by following the path. In each group take its incoming site first if present, then its internal pairs in any fixed order, then its outgoing site. End the terminal group with the thirteen sites in cycle order. All hole pairs are now consecutive in the first $2k$ positions, and all groups are consecutive. This order uses only received labels and recovered relations.

For each compatible marker, scan site signs in this order. At the end of each group enforce both residues on its weight. Maintain its running weight, the global positive count, the number of mixed pairs, the first bit of a pending pair, and the positive count on the first $2k$ sites when reached. On the last thirteen sites remember the first and previous bits and count directed positive-to-negative transitions, including the closing transition. The state in `advance` reuses the pending-bit register. Reject totals outside $`[k,k+13]`$.

Each final state determines the residual count. A mixed pair contributes one contact, and each directed cycle transition contributes one more. Half the difference between the positive count on paired sites and the mixed count gives the number of all-positive pairs. The remaining unsplit pairs are negative. Give each final state its exact placement count and propagate counts backwards by adding the two successor weights. Prefixes leading to the same state are counted separately at their preceding choices.

## From one rank to both public signs

Each placement gives exactly

```math
                    C=2^u\,3^{f_3}5^{f_5}
```

extensions, where $u$ counts free dummy bits and $`f_j`$ counts nonpivot alphabet columns in the recovered field of order $j$. This uses the [unique gate extensions and affine elimination](obtaining-both-public-addresses-after-recovering-an-unmarked-demand-sum.md#acquisition). Split off this final digit in base $C$. Select the marker and site pattern by the suffix sums. For each remaining token pair, try the legal destination pairs in order, skipping its holes, occupied sites and partner violations. Charge each choice the residual count after removing the pair and both destinations. A reverse scan from the other end uses the reflected rank. Both orders give the same indexing.

Decode the independent completion digits, back-substitute both fields, propagate the gates and restore the original literal signs. Check all supplied clauses. The choices are unique for each complete assignment, and every branch weight counts exactly its extensions. The state and the count formula use a fixed number of polynomially bounded indices. The assignment digits and all intermediate signed counts have polynomial bit size by the factorial and binomial bounds. Each rank query tries at most quadratically many destinations per row. This proves a uniform polynomial bound, including an impossible copy pin.

By [the canonical split and lead recovery](obtaining-both-public-addresses-after-recovering-an-unmarked-demand-sum.md#the-two-verifier-calls-and-the-first-rows) each rank gives a verified pair on either public forcing sign, injectively on each sign. General public production on arbitrary satisfiable formulas is open.

## Checks

Run [the checker](../experiments/check_ranked_public_words_with_paired_destination_conflicts.py) at `ec1134c5`. It compared 131940 residual counts to direct enumeration of two injections and checked 79628 individual ranks against sorted lists. It grants the original input grammar and independently checks the grouping by enumerating the two joins of the three-group source, all 8192 terminal settings and multinomials of the 21, 14 and 8 internal pairs. This separate grouping uses the same residual formula, which was also tested above.

Both 347225-clause shuffled inputs of `d1af8712` had 3646094697801449181732833552 projections. For either offset the joint placement count before free extensions has 152 decimal digits and begins `18182472163590524062`. The checker prints every digit.

Multiplying by $`2^{1120}15^{303}`$ gives a 2807-bit count with SHA-256 of the decimal digits `537c8c85c945089ea33509a426fde1a697e9a4e9f3c06612dea74f5785af0139`. Five ranks on each print passed every received and original clause. Ranks zero and one share their placements. Rank $C$ changes placement at fixed site pattern. The middle and last ranks also passed. The wrong copy pin in the offset-zero test gave count zero.

The middle rank's measured $P(2)$ from all basis masks on the true lead and stitch pairs was 141793832844 and 107568183455 at offset zero for public signs zero and one, respectively. The corresponding offset-one values were 244323251277 and 3939427166. All four varying-line tests passed. These are actual partial address measurements on 1959287599 labels. The full expanded verifier calls are justified by the split proof.
