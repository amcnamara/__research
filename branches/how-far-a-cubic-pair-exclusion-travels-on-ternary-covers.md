# How far a cubic pair exclusion travels on ternary covers

December 15, 2026. Family 947.

**Result.** For the [cycle with a missing pair](choosing-ternary-square-readings-across-two-edge-cuts.md#a-missing-pair-that-changes-the-decision), every positive number of equality pieces gives the same exact polynomial-calculus refutation degrees over $`\mathbb F_3`$. The false request costs **three** on either the exact incidence equations or the ternary slope equations, and **four** on the signed SAT clauses. The same conclusion holds with the equality tree attached. A single missing incidence pair, derived before either pin, suffices through every join. The two feasible requests have full words.

[Local calculation](../experiments/a_missing_pair_in_the_cubic_ternary_space.py) · [Public calculation](../experiments/reading_the_joint_colour_proof_on_signed_chains.py) · [Formal join](../lean/MissingTerminalPair.lean).

## The two readings before a request

Use the [printed construction](../experiments/lifting_a_signed_reading_over_a_cactus_of_square_pieces.py), with the five-square piece given by `missing()`. It uses the thirteenth draw at seed three. Cut edge zero into two independent half-edges. Each retains its own three options and its pure endpoint constraints. Write $x$ for its tail colour and $y$ for its head colour in the original frames. The old transport here was the identity. The native system gives Boolean fields, sums equal to one and pair exclusions on every option group and every pure row. A pure row asks for a given colour once at a vertex. The slope system reads port $i$ of a vertex as $`b+ia`$, with $`a^2=1`$, $`b^3=b`$ and affine transports on uncut edges. Each is over the ternary field.

Use the [degree comparison](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md), including its signed entrance. [Atserias and Ochremiak, Lemma 7](https://arxiv.org/pdf/1711.07320v2#page=21) gives a substitution bound for unit-coefficient monomials and substitutions with a Boolean evaluation check. Signed ternary slopes require the actual coefficients and formal degrees below. Affine elimination here preserves the tests at the given caps. Substitute the free coordinates into every line, distributing multiplication by an affine expression. Conversely substitute the actual free variables back and use the linear rows to rewrite each axiom, one factor at a time. For slopes the free-coordinate fields suffice at cap three by additivity of cubing, including constants. A slope field equation follows from its square constraint. Native Boolean equations follow at two by multiplying each sum by an entry and cancelling the other pairs.

Compute the following target from the rows. If a pin is present, require the corresponding incidence bit to equal one, or set the slope reading to its requested value. The unpinned target in native coordinates is $`X_1Y_0`$. The slope target is

```math
 x(x-2)(y-1)(y-2).
```

Each is the indicator of $`(1,0)`$. With one pin take just the other indicator. With both pins derive one. The table gives the rank at cap two over the number of monomials, followed by the least successful cap.

| Pins | Incidence rank | Degree | Slope rank | Degree |
| --- | ---: | ---: | ---: | ---: |
| None | 93/276 | 3 | 20/78 | 4 |
| $x=1$ | 143/253 | 3 | 20/66 | 3 |
| $y=0$ | 154/253 | 3 | 20/66 | 3 |
| Both | 214/231 | 3 | 42/55 | 3 |

All lower bounds here charge dynamic reuse. The [formal elimination](../experiments/ternary_cubic_closure_after_the_signed_choice_totals.py) orders ordinary monomials by degree and retains repeated factors. At cap $d$, multiply every new pivot row below degree $d$ by every free variable. Such pivots span all eligible rows since larger leading terms cannot cancel in a nonzero combination of distinct pivots. A negative membership answer includes a second pass testing closure of the final span. For the double pin, cap three reaches one at 1,747 of 1,771 columns on incidences and 215 of 220 on slopes. These are stopping ranks. The unpinned slope target needs four even as a function of the two terminal colours alone. The eight other pairs occur. The only nonzero functions supported on the missing pair are scalar multiples of its indicator. Interpolation with exponent at most two per coordinate leaves a nonzero $`x^2y^2`$ term. Reducing by $`z^3=z`$ never increases degree.

## Recover the table from the same calculation

At degree three the unpinned incidence rank is 2,256 of 2,300. Restrict the annihilator of the rows to degrees at most two. The dimension remains $`276-232=44`$. Use the [evaluation splitting test](which-colour-survives-the-cubic-equations-on-a-signed-choice.md#completing-the-selection) over the three-element field. For each free coordinate $u$ split a current space of evaluations into the three subspaces satisfying

```math
 \ell(um)=c\ell(m)\quad(\deg m\le 2),\qquad c\in\mathbb F_3 .
```

Each true point follows one branch. For the dimension bound, express each product of $u$ with a nonpivot monomial by reduction against the cubic pivots. All nonpivot monomials have degree at most two. Thus each child is inside an eigenspace of a single matrix for that coordinate. Distinct eigenvalues give a direct sum, including for three children. Total dimension cannot grow. Check every surviving assignment against all original local rows. The 22-coordinate split takes 1,902 child tests in the displayed numbering, within $`3\cdot22\cdot44`$. It gives the counts

```math
 \begin{pmatrix}6&6&4\\0&6&6\\6&4&6\end{pmatrix}
```

in increasing order of $x$ down and $y$ across. No admissibility list entered the calculation. In contrast the slope cubic ranks are 320 of 364 overall and 38 of 78 at degrees through two. The same dimension 44 drops to 40 on restriction, so this sufficient splitting test declines there.

## Across an arbitrary chain

Suppose two adjacent pieces expose triples of option bits, with the middle reading shared after applying the edge permutation. For endpoint bits $U,V$ suppose for each middle bit $`B_i`$ either $`UB_i`$ or $`B_iV`$ has already been derived zero at cap three. Multiply that line by the remaining endpoint bit. Each product costs three even if the preceding proof took degree three to produce the quadratic. Subtract the middle total multiplied successively by the endpoints.

```math
 UV=\sum_i UB_iV- \biggl(\sum_i B_i-1\biggr)UV .
```

[The Lean proof](../lean/MissingTerminalPair.lean) uses formal polynomial calculus for any field and affine representatives. Iterating handles every forbidden pair in a composition of complete two-end relations with cubic exclusion proofs. With the native one-variable indicators this costs a constant number of additional lines per pair per join. For dense affine representatives distribute each multiplication over its support. Sharing the two outer groups at closure turns the missing diagonal into a zero bit by Booleanity. This also works with a single requested positive literal. The lemma claims no degree bound for *obtaining* arbitrary local relations.

For the other components in this family even linear slope transport suffices. In the nine-square piece all internal edge permutations after opening are translations. Sum the three readings at every tail vertex and subtract the three at every head vertex. Each vertex gives zero, and all internal readings cancel except their shifts. The nine unit shifts sum to zero in the field. This forces equal terminal colours. Each colour extends by the [one-ended construction](choosing-ternary-square-readings-across-two-edge-cuts.md#the-signed-rank-left-at-a-cut). Joining further identity openings to identity openings preserves the relation, including the branching trees. Under arbitrary local renamings take signed vertex weights cancelling each internal multiplier. A nonzero weight at one vertex propagates through its component. The remaining two terms and the known constant give the transformed affine permutation.

On incidence bits each reading is the linear combination of the three options with their local colour values as coefficients. Edge and pure sums give exactly the same conservation law. Multiply by one terminal indicator at each end and cancel forbidden pairs to derive the incompatible products at cap three. Thus the native join applies. On slopes propagate the affine request directly. The last arc decreases the colour by one. Hence requesting one at the five-square tail forces zero at the head. Use the double-pin calculation for slopes.

For sharpness fix all the other pieces to actual completions of the equality transport on the **requested** reading. This assignment exists on that side even though the exposed pair is impossible on the five squares. Set the crossing bits to their indicated constants too. The extra unit and zero-bit consequences on the remaining side follow from its two pinned bits and local pair rows at cap two. The substitution sends the whole incidence proof to the opened double-pin system at cap at most the maximum of its old degree and two. On slopes only the two affine readings are required. This rules out degree two regardless of chain length. The [degree-four signed entrance and exterior lower bound](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md#the-fourth-degree-suffices-on-every-table) finish the claim on the physical file with either a unit or the four forcing clauses. The latter sum to the unit.

## Public tests and limits

The audit starts from the signed clauses and one named rare literal. Recover the transported graph, cut the requested edge, and split at the remaining bridges, which all separate its ends since the original graph has no bridges. The resulting path gives the pieces in order. In a ring each opened torus stays bridgeless since the closed torus is four-edge-connected and each vertex was replaced by a cycle. The same holds for the five-square tournament. In a tree, an exchange of an interior link for a path through a new opened torus keeps every old cycle available with that substitution. Use signed conservation where it applies, and the cubic test on the remaining piece. Verify every local lift. The positive comparison uses the independent line construction on the equality pieces and the incidence split above on the other piece. Store one realization per admissible pair and compose along the path. A failed rank or recognition check is outside this procedure. The script asserts that the tested inputs pass.

For $N$ printed clauses, at most $`O(N^3)`$ monomials enter a cubic calculation. At most that many independent rows need multiplication, each by $`O(N)`$ variables. A dense implementation, the bounded dimension splits, graph operations and the one-ended linear solves all take polynomial time. On these cycles the nontrivial local rank calculation has fixed size. The proof degree bound extends to every length regardless of how the pieces are found. For the stated rings the matching between squares has no two links between the same pair of squares. A four-cycle meeting an external link would require two such links since the external edges are a matching. The two links across a splice connect different pairs. Thus the internal square partition used for the positive comparison is recovered directly.

The [signed archive test](../experiments/reading_the_joint_colour_proof_on_signed_chains.py) gives both adjacent hits and excludes the middle trial on seeds 37 and 38 at 1,260, 2,070 and 6,930 clauses on cycles and 2,880 and 6,120 on trees. Each hit checks all input and forcing clauses. On the smallest files, the two rejected requests are $`-282`$ and 260. Even without splitting at a cut, their whole quadratic spaces miss one at rank 833 of 1,596 on bits and 156 of 406 on slopes. At 2,880 clauses the tree and the [pair of width-four grids](../experiments/lifting_a_signed_reading_over_a_cactus_of_square_pieces.py) have the same first row and named request, 1,105 or $`-931`$ by seed. The latter input has a word. Replaying it on the tree loses 35 or 36 clauses.

The earlier two-end search already decides these inputs. This calculation prices the exclusions and changes how the local witnesses are obtained. It leaves arbitrary connected pieces and unrestricted SAT open. It uses no quantum premise.
