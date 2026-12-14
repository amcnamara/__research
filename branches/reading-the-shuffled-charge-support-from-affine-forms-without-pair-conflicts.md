# Reading the shuffled charge support from affine forms without pair conflicts

**Erasing the entire disagreement graph still permits the common-sum decision on the registered sparse family.** In particular all 2,568,615 edges may be discarded at 43 demand sites. The two residue laws and the token interval refer to the *same observed labels*. The true forbidden corners can also be read on this family. On unrestricted signed triples, even four different signs at four different triples can be hidden by an invertible affine coordinate change.

## Observation and promise

Use the [sparse producer](../experiments/check_untyped_partition_demands_after_an_arbitrary_shuffle.py) of [the preceding test](reconstructing-demand-conservation-from-anonymous-affine-partitions.md#choosing-the-signs-needed-by-the-field-comparison). Keep $L$ shuffled binary affine forms with multiplicity and a single marker form. Delete the graph before running the algorithm. There are no roles, literal names, atom groups, positive labels or source order. Allow an arbitrary common invertible affine change on the parameter space. The constant one is available.

Specifically, each variable supplies its two complementary literals. The parameters before the change are independent singles $`x_i`$ and pair symbols $`p_{ij}`$ for all pairs sharing a clause. For a proper triple let $`H_v`$ be the multilinear indicator of the setting $v$ with its cubic term removed and its pair terms replaced by the pair symbols. A clause forbidding $d$ supplies

```math
 A_\lambda=H_d+H_{d+\lambda},\qquad
 0\ne\lambda\in\mathbb F_2^3 .
```

All additions of forms below are binary. At $`p_{ij}=x_ix_j`$, these are the indicators of the two-point sets $`\{d,d+\lambda\}`$. Evaluation on this Boolean section is injective on affine forms in the singles and pairs, by evaluating at zero, singletons and pairs. It serves to prove identities even though the section itself is hidden.

This scope matters. A projection of the actual matrix can impose further dependencies on these parameters. Constructing this free representation from an arbitrary numbered matrix is outside the result. The earlier [actual-input comparison](reconstructing-demand-conservation-from-anonymous-affine-partitions.md#from-the-public-numbered-input) and its equal-observation controls retain their original scope.

## Find every unordered triple

The [quotient computation](../experiments/quotient_planes_in_anonymous_diagonal_forms.py) works for **all** proper triples and repetitions under this free observation promise. Exactly the literals have mates, since the frequencies at Boolean products are $1/2$ for literals and $1/4$ for records. Represent each variable by the smaller observed label of its two mates. Quotient by one and all literal forms. The three pair coordinates of a triple now give a three-dimensional space. The coefficient on $`p_{ij}`$ is $`\lambda_k`$ for the remaining $k$, so each occurrence supplies all seven nonzero points of this plane over the binary field.

There are no other full planes in the union. Indeed, take three coordinate functionals independent on a putative plane. They can attain three ones together, so their three distinct pairs must be the three edges of a triangle. Any further nonzero coordinate functional could replace one of these in a basis. This would give a different triangle containing two of the same edges, impossible.

Here is a faster way to enumerate them. Call a pair axis shared if it belongs to at least two distinct triples. The multiplicity of a shared axis sums all incident triple multiplicities. A vector other than that axis with its coordinate set can occur on just one incident triple, hence has strictly smaller multiplicity. Select an independent basis greedily in decreasing frequency, breaking ties arbitrarily. Each shared axis enters, before any other point involving that coordinate. Modulo these axes the remaining coordinates are private to individual triples and form a direct sum. Thus in each triple the greedy basis contains precisely the shared axes of that triple and enough local vectors to complete its basis. Every point has at most three nonzero basis coefficients, and the points with exactly three each specify one triple. Take all seven subset sums. The minimum of their multiplicities is the number of copies of the triple. Directions of basis weight at least two are private, irrespective of the tie choices.

To name the variables, on each of the seven lines take every choice of a record above each of its three points. Hash their sum against the literal labels. In the true copy the line with nonzero directions satisfying $`\ell\cdot\lambda=0`$ gives $`[\ell\cdot x=\ell\cdot d]`$ by evaluating on Boolean products. In particular all three variables appear. At a shared axis the other available forms also depend only on that pair, since changing the remaining bit gives the indicator of a fixed pattern on the pair. No new variable can appear. There are at most four distinct forms above a point, since the eight endpoints split into four pairs in a fixed direction. This recovers the scopes and multiplicities for every affine reparametrization.

## Reading signs in one plane

Use the [signed reconstruction](../experiments/signed_corners_of_unmarked_affine_planes.py). First consider a scope with one clause, or several identical clauses. Pick one record above each direction and require their sum to be one. The true seven pass. In a choice differing from the true one, only shared axes can change. At $x=d$ with genuine products every changed axis now evaluates to zero. Exactly two axes must therefore have changed. Their differences are equal. Write $`g_i=[x_i=d_i]`$. For the axes on pairs $ik,jk$ their common difference depends only on $k$. Each form on $ik$ tests a setting of both variables. For their difference to be nonzero and independent of $i$, the two settings must agree on $k$ and differ on $i$. The difference is $`g_k`$. The same holds on $jk$.

In this case the three singleton answers read from the lines give $`d+e_i+e_j`$. Indeed for the line with normal $`\ell`$ the change is $`(\ell_i+\ell_j)g_k`$. All its answers are those of the true lines with $x$ replaced by $`x+(e_i+e_j)g_k`$, an affine involution. Hence there are exactly three variable lines in such a choice too. Record all the proposed corners. A necessary condition for this particular switch is that **each** of $ik,jk$ also occurs with the other value of its first variable and the *same* value of $k$.

Two repeated-scope rules use differences of records, which are affine in the visible literals for a fixed direction. Their truth sets on three variables can therefore be read in the current literal coordinates.

* The unique scope with at least seven copies is the padding triple. Its seven forbidden settings each occur once, possibly with one repeated. In each of the four directions of basis weight at least two, look for a form of multiplicity one. If present it represents the pair containing the sole allowed corner. Its differences with the other three forms are all true precisely on that pair. The duplicate can hide this test in at most one direction. Intersect to get the allowed corner, orienting the padding names to make it all zero.
* A double with two different exclusions has two distinct forms in all but at most one private direction, since the two excluded endpoints lie in the same pair only in their difference direction. In this family both exclusions lie in the same zero padding slice. For every direction with frequency two and two forms, require their difference to be true. Both settings survive. The direction changing all three true variables is always private and leaves the padding slice, so exactly the two survive. A doubled identical clause goes through the one-corner test.

## Why the charge family has a unique answer

Use [the 13 and 14 site generators](../experiments/shared_demand_sites_in_two_cubic_charge_graphs.py) and [the growing injection generator](../experiments/two_injections_for_growing_cubic_charge_demands.py), with $k$ a positive multiple of 15 in the latter. The following checks refer to the original literals for the proof only. The reader tests observed pairs of settings.

1. In a triple off the padding, the two-axis switch is impossible. At a vertex any two co-occurring tags in distinct incident alphabets always trigger together at one. A real tag and a shifted tag of its own shift occur together in only one triple and never at the same vertex. Thus in a shift triple the only possible pair of changing axes would be the two pairs both containing the demand. In each such pair only the demand can change, whereas the switch would have to fix it. In a three-tag positive clause or an ordinary chain clause $`x\lor y\lor\neg z`$, any repeated pair elsewhere in the encoding has both triggers reversed simultaneously. In particular the output and input together are unique to that step and its padded pair. The two input tags at the start of a five-tag chain can also occur together in an alphabet exclusion, in those same reversed settings.
2. The remaining two-pad triples with a constant control or a free variable cannot switch. Each free variable appears once. The constant control meets the pads only here. On any ambiguous one-pad triple with two nonpadding variables, the pad has just one trigger in all contacts with either variable. Therefore the two switching axes both contain the pad and the two nonpadding settings must both flip.
3. If the latter pair occurs together in an unpadded triple, retain the opposite of both settings in that triple. This is exactly the padded exclusion in each ordinary chain step and the pair exclusion in the three-tag alphabet. The only doubled identical nonpadding pair with a pad comes from the first ordinary step of a five-tag alphabet and satisfies this rule as well.
4. Otherwise both nonpadding names would need to occur in each polarity with the pad. In a five-tag alphabet only its last tag can do that among the five original tags. All padded chain pairs are already accounted for, including the two-corner terminal complement. A token leaf other than the last has just the positive trigger in padded exclusions. The remaining possibilities are a collision between two last leaves and the link of a last leaf to its demand. In either case retain the positive trigger of every such leaf.
5. To read that last polarity, examine the double complements other than the one containing the marker. In a token chain the last leaf has no unpadded appearances. Its partner has precisely one, as the output of the last ordinary step. The partner's trigger in that step is one. Find the excluded setting of the double having that same value. Both nonpad variables trigger at one there. In a color chain the last tag also occurs in unpadded conservation triples, hence cannot be mistaken for a last token leaf.

This identifies every distinct forbidden setting and each triple multiplicity. It does not assign the identical records to particular occurrences. The earlier [orientation rules](reconstructing-demand-conservation-from-anonymous-affine-partitions.md#choosing-the-signs-needed-by-the-field-comparison) now apply verbatim. Pass the clauses written on the selected literal labels to the [two Latin eliminations](one-numbered-demand-support-in-two-independent-eliminations.md). Substitute the marker trial and all forced constants, order the remaining common support by observed label and normalize the first coefficient to $+1$ in both fields. Compare all the signs, then send those same signs and the recovered triple tables to the [token capacity check](two-token-capacities-after-every-prefix-is-shuffled.md). In particular no oracle supplies a shift orientation. For trial $b$ and generator sign $`\kappa`$, the counted sum is either $W$ with residues $`-b-\kappa`$, or $n-W$ with residues $`n+b+\kappa`$, at both primes. The comparison is exactly the [bounded integer decision](one-bounded-integer-from-the-numbered-cubic-syndrome.md).

For $L$ columns and $D$ coordinates, quotient reduction and the greedy basis are ordinary elimination on vectors of length at most $L+D+1$, for example $O((L+D)^3)$ binary operations with arrays. Each plane uses at most $4^7$ representative choices. The later field and interval tests retain their polynomial bounds. This is a promise algorithm. On malformed data one can return inconclusive at any failed structural check, including before trying any oversized set of representatives. The finite checker asserts the promises. Sign recovery uses no search over joint signings.

## A collision on other signed triples

Use the four edges $ij$ of a cycle on $1,2,3,4$ with a common variable $5$. The forbidden setting at $ij5$ is $(t,t,0)$ with $t$ alternating around the cycle. In the rival, toggle every $t$. Keep every literal and the marker unchanged. Write $`c=1+x_5`$ and let $`F_i`$ denote the affine representation of $`[x_i=t]c`$ for this edge. Replace the rival coordinate on this cycle edge by

```math
 p'_{ij}=p_{ij}+F_i+F_j+c,
```

keeping each spoke coordinate $`p_{i5}`$ fixed. This is triangular and invertible. Indeed, write $a,b,c$ for the three original literal agreements and $f,g,h$ for the corresponding pair forms on $j5,i5,ij$. The seven entries are

```math
 f,\ g,\ h,\ f+g+c,\ f+h+b,\ g+h+a,\ l=f+g+h+a+b+c+1.
```

The new pair forms are $f+c,g+c,l$. The other five entries as a multiset after the first two are unchanged. At each cycle vertex the first two entries exchange across its two incident edges, as the original triggers are opposite there. Thus even the full 38 columns in a common order agree. Every forbidden assignment differs on its triple. In this example even the losses agree on all words. At $`x_5=0`$, the change in cost of toggling one edge is $1-a-b$ as an ordinary integer, and the agreements at each cycle vertex sum to one.

A weaker invariant is immediate for *any* such collision. For fixed literal values, a simultaneous extension with total record weight equal to the number of clauses exists exactly for a satisfying word. Each seven-entry list has odd weight. With product pair settings the list has weight one when satisfied and seven when violated. Any nonzero change in its three pair parameters changes precisely four entries, giving weight at least three. This also proves the converse and forces every used pair to be the Boolean product in a minimum weight extension meeting that budget. The statement preserves the satisfying set, without asserting efficient minimization of global record weight. [Lean](../lean/ThreeEdgeBasis.lean) checks the local weight equivalence, common difference and switch identities by kernel reduction.

## Evidence

[The plane checks](../experiments/check_quotient_planes_from_only_shuffled_forms.py) enumerated the full planes on four and five variables, finding exactly 4 on 22 points and 10 on 50 points. All 72 dense reparametrizations with repeated scopes recovered the correct multiplicities. Both 13-site observations failed the prior incidence parser when given an empty edge list. The 38-column collision checks equality after the explicit affine substitution, including all 32 losses.

[The joined replay](../experiments/check_charge_decisions_without_pair_conflicts.py) passed both signs and both trials in each row below. Each input to `read` consists of the columns and marker only. The grader opens the producer after both decisions, checking all observed labels, omitted settings, multiplicities, signed coefficients, offsets, integer lists and bounds.

|Sites|Columns|Edges erased|Triples|Distinct exclusions|Ordinary resolutions|Last-leaf resolutions|
|---:|---:|---:|---:|---:|---:|---:|
|13|239,985|696,171|32,513|32,835|630|0|
|14|240,317|697,095|32,555|32,878|632|0|
|43|886,405|2,568,615|120,243|121,297|3,234|240|

Seed 276373 on 43 sites selects 2823, 55769, 56861 first and reverses 21 terms. This counts $W$. The wrong trials give 14 and 29 outside the recovered interval $`[15,28]`$. The others retain 15 or 28. On 13 sites the first selected literal counts the complement, and the wrong list is empty. On 14 sites the wrong mark really is possible, giving 0 or 14 according to the orientation. A second invertible change on each 13-site input and the first 43-site input preserves every signed output in the very same observed coordinates. These are sparse numerical comparisons, with no full physical input materialized.

Replays from `5aa0997f` use Python 3.14 with `PYTHONPATH=experiments` and the two checkers above. Lean 4.19 with `--trust=0 -DwarningAsError=true` checks `ThreeEdgeBasis.lean` without axioms. The scope and sign argument outside those finite identities is a written proof.
