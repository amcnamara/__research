# Reading rigid demand groups from the maximum Gram total

**A deterministic quadratic number of scalar maxima recovers every rigid group and all its relative signs.** The rule takes no token identities, group order, group sizes or projected field rows. The maximum is over the unfiltered integers accepted by the numbered real screen. After this operation a growing pair of crossed field systems gives a single decisive count. The [previous restriction](seven-or-fifteen-copies-for-arbitrary-charge-rows.md#finding-one-count) deletes every order-five row on the very same tuple. Joining equal columns of both fields is connected but gives a vector outside that row space.

This is an alternative input operation. Direct recovery of the individual token lists and their separate components also gives the needed groups here. A proposed one-edge obstruction to that alternative fails.

## The observable

Fix one trial of the [numbered test](one-bounded-integer-from-the-numbered-cubic-syndrome.md). Let $I$ be a tuple of $n$ distinct numbered sites, with raw bit vector $z$. For coefficients $`w_i`$ of magnitude at most two, take

```math
     F(w)=\max\{j:\text{the real screen passes with }w\cdot z=j\}.
```

Use [raw_values](../experiments/centered_integer_from_arbitrary_projected_charge_rows.py), including the offset for negative copies. Do this **before filtering by either prime**. If no integer survives the implementation can use zero as a default for its proposals. Every proposed final count needs verification. Compare the [first-hit test](one-decisive-direction-across-disconnected-demand-groups.md) on the cyclic law and the [two-mark comparison](when-every-partial-gram-count-hides-the-demand-signs.md). An interval can change without changing any CRT hits. The latter comparison also shows why a coefficient repeated fifteen times at low dimension can break an assumed sharp upper endpoint.

Here is the precise model in which the maxima are informative. The coordinates are independently complemented versions of bits $`x_i`$, partitioned into pools. A pool of size $m=2k+d$ must have between $k$ and $k+d$ ones, with $`d\ge0`$. Call it rigid when $d=0$. Assume the following two properties separately for this trial.

1. Every placement of bits meeting just these box and pool constraints gives feasible real moments at those site values. There need be no Boolean solution of the modular equations there.
2. Every passing real test has first moments obeying these inequalities up to the errors below.

Then $F$ equals the maximum of the linear objective over Boolean placements subject to the pool constraints alone. It need not equal a maximum over SAT words, which may not exist. The set of accepted integer totals may also include holes between attainable Boolean values.

### Endpoint precision

Write $L$ for the label count, $`\gamma=1/(2(L+1)^2)`$ and $`p_i`$ for an oriented first moment. The [approximate Gram test](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md) gives
$`-2\gamma\le p_i\le1+2\gamma`$ by using the coordinate and its difference from the constant coordinate. Aliases and complements give exact affine substitutions. The two [site minus token tests](one-signed-count-among-crossed-modular-relations.md#both-marker-trials) bound the pool sum with additive error $`m(k+2)\gamma`$ on either end.

Undo signs in the objective, retaining its additive constant. On each pool choose an integer threshold $`\lambda`$ in $`[-2,2]`$. If fewer than $k$ coefficients are positive, choose the $`k`$th largest. If more than $k+d$ are positive, choose the $`(k+d)`$th largest. Otherwise use zero. For nonempty pools the needed index always exists. Sorting shows the exact maximum on this pool is

```math
     \max_{s\in[k,k+d]}\lambda s+\sum_i (w_i-\lambda)_+ ,
```

where $w$ now denotes the oriented coefficients. Indeed selecting the largest coefficients up to the appropriate endpoint or just the positive ones attains the bound. Applying the same inequality to the approximate moments costs at most $`2m(k+2)\gamma+8m\gamma`$ extra per pool. Summing gives an error at most $`(n+12)n\gamma<1`$ when $`n\ge12`$ and $`L\ge2n`$, as on the prints below. The exact maximizing placement passes by property 1. Therefore taking the largest passing integer gives its exact value. This estimate applies only to these probes. The final repeated count pays its [own bound](seven-or-fifteen-copies-for-arbitrary-charge-rows.md#finding-one-count).

## The sweep

In [probe_groups](../experiments/rigid_site_groups_from_changes_of_a_real_total.py), fix a pivot $i$, assign every other raw site weight two or negative two, and take the difference of maxima at pivot weights one and negative one. In the hidden positive orientation let $h$ count other positive weights in its pool after undoing complements. The difference when the pivot is unflipped is

```math
        D(h)=
        \begin{cases}
           2 & h\lt k,\\[0pt]
           1 & k\le h\lt k+d,\\[0pt]
           0 & k+d\le h .
        \end{cases}
```

The other weights have larger magnitude. Below the lower bound both maximizers use the pivot. In the middle its sign decides. At and above the upper bound both omit it. A flipped pivot gives $2-D(h)$ since its raw bit is one minus the oriented bit.

Sweep the other raw weights, once each, from positive to negative. A jump of magnitude two requires a rigid group. For a rigid pivot the endpoint counts of positives sum to $2k-1$, and each step changes the count by at most one. Hence a jump occurs between $k-1$ and $k$, at a partner $j$ of $i$. The jump is positive exactly for equal polarities of $i$ and $j$.

Take both endpoints of that jump. For each remaining coordinate $v$ flip its weight separately at each endpoint, always restoring it. If outside the pivot group it changes neither difference. Within the group its effect on $h$ is the same at both endpoints, since $v$ has the same weight there. In order of increasing $h$, an increment gives changes $(-2,0)$ and a decrement gives $(0,2)$ before any pivot flip. In the raw observations the product of the nonzero change and the *old* weight at $v$ is positive precisely for equal polarities. This recovers the whole group up to a common complement. Skip its members in choosing further pivots.

There are at most $6n^2$ scalar maxima and at most $2n+1$ real tests per maximum. The sweep does not assume rigid groups are small. Nonrigid pools produce no pivot jump of magnitude two. Off the model bad guesses cannot themselves exclude a marker.

## A growing change to both fields

Take the [same numbered print](seven-or-fifteen-copies-for-arbitrary-charge-rows.md#realization-on-protected-inputs) with $T$ of size 133 and $`r\ge1`$ pairs of rigid 120-site pools $`B_j,C_j`$, each with sixty tokens of each polarity. Divide **each** rigid pool into four equal quarters in a square. Use the same literal flips in both fields. Write $T$ for its positive count plus trial and fixed sign, $`B_j,C_j`$ for oriented counts, $H$ for top-half count and $V$ for left-half count. Impose

```math
 \begin{array}{lll}
 \bmod 3 & T+\sum_j(B_j+C_j)=0 &
       H(B_j)+H(C_j)=0\quad(\text{each }j),\\[0pt]
 \bmod 5 & T+\sum_j(B_j+2C_j)=0 &
       V(B_j)+2V(C_j)=0\quad(\text{each }j).
 \end{array}
```

Use [Quarters](../experiments/crossed_quarters_in_two_hidden_demand_groups.py), with separate tori and the same repeated-occurrence and numbered link convention. Use the preceding ordering with [independent inserted quartets](three-copies-of-a-demand-site-in-one-bounded-integer.md#checking-the-rest-of-that-reader) to control other tuples of the old list procedure. Every genuine ordinary count is 60. The two total equations therefore still force the mark. For an honest word use fifteen ones in every quarter and the usual $`60+13\kappa`$ in the root. This proves the same protection and reachability for both signings.

The [two-prime projection proof](seven-or-fifteen-copies-for-arbitrary-charge-rows.md#realization-on-protected-inputs) applies separately, with halves in the indicated direction. To realize arbitrary half residues in one projection choose between 28 and 32 ones in each of its halves. Each rigid pool then has at least 56 eligible sites per sign, enough for the signed integer injection tables, including the binary freezes. At the root use 58 through 62. Solve this field's equations for the controls and shifted graphs, using the given residue solution. Allow defects on the other field. Exchanging a zero and one in each half or inside the root proves that every projected row is constant there up to the site signs. Realizing all residue solutions proves equality of row spaces. This uses the [independent check of the lift](thirteen-available-destinations-for-the-projected-demand-rows.md) only at the original larger sizes.

For the unfiltered real support, make actual injections independently on every permitted placement. Freeze all controls including links and let **both** fields use defects. Each local pattern extends to binary moments after its full owner readings are fixed. The [real Gram construction](thirteen-shared-demands-survive-every-single-record.md#the-real-matrix-after-a-pin) uses the same mean axis and independent centered spaces for different tori. Its pair entries and local triples satisfy the actual binary tables, including permanent singleton consequences. This proves property 1 at both trials. Property 2 was checked above. The untyped tuple of demand aliases is again supplied by the [sixteen-copy test](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md#growing-controls), by the same census conditional on fixed controls.

### Why a change is necessary on the measured tuple

* At three each pair's two top halves form one signed group of size 120. All bottom halves are together with the root. At five the two right halves have respective central coefficients one and two relative to $T$. At both primes every column is active.
* Joining equal or opposite columns across both fields connects the entire tuple. In each pair a left-half comparison at five joins the top and bottom halves together. The [propagated signs](one-signed-count-among-crossed-modular-relations.md) are incompatible with the factor two at five.
* [restrict_five](../experiments/centered_integer_from_arbitrary_projected_charge_rows.py) enforces equal oriented coefficients on each combined top pair. The two top-right quarters force the central coefficient to be zero. Each top-left comparison then kills the remaining corresponding half coefficient. This is independent of bases. Thus both `normalized` and its difference alternative decline. The previous three-copy algorithm would also have to put the same unit on the root and both bottom-right quarters, impossible at five.
* The simultaneous cluster product has at least six distinct 30-site classes per pair. Each individually admits all 31 integer totals by the real placements, exceeding the earlier product cap $n+1$. For the earlier list program, the [rest of the interval and layout argument](three-copies-of-a-demand-site-in-one-bounded-integer.md#checking-the-rest-of-that-reader) is unchanged. For one base observation take fifteen per quarter and $`60+((-\beta-\kappa)\bmod q)`$ at the root in the selected field. This balances all its equations and leaves room to prescribe the same single observation in each separate completion.

Intersect each projected row space with the signed constancy constraints on each recovered rigid group separately. All half coefficients disappear, leaving the two total equations. This time the old normalization works. Verify the resulting vector and both offsets in the **original** spaces. Its magnitudes are one at $`T,B_j`$ and seven at $`C_j`$. Use the previous one-count test. On the numbered inputs the interval starts at $60(1+8r)$ and has width thirteen. The wrong trial needs residue fourteen and fails. The reference `read` procedure attempts this on the same untyped and strided tuples, under the usual verified layouts, on a polynomial clock.

## Controls and limits

* [Scalar test](../experiments/check_rigid_groups_using_only_the_maximum_gram_total.py), 91665545. Ran `raw_values` on 36 directions on a two-bit pair with both polarities and on the pair with a fixed third bit. All extrema agree with direct Boolean optimization. Eighteen lists include additional interior values. With $`x_0+x_1=1`$ and weights $(-1,2)$ the actual totals are $-1,2$ and all four integers from $-1$ through two pass. In a separate timing check an unconstrained third bit with the full triple table took 53 seconds for one direction. That longer run was stopped early. The combinatorial control used 69,312 maxima on 800 small signed and reordered partitions.
* [Simpler crossed halves](../experiments/check_when_crossing_two_half_rows_already_ties.py), 920c3def. In a model with a rigid group left intact, both earlier normalized tests miss the wrong sign in ten of twelve trials with one crossed group. They succeed on two changes of basis. The paired construction instead forces failure on the demand tuple by the two right-quarter coefficients.
* [Crossed replay](../experiments/check_a_signed_scalar_sweep_at_crossed_quarters.py), 920c3def. At 373 sites both words pass all 2,128,184 base clauses. The corresponding sweeps use 102,880 and 102,664 maxima. At 853 sites they recover all six rigid groups in 251,356 and 250,010 maxima. The reported integers are 540 at 373 and 1,513 at 853 for each sign after orientation. In all cases the other trial retains none. Each projected comparison uses four basis and order settings. The large runs supply the proved support-function formula to the sweep and use sparse literal templates for the field rows. Insertions and the 853-site print length are indexed. Neither the large Gram programs nor the full regular matrices were expanded. Eight complete 1,130,296-row miniature entry calls passed.
* **Cheaper acquisition when token incidences are available.** On disjoint banks, aligning the separate token components already gives all the groups and signs needed to impose constancy. Requiring the combined result to be one component can cause a wrapper to decline. This does not hide its computed groups. A proposed obstruction also failed. In the two-clique conflict control on two opposite rows of 133 sites, one added different-site exclusion joins the components and defeats `lists_and_constraints`. Before deleting any comparison both [single neighborhoods](../experiments/recover_token_rows_from_a_simple_conflict_neighborhood.py) and [intersections](../experiments/two_neighborhoods_for_anonymous_demand_capacity.py) recover the original two cliques. Together with the untouched pools [align](../experiments/signs_and_capacities_from_overlapping_token_lists.py) gives sizes 133, 120 and 120. This is a test on the active leaf conflicts. The large printed comparisons use the ordinary banks. The scalar result concerns what can be acquired without those token observations. It gives no superiority claim over arbitrary algorithms using the full tables.
* [RigidSiteSlope.lean](../lean/RigidSiteSlope.lean), e4f9af31. Lean 4.19 with `--trust=0 -DwarningAsError=true` checks `slopeValues`, `unitJump`, `crossing`, `rigidCrossing`, `reveal` and `budget` with at most `propext`, `Classical.choice` and `Quot.sound`. The support function and field transfer are mathematical arguments. The three Python tests use `python3 -Bu` with NumPy.
