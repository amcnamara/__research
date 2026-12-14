# Two fifths error with two unpinned syndrome positions

Let $M$ be a binary $N$ by $N$ matrix with three ones in every row and column and $t=N/8$ integral. A marked coordinate is one on some kernel word, and every such word has weight greater than $2t$. Given a displacement $`\sigma`$, fix all but two coordinates of the first address. The eligible addresses are

```math
 S=\{s:\ s\text{ agrees with the pins},\space
 \exists x,z\quad Mx=s,\ Mz=s+\sigma,\ |x|,|z|\le t\}.
```

Supply one member $`s_0`$ of $S$. The task is to sample the **uniform law on distinct first addresses** in total variation (TV). The output is measured and may include invalid answers. Representatives are neither requested nor counted. The lower bound allows the two words witnessing $`s_0`$ to be given as well.

**Threshold.** At error $2/5$ a classical polynomial-time algorithm works with at most $4N+6$ fair bits. For each fixed $`0<\epsilon<2/5`$ the existence of a polynomial-time sampler at error $`\epsilon`$ is equivalent to SAT in RP for randomized classical computation, or SAT in BQP for quantum computation. This holds with bounded clocks and also with expected polynomial clocks. In the lower direction all pins are zero, $`s_0=0`$ and the public nonzero displacement is one pad column. Under the external premise $`P=\mathsf{BQP}`$ an efficient quantum sampler strictly below the threshold would give $P=NP$. This leaves the existence of that sampler open.

The [two linked blocks](two-independent-taps-for-the-pinned-prism-sampler.md) at `6a6532f1` distinguish a point from the full four-point law up to strict error $3/8$. No binary comparison of uniform subsets containing the displayed point can do better, since their common mass there is at least $1/4$. Here a comparison among **four** possibilities instead removes an infeasible prefix whenever only one of the four has an extension. This is membership comparability in the sense of [Ogihara](https://epubs.siam.org/doi/abs/10.1137/S0097539793258131). We use the archive's [four-prefix deletion](one-ternary-energy-query-for-two-sibling-sat-restrictions.md#a-comparison-of-two-children-pays-for-an-original-word). The new steps are realizing the four laws on protected physical inputs, pricing their event errors and attaining the endpoint on a bounded fair tape.

## The coin at equality

Name the displayed setting 0 and the other three 1, 2 and 3, translating by the displayed bits if necessary. The distribution

```math
 (3/5,2/15,2/15,2/15)
```

works on every support containing 0. For a support of size $s$ its overlap with the uniform law is the sum over the support of the smaller probability at each point. The TV errors at sizes 1 through 4 are respectively $2/5,11/30,2/5,7/20$.

This is the only single distribution on the four names at error at most $2/5$ for all these supports. The singleton requires mass at least $3/5$ at 0. Each pair among the three other names needs joint mass at least $2/3-2/5=4/15$ by the support consisting of that pair and 0. Summing forces equality everywhere. Any stray output can first be mapped to 0, since this preserves the target law.

A bounded fair tape cannot realize those fixed probabilities exactly. It can cheaply use the printed verifier to obtain the required one-sided rounding correction. Take $`W=2^{2N+6}`$ equal tickets and $`b=\lfloor 2W/15\rfloor`$.

1. Allocate $b$ tickets to each nondisplayed answer, regardless of validity. These output the full first address with the corresponding two bits.
2. Reserve $W/16$ further tickets. On this event draw two independent uniform $N$-bit words and check both weights, both syndromes, the pins on the first and the prescribed displacement. If they pass, return the first syndrome.
3. Otherwise output the displayed address. No retries are used.

For $s=1$ the error is $`3b/W\le2/5`$. Otherwise the displayed probability stays above $1/2$, since it loses at most $1/16$ from an initial mass of at least $3/5$. Every other valid answer gains at least $`2^{-2N}/16=4/W`$ from one witnessing pair. Its final probability exceeds $2/15$. Thus each valid answer contributes at least as much to the overlap as under the fixed coin. Extra lifts cannot hurt. This verifies the endpoint on arbitrary pins with two free positions and a known member. The uniform law of the actual short words could be very different.

## Printing any three inclusion tests on these two positions

Given **three** SAT instances, write a single matrix and pair such that

```math
 S=\{0\}\ \cup\ \{i\in\{1,2,3\}:\text{instance } i\text{ is satisfiable}\}.
```

The names $1,2,3$ represent the two unit settings and their sum in order. The construction uses no satisfiability information. In particular, a negative instance can have both normalized marker values as formal linear solutions.

### Source blocks

Use the [marked SAT reduction](the-entropy-of-arbitrary-pairs-of-reached-sat-syndromes.md#deciding-whether-there-is-a-pair) at `79b02328`, with a fresh input forced to zero in each real mode. Use the [order-20 field encoder](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#protecting-a-designated-answer) at `e2fa3010` with a common sufficiently large field for the three inputs. Increasing the power of four to dominate the largest size preserves its degree and hit estimates. Thus all three dense lengths are $`B=Q^{80}`$. Each dense word has homogeneous image constraints, a total $`h_i`$ and a marked diagonal $`m_i`$ given by binary linear forms. Retain these parent facts.

* The dense positions are partitioned into public zero-sum triples and omitted zeros. A genuine solution has $`h_i=1`$, $`m_i=0`$ and dense weight at most $`(649/2^{20})B\lt B/8`$. The zero word has both outputs zero.
* Every word with $`m_i=1`$ activates the absent label and costs at least $21B/64$, for **either total**. On an unsatisfiable input every word with $`h_i=1`$ costs at least this much, since a diagonal is active and all labels are absent.
* The two formal pigeon-mode tensors have total one and opposite marked values. Their sum supplies a homogeneous marked word with total zero.

Use independent image equations, at most $B$ per source. The matrix uses a single common marked value $m$, imposing $`m_1=m_2=m_3`$ and designating one copy of $`m_1`$. Add an auxiliary bit $`w_i=h_i+m_i`$ for each block. Its extra triple is $`(h_i,m_i,w_i)`$. Set the two free entries to

```math
 q_1=h_1+h_3,\qquad q_2=h_2+h_3 .
```

This permits two formal activations to mimic the third syndrome. The weight check below is essential.

### Rows, columns and padding

Split all long checks into ternary parity equations. Calculate each form $`h_i,m_i`$ into a separate variable, with a binary equality even for a single input. Include the three defining rows for $`w_i`$, the marker equalities and the two binary positions for the displayed sums. For an abstract variable with $r$ occurrences make a path of $`\max(1,r)`$ copies tied by binary equality rows, one occurrence per copy. The first copy has degree at most two. Every nonconstant wire and parity helper is included.

Suppose this core has $n$ columns, $f$ rows and $E$ incidences. Duplicate it. For each public dense triple attach a chain of $k=6B^2$ repeated triples, using the [three-check construction](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md#recovering-the-entire-one-eighth-delay). Write $L=kB$. For each of the three new triples use $L/6$ layers. The triples are disjoint as variable sets, even though the three marker variables are tied. Each chain transmits all three bits by its within-layer equation and the two equations linking successive layers. Replace one twin tie at the first copy of each participating variable by two ties to the respective chain endpoints. Otherwise tie every unused incidence to its twin.

For $J$ chains the number of remaining empty row positions is

```math
 2(3f-E)+(3n-E)+3J=3G,\qquad G=2f+n-E+J .
```

Fill these with the three external positions from each of $G$ five-column groups. There are at least two groups since $`G\ge J\ge3`$. In the first two groups release the first row and [route its two equal taps](two-independent-taps-for-the-pinned-prism-sampler.md#one-control-for-both-total-checks) to the two copies of the corresponding binary sum. The local equations force exactly the two advertised sums and leave every other tap zero. All copy and chain ties therefore still hold. Conversely any valid dense choices with matching marks extend to a word with those two entries. All other first-address rows are pinned to zero.

Set $D=2n+5G$ and let $U$ count omitted dense coordinates over the three blocks. The dense chains use $3L-kU$ positions and the three extra chains use $3L/2$. Add a disjoint circulant of consecutive triples on $kU+7D$ positions. All rows and columns now have degree three and no row repeats a variable, so their numbers coincide. This gives

```math
 N=9L/2+8D,\qquad t=N/8=9L/16+D .
```

The core and all groups cost $D=O(B^2)$ by the row and form counts. Take $`L\ge16`$ and $`12D\lt L`$, increasing the common field if necessary. The length and generation time are polynomial for fixed order. The pad has at least three sites. Use its first column for $`\sigma`$ and the public lifts zero and that site's unit word. They cost zero and one.

### Why the allowed activations are exact

The new triple costs $L/3$ in its chain whenever $`h_i`$ or $`m_i`$ is one. Each dense bit contributes its value exactly $k$ times in its chains, with the omitted bits always zero. Every other nonpad cost fits within $D$.

| Event | Cost comparison |
|---|---|
| One genuine activation, its mate included in the bound | $`L/3+L/8+D+1\le t`$ |
| At least two activations | $`2L/3>t`$ |
| An unsatisfiable activation | $`L/3+21L/64>t`$ |
| Common mark one | $`3(L/3+21L/64)>2t`$ |

These compare individual words with the relevant limit. For the first line use a real selection in the desired block, zero in the others and either zero or the unit pad word. The overhead of the two active tap groups, even when both are used, is included in $D$. The last three inequalities follow from $`12D\lt L`$. The homogeneous marked fiber is nonempty by taking all three marked total-zero words and extending them. This proves both the protection promise and the exact support claimed above. The padding cannot improve a lower bound.

## Deleting one of four prefixes

Maintain at most three prefixes of assignments to the original SAT formula. Begin with the empty prefix. At the next variable split all retained prefixes on its two possible values. While at least four remain select four, called $`P_0,P_1,P_2,P_3`$.

For each $i=1,2,3$ the corresponding SAT instance asks whether either of the **other two** prefixes among $`P_1,P_2,P_3`$ extends. Use the original formula and a fresh bit selecting one of those prefixes, with binary implications forcing each selected pin. Each binary clause becomes two proper ternary clauses with opposite literals on a fresh site. This preserves existence of a completion. Supply these three formulas to the single construction above. No comparison of counts of satisfying assignments is used.

Take fresh independent samples, recording the two free bits even on an invalid proposal. Map missing answers to 0. Use empirical probabilities $r,a,b,c$ for names $0,1,2,3$. With high probability, for the singleton 0 and the three pairs among the other names the empirical errors relative to the ideal law are all **strictly below $`2/5`$**. Indeed for margin $`\gamma=2/5-\epsilon`$ truncate any expected clock to lose at most $`\gamma/4`$, then estimate each event to $`\gamma/2`$. For an input with $v$ variables, $`O(\gamma^{-2}\log(v+2))`$ independent calls per comparison suffice by Hoeffding and a union bound over at most $3v$ comparisons. Apply the tail bound conditionally on each past transcript and choose the constant for total failure below $1/4$.

* If $`r<3/5`$, delete $`P_0`$. If it were the unique extendible prefix among the four, all three tests would be negative and the point law would force $`r>3/5`$.
* Otherwise delete the prefix $`P_i`$ at a largest nonzero-name frequency, choosing any maximizer. The complementary pair of nonzero names has measured mass at most $`2(1-r)/3\le4/15`$. If $`P_i`$ were the unique extendible one, the eligible names would be 0 and exactly this pair, so the measured pair mass would exceed $2/3-2/5=4/15$.

Thus no comparison deletes the last feasible prefix. The rule remains valid with several completions, even at ties in the measured frequencies. Check all surviving full assignments directly. This yields randomized one-sided SAT search or quantum bounded-error SAT search, respectively.

Conversely, each of the three other settings is tested by an NP query for two words. With the corresponding SAT decision algorithm, amplify those three calls to total error below $`\epsilon/2`$ and sample the identified support to within $`\epsilon/2`$ by rounding on a bounded fair tape. The [projected sampler](one-batch-for-distinct-paired-syndromes-under-rare-pins.md) also gives exact expected-time sampling under the respective decision premise. The bounded-fair-tape equivalence is stated only for positive error, since three equiprobable outcomes already pose an exact divisibility obstruction. The unconditional endpoint above allows invalid outputs. Requiring valid outputs changes it, as the point versus full law would then force positive evidence of satisfiability.

## A single event of the same two entries

There is a direct corollary for reading **one bit**. Fix a Boolean event on the two release bits measured relative to the displayed address. Complement the event if necessary to make it zero there. Suppose $c$ of the three other settings give one. For $c=0$ return the known answer. For $`1\le c\le3`$ the inclusive easy threshold is

```math
 \rho_c=\frac{c}{2(c+1)} .
```

Indeed the event has mean at most $c/(c+1)$ on every allowed support. The same eight-support construction attains zero versus this maximum. Use the same SAT instance for each setting giving one, and a contradiction for each remaining nondefault setting. The support is either the singleton or the displayed member together with all $c$ other selected settings. Thus every fixed positive error below $`\rho_c`$ gives SAT decision by comparing independent draws with $`\rho_c`$. The converse again uses three membership tests.

At equality, the constant probability $`\rho_c`$ suffices. To use a bounded fair tape, spend $`\lfloor W\rho_c\rfloor`$ tickets on one, reserve the same $W/16$ tickets for the verified pair test, and return the event there if verification passes. Otherwise return zero. For zero mean there can be no correction toward one. For positive mean the event has mass at least $1/4$, and some verifying pair adds at least $4/W$ to the rounded probability. Thus this output probability is at least $`\rho_c`$ and at most $`\rho_c+1/16`$, within $`\rho_c`$ throughout.

In particular each released row and their XOR have $c=2$, so the threshold for any one of these bits is $1/3$. The OR after translating by the displayed setting has $c=3$, with threshold $3/8$. These are separate event samplers. The four-prefix argument uses several frequencies from **one distribution**, which permits the larger joint threshold. These events are functions of the two syndrome checks. The protected coordinate of a representative is a different bit.

## Reproduction and limits

[Constructor and fair sampler](../experiments/two_syndrome_positions_for_three_distinct_sat_answers.py) and [checker](../experiments/check_two_fifths_on_the_two_free_syndrome_rows.py), originally signed `0bc282a1`. The event corollary adds checks of the seven nonempty events excluding the known setting on the same histograms. Run the checker using Python 3 and NumPy. The finite matrices use the two dense 16-bit controls of [the copied-row comparison](two-unpinned-syndrome-rows-and-a-public-pad-shift.md#literal-and-formal-checks). Their light normalized weight is exactly one eighth. Each marked word costs ten of the sixteen dense positions. The growing argument uses the field inequalities. The finite programs use machine-sized indices for the printed arrays.

* With $k=900$ the eight truth triples give exactly the eight possible supports on 71,536 to 71,920 checks. Binary elimination of every row left nullity 130 or 132. The equal last pair in each of 128 tap groups, two independent global directions and the optional two period-three pad directions span the kernel. The two global directions are simultaneous activation and common mark. Checking both bits, all activation triples and both pad settings suffices. Independent tap flips cost zero or two extra bits. Every nonzero pad direction has weight above two, so toggling one pad singleton cannot lower either minimum.
* With only blocks 2 and 3 light, the first minima at names 0 through 3 were 0, 13,233, 6,617 and 6,622, each increasing by one at the mate. The excluded name 1 is cheaper via simultaneous activation of 2 and 3 than via its own heavy block. The delay is 8,958 and the marked distance is 41,540.
* Adding homogeneous equations into the total and marker forms tests nonunary computations. This raised $D$ to 1,446. The $k=900$ budget test failed since $`12D=17,352>14,400=L`$. Using the specified $6B^2=1,536$ layers gave 122,160 rows of rank 121,956 and delay 15,270. The marked distance was 70,916. For blocks 1 and 3 light, the first minima were 0, 11,289, 22,577 and 11,294. This check measures the helper cost explicitly.
* The correction test used all 969 histograms of a four-bit joint witness yielding the three possible nondefault answers or no correction. The worst TV at support size three was $151/384$ with correction. Bare downward rounding exceeded $2/5$. The physical calls also checked prescribed successful and failed tapes at every choice of displayed member. A separate pruning check carried out 458,752 deletions over all 65,536 four-input Boolean truth tables using the measured supports and distributions at TV at most $119/300$.

[TwoFifthsSyndromeSupport.lean](../lean/TwoFifthsSyndromeSupport.lean), signed `1e1fbc8e`. In a fresh directory with the pinned `lean-toolchain` run `lean --trust=0 -DwarningAsError=true TwoFifthsSyndromeSupport.lean`. Under Lean 4.19.0, `oneControl` was axiom-free, `excludedPair` used `propext` and `Quot.sound`, and `costs`, `keep`, `uniqueCoin`, `correction` and `overlap` also used `Classical.choice`. The formal statements cover the activation arithmetic, prefix retention under the stated event inequalities and the common-denominator bounds. In `overlap` use only the conjunct for the support size at hand, assigning unused dummy masses the denominator. The archive's source encoding, regularization and probabilistic transfer remain mathematical arguments.
