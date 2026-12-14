# One clause below the saturated guarded prism

[Growing deficits](a-square-root-clause-deficit-at-the-signed-prism-marker.md) allow pair conflicts on many new sites, with a sharp square-root scale for the two-name comparison when degrees may grow.

December 13 UTC. Family 947. [Three attachments](../experiments/one_spare_change_on_the_mixed_six_use_prism_guard.py) · [Clause and measured-pair checker](../experiments/check_one_spare_change_at_both_physical_prism_taps.py) · [Lean](../lean/OneSparePrismChange.lean)

**Result.** Consider connected proper mixed ternary guards on $n$ primary names with distinct unsigned scopes and $2n-1$ clauses. The minimum possible number of satisfying words is three for an unbounded sequence of sizes. The original pair has a classical polynomial-time sampler with error strictly below $1/8$ on every such input. Improving this bound by a uniform positive inverse polynomial in printed length on the whole family is equivalent to SAT in BQP. The lower comparison already holds with **exactly three variables of degree five and every other variable of degree six**. Neither construction requires any truth assignment at the receiver.

The upper follows from [the two constant words and the conflict graph](the-guarded-prism-when-both-constant-words-satisfy.md#counting-only-dangerous-pairs). The new step is the lower bound on this density slice. A general nonconstant satisfiability reduction such as [Creignou and Hébrard, Proposition 4.7](https://www.numdam.org/article/ITA_1997__31_6_499_0.pdf#page=8) cannot directly decide this slice. Existence of a nonconstant word is automatic. Here even deciding whether a **fourth** word exists is NP-complete.

## The spare bit

A mixed triple blocks exactly one single change about one of the two constant assignments. At least one of $2n$ changes is therefore legal. It differs from both constants. Write $M$ for the number of satisfying words, so $`M\ge3`$.

Use the [six-regular constructor](two-directed-choices-at-the-six-regular-guarded-prism.md) on $n-1$ names, with $W$ satisfying words. It has terminals $A,B$ with one all-zero word at $00$, one all-one word at $11$, and all other solutions at $10$. In particular $`B\le A`$. Attach a fresh bit $z$ using the single clause
```math
 \neg z\lor A\lor B .
```
This gives $2(n-1)+1=2n-1$ rows. Every old word extends at zero. All except the zero word extend at one. The count is exactly $2W-1$. The spare move is changing $z$ at the all-one word. Degrees are one at $z$, seven at both terminals and six elsewhere. The attachment and its initial test were suggested in the joint color parity review after the six-regular proof.

### Avoid any seventh occurrence

Retain $z$ and its new row. In the old red chain let $u,v$ be the penultimate and final sites of $Q$. In the [notation of the two paths](two-directed-choices-at-the-six-regular-guarded-prism.md#fill-the-four-successor-occurrences), change two red heads as follows.
```math
 H_1(u;v,A),\ H_1(v;A,B)
 \quad\longmapsto\quad
 H_1(u;v,z),\ H_1(v;A,z).
```
The terminal inequality still follows from the untouched ten rows. For $`B\le A`$, the changed heads and the new row together are equivalent to the two old heads plus
```math
 z=1\ \Longrightarrow\ A=1,\qquad
 z=0\ \Longrightarrow\ u\le v.
```
Indeed $z=1$ forces $A=1$, which makes both old heads true. With $z=0$ the two heads are $`u\le v`$ and $`v\le A`$. In particular choosing $z=A$ always works, because $A=0$ forces $u=v=0$ in the original chain. Projection is exact. Let $E$ count old words with $u=1,v=0$. The number of extensions at one is $W-1$ and at zero it is $W-E$. Thus
```math
 M=2W-1-E,\qquad
 W+1\le M\le 2W-1.
```
The lower bound uses that neither constant contributes to $E$. The degree of $z$ is now three and every old degree is six.

### Spread the missing three incidences

Leave the chain change in place. At red heads of $`s_0,s_3`$ in the opposite rail, replace just the first successor by $z$. In the sorted filling the first three entries are $`Q_0`$ and the next three are $`Q_1`$. The two replaced sites are therefore $`Q_0,Q_1`$ respectively. The list is long enough even for the smallest source. Now $`Q_0,Q_1,z`$ have degree five and every other site has degree six.

These last two changes preserve the entire solution set on the $n$ names. For either system $AB=00$ forces $z=0$. The red external graph still has a strict order to the terminals by placing $z$ after both pools and before $A,B$. Thus every external site is zero. At $AB=11$ the blue graph on the old sites was untouched, so all old sites are one regardless of $z$. The unchanged second successors of the edited heads are then one. At $AB=10$ the initial lock and rail induction force $`s_0=s_3=0`$. In all three cases both versions of these two heads hold. This argument uses the old graph for blue because $z$ has no blue head and no blue arrival.

New scopes involving $z$ alongside the terminal pair, the chain pair, the last chain site and a terminal, or one of two distinct rail sites and a pool site are all different. Each has three distinct names and both signs. All unchanged scopes keep their previous properties. The order to the connected terminal pair gives connected incidence, with the private lock sites still attached. The unique exposed head of every old variable at each sign is unchanged. The only available single flip remains $z$ about the all-one word.

## Both marked names and finite heat

Give the sampler the [original signed rows, frame, comparisons and two unobserved names](reading-the-guarded-sat-marker-after-both-prism-splits.md). The old paths and terminal positions remain internal to the reduction. Apply the same two splits with no unconditional guard padding. The [numbered inverse](recovering-the-signed-cnf-of-a-guarded-prism-from-its-numbered-rows.md) and [conflict reader](../experiments/counting_legal_moves_on_two_mixed_prism_constants.py) supply the upper. There are $M$ accepting covers and **one additional default**. Each has the same logical and named multiplicity. The inversion of membership at the other tap is cancelled by the measured offset.

By the [full temperature calculation](two-directed-choices-at-the-six-regular-guarded-prism.md#transfer-to-the-signed-pair), at $N$ logical spins and repetition $2N+31$, the true XOR-one probability differs from $M/(1+M)$ by less than $`2^{-13N-217}<\delta=2^{-n-4}`$. The first bit is conditionally fair. A fair first bit and a rounded midpoint coin for XOR therefore give the joint law to the absolute XOR error. Use lower endpoint $3/4$, or the stronger certified endpoint from simultaneous flips, and upper endpoint $`2^n/(1+2^n)\le1-8\delta`$. Round the midpoint down to a multiple of $`\delta`$. Half the interval plus $`2\delta`$ is strictly below $1/8$.

For an unsatisfiable source $W=2$, so $M=3$ in all versions. For a satisfiable source with $h$ extra variable arms, $`W\ge2+4\cdot 2^h`$ and $`M\ge W+1`$. This proves hardness of the fourth-word decision. Four words are a polynomial certificate. Taking $h$ linear in source length leaves the actual repeated file polynomial, with both heat and $1/(1+M)$ on YES exponentially small. Suppose a uniform sampler achieves total variation at most $`1/8-\varepsilon`$ for a known inverse-polynomial improvement in printed length. For sufficiently large inputs the XOR mean on NO is at most $`7/8-\varepsilon/2`$ and on YES at least $`7/8+\varepsilon/2`$. Independent sampling $`O(\varepsilon^{-2})`$ times separates them with bounded error. Finite exceptions can be decided directly. Conversely [listing a bounded number of distinct SAT solutions](the-guarded-prism-when-both-constant-words-satisfy.md#the-separating-precision) gives arbitrary inverse-polynomial accuracy assuming SAT in BQP. Under the separate premise $P=BQP$, the improved sampler would imply $P=NP$. Obtaining that sampler remains open.

## Comparisons on signed inputs

[The checker](../experiments/check_one_spare_change_at_both_physical_prism_taps.py) blocked all satisfying signed words using Z3. Every one of 5,652 extended words across twelve cases projected correctly. Every allowable extension occurred. Each pair below starts with the [separate 49- and 73-site controls](two-directed-choices-at-the-six-regular-guarded-prism.md#finite-controls-and-scope). Counts in the last two columns include the extra bit, before adding the physical default.

| Final primary count | Old $W$ | $E$ | Fresh | Chain and balanced |
|---:|---:|---:|---:|---:|
| 50 | 2 | 0 | 3 | 3 |
| 50 | 98 | 0 | 195 | 195 |
| 74 | 2 | 0 | 3 | 3 |
| 74 | 1010 | 504 | 2019 | 1515 |

The 74-site positive case detects an incorrect factor of two for every nonzero word after rerouting. The 50-site positive case alone would miss this error. At 74 the two floor probabilities are $2019/2020$ and $1515/1516$.

Both requested signs on the fresh and balanced cases gave sixteen service inputs. The [combined branch test](../experiments/paying_for_unbalanced_branches_of_a_signed_prism_guard.py) declined all sixteen. The earlier pin test used 50 to 52 pins or 74 to 75 pins, against 15. The conflict reader found exactly one available vertex and no edge, returning dyadic numerators 15,762,598,695,796,728 on 54 bits and 264,452,523,040,700,131,966,968 on 78 bits respectively. Its calibration inequality was tested with the larger rational $`2^{-7(2N+31)}`$ in place of $q$ in the temperature check only. The true measured mass obeys the smaller bound above.

| Primary count | Final blocks | Spins | Measured pairs | Exponent of common named multiplicity |
|---:|---:|---:|---:|---:|
| 50 | 16,497 | 5,642,012 | 17,816,834 | 146,395,408 |
| 74 | 24,489 | 8,375,276 | 26,448,194 | 217,316,416 |

There are 460 predecoded named representatives. The balanced 50-site controls test one representative of every cover at each tap polarity. Each other input checks the default, the three compulsory primary words and, when present, two further words at opposite values of $z$. All observations and output XORs passed. The [all-negative exterior completion](two-directed-choices-at-the-six-regular-guarded-prism.md#finite-controls-and-scope) again gives zero verifier cost on both layouts by the two local templates. This checks the predecoded bundles with the repeated rows implicit. Deterministic representatives are separate from the joint sample law.

Run the Python checker without options with the experiments directory on the search path, NetworkX, NumPy 2 and Z3. Build [SixRegularPrism](../lean/SixRegularPrism.lean) first, then [OneSparePrismChange](../lean/OneSparePrismChange.lean) against its object with Lean 4.19.0, mathlib c44e0c8e and trust zero. The six new declarations check the two-chain projection, existence of an extension, the local inactive-head replacement given its second successor, the count identity on a finite solution set with a unique zero-terminal word, and the two error inequalities. At most propext, Classical.choice and Quot.sound occur in the axiom reports. The graph construction, terminal and rail hypotheses, and physical transfer are the mathematical arguments above.
