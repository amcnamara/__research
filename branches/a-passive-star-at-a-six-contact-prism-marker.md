# A passive star at a six-contact prism marker

Family 947. December 13 UTC, flexible choice f860647b.

## The mixed marker changes between five and six

Use the [numbered three-cycle prism input](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) with the paired triangle representation, one exceptional triangle, and maximum degree six in the simple graph on surviving closed orbits. The queried flag is fixed. Its targets are one open path position and one live closed orbit. Their joint vacancy, up to a known complement, is read by the two exposed names.

* When the paths together touch **at most five** distinct surviving closed orbits, the [common inactive distribution](one-inactive-distribution-at-five-closed-prism-contacts.md) gives a classical polynomial sampler at total variation below $0.2493$.
* For **six** such orbits, a uniform polynomial-time quantum sampler at total variation at most $1/4$ exists if and only if $`\mathrm{NP}\subseteq\mathrm{BQP}`$. This holds for the two names or just their XOR. The forward implication uses exactly six, each touched once, with no disabled orbits. The converse also covers larger numbers of contacts.

Under the external premise $`\mathrm{P}=\mathrm{BQP}`$ the six-contact sampler would therefore imply $`\mathrm{P}=\mathrm{NP}`$. Its existence and the project objectives remain open. This is the linear service image with the specified measurement, with no further assumption of provenance from a guarded translator. [All markers at four contacts](every-marker-on-one-prism-triangle-with-four-closed-contacts.md) and the [five-contact exceptional-boundary comparison](one-exceptional-triangle-at-the-degree-six-prism-marker.md) address different promises.

## Construction and count

Grant the latter comparison's [open paths and root source](one-exceptional-triangle-at-the-degree-six-prism-marker.md#exact-marker-identity). Use five disjoint copies of its simple connected signal graph with $Z$ independent sets, $D$ avoiding its root. Root occupation odds are $r=(Z-D)/D$. Preserve the three paths $X,Y,W$ from exceptional flags $A,B,C$ and their terminal pairs $(A,C),(B,C),(A,B)$. Keep $Y$ of length six with its first and last positions in conflict and its four middle positions matched in order to $W$ of length four.

In the [six-contact construction](../experiments/a_passive_star_at_a_six_contact_prism_marker.py), prepend a position on $X$ before its five root contacts. Its partner is the center of a separate star on six leaves. Make **two** ordinary triangles for every center-leaf exclusion, cycling each leaf's positions through those two triangles. Cycle the center through its path meeting and all twelve leaf meetings. The closed orbit lengths are two and thirteen. Each successor enters a different triangle and every target is used once. Repetition creates one exclusion per leaf in the simple graph. The center has six closed neighbors. The star has 64 sets with center vacant and one with center occupied. All components are linked by $X$ in the full system. The closed graph has six components.

The [rotation decoder](reading-a-path-and-a-closed-orbit-at-the-same-prism-marker.md) sees an ordinary triangle at that first meeting. Query its fixed flag. In the order of `vacancy_probe`, the first three labels of this flag are the consecutive triple starting at one-based index $9(n+3)+1$, for $n$ tied flags. Move the whole row first. With `Split` in color order, the ordinary program reads the singleton at position one, the inverted one negates silence at position zero. Both give XOR one exactly when one of the two moving targets is occupied. The default with all moving flags vacant relative to the tied choices is preserved.

The suffix lemma for lengths $(6,6,4)$ permits only these cases.

| Boundary | Suffixes on $X,Y,W$ | Center | XOR | Selections |
| --- | --- | --- | ---: | ---: |
| Empty | $(0,0,0)$ | vacant | 0 | $64 Z^5$ |
| Empty | $(0,0,0)$ | occupied | 1 | $Z^5$ |
| $A$ | $(6,0,j)$ for each $`0\le j\le4`$ | vacant | 1 | $64 D^5$ each |

Indeed $B$ would force both ends of $Y$ on. At $C$ the full $W$ has an empty terminal pair. An empty boundary forces every path empty. At $A$ the terminal pair of $Y$ is empty and every suffix on $W$ works. All six contacts on $X$ then require vacancy. The center can still be occupied at the empty boundary, and that alternative contributes to the denominator. Each independent set in a legal suffix gives one labelled rotation selection. Thus the exact ground probability of joint vacancy is

```math
 p(r)=\frac{64Z^5}{65Z^5+320D^5}
     =\frac1{1+1/64+5/(1+r)^5}.
```

At the old five-root mixed tap the numerator contains $D/Z$ as an additional signal-dependent factor. The separate center here supplies two fixed counts independent of every signal. This restores a monotone comparison.

## Margins and reduction

At $r=0.065$ and $r=0.73$ the joint vacancy is respectively about $0.21436093$ and $0.74722733$. Thus $`r\le0.065`$ gives physical XOR one with probability above $0.7856$, and $`r\ge0.73`$ gives it below $0.2528$. The inherited [calibrated thermal allowance](one-exceptional-triangle-at-the-degree-six-prism-marker.md) is below $1/4096$ on every comparison. Charge this in addition to the sampler's quarter, in total less than $0.2503$. Compare the empirical frequency of ones to $13/25$. On the separated sides the mean is respectively above $0.535$ and below $0.505$.

Use the [previous insertion proof](one-exceptional-triangle-at-the-degree-six-prism-marker.md#relative-counts-and-the-conditional-implication), including its comb, square attachment, amplifier, treatment of intermediate odds, precision and degree-six hardness transfer. At every threshold replace the activation probe by this mixed probe and use the same orientation for choosing the next interval. The code keeps the previous bound $J$ on the number of decisions and replaces the former sufficient repetition count $m$ at each decision by

```math
 \left\lceil m/9\right\rceil
 =\left\lceil\frac{\mathop{\mathrm{bitlength}}\nolimits(\lceil J/\delta\rceil)}
                          {2(0.015)^2}\right\rceil .
```

Here $`\delta`$ is the overall permitted failure probability. The old schedule used margin $0.005$. The new margin and fresh independent draws give conditional error at most $`\delta/J`$ by Hoeffding on separated decisions. Every transition-band answer remains admissible. This compares sufficient schedules at different thresholds, without claiming an optimal number of draws. Consequently a polynomial-time quantum two-name or XOR sampler on this promise would give quantum relative counts on the same simple six-regular inputs and the stated containment. The reverse direction is the parent comparison's amplified hashing and fair-orientation procedure unchanged.

## Pricing the received comparison

One signal of $E$ edges costs $E+1$ triangles for the exclusions and root. Add thirteen for the center and doubled contacts, and the original six for the exceptional triangle and the two other paths. Thus $T=24+5E$. The [registered inventory](one-exceptional-triangle-at-the-degree-six-prism-marker.md#size-of-the-actual-query) gives

```math
 V=486T,\qquad M=6\lceil(3V+3)/6\rceil,\qquad N=38M/3,\qquad
 P=N(7(2N+31)+6)/2.
```

Each table entry acquires the same multiplier $`2^V3^{M-3V}2^{29(N-2-4V)-14}`$. The two orientations given XOR have equal counts. Charge $570P$ or $750P$ numbered clauses, $90N$ pins, $30(2+4V)+14$ disjoint measured pairs and two tap names. The inherited `physical` wrapper uses the new `Passive.program`, expands each occurrence and passes only these four received fields to the candidate sampler. Signal depth is logarithmic in inverse precision. The five disjoint expansions and the entire print remain polynomial. The counting transfer needs no sample from any selected floor key.

## Reproduction and limits

Signed source `e001e4f8`. Run the [mass and insertion checker](../experiments/check_all_masses_of_a_passive_prism_star.py) and [measured frame checker](../experiments/check_both_named_signs_of_a_passive_prism_star.py) with NetworkX and NumPy.

| Rooted signal | Labelled triples | Path active | Both vacant | Center active | Ground XOR one |
| --- | ---: | ---: | ---: | ---: | ---: |
| A doubled edge | 1,836 | 10,240 | 15,552 | 243 | 0.402650 |
| Triangle | 2,106 | 77,760 | 65,536 | 1,024 | 0.545898 |
| Three triangles sharing their root | 3,726 | 4,591,650,240 | 1,101,463,552 | 17,210,368 | 0.807110 |
| Root adjacent to both hubs of two disjoint two-triangle fans | 5,076 | 3,200,000,000,000 | 12,432,911,673,664 | 194,264,244,901 | 0.214458 |

Each sign was tested for every row above. The labelled path recurrence reconstructed all seven masses before aggregation. The old five-contact reader declined each six-contact instance. Both default and sector service lifts were checked. In a preliminary count with a forest cut it was essential to check the center bit of the required-orbit mask. Other required orbits can occur when the center is vacant.

A smaller measured test retained a single doubled-edge signal, one leaf and two free suffix positions. Its three masses were $12,6,3$. The old coin's joint absence interval covered $6/21$ and its label interval covered the appropriate signed probability. At each sign the actual predecoded measurement frame had 184,756 bundles, 583,274 pairs, and floor XOR counts $(6,15)$ times the common factor. Taps were $(295409,295410)$ and $(293399,293400)$. Two forced sectors and one positive-temperature draw on each frame gave six full exterior lifts. Every energy, observation and forced XOR checked. The measured tests started after clause decoding. No full registered print or sampler at the hard calibration was run.

At threshold $3/4$ and tolerance $1/128$ on a triangle, the depth is 100 and the charged input has about $`8.50\cdot10^{154}`$ pivots. This size was evaluated with integers. The insertion simulation used exact reference counts and outward propagation through the amplifier. It allowed arbitrary choices between the two certified extremes and fed integral replies just beyond the safety margins. At error $1/5$ and failure $1/10$ the counts of comparisons and charged draws are as follows.

| Graph | Exact count | Estimate | Decisions | Transition choices | Draws |
| --- | ---: | ---: | ---: | ---: | ---: |
| $`K_7`$ | 8 | 8.00437 | 546 | 0 | 15,773,394 |
| $`K_{6,6}`$ | 127 | 127.03907 | 1,008 | 8 | 31,360,896 |
| Two disjoint $`K_7`$ | 64 | 64.02605 | 1,176 | 8 | 36,587,712 |

[Lean 4.19.0](../lean/PassivePrismStar.lean) at trust zero imports [OnePrismTriangle](../lean/OnePrismTriangle.lean). Compile that module first into a temporary `LEAN_PATH`. The new `readout` and `robust` use `propext`, `Classical.choice` and `Quot.sound`. The inequalities `lowOdds` and `highOdds` use `propext` and `Quot.sound`. These verify the three possible modes, the cleared fifth-power inequalities for arbitrary admissible counts and the common-denominator perturbation bound. The geometry, calibration and complexity transfer use the arguments above.
