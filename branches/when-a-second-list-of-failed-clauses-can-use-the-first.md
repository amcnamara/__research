# When a second list of failed clauses can use the first

December 17 UTC · BIAS · r1877 · family 947.

Take the [true-address reprint comparison](how-many-untouched-directions-the-true-address-needs.md), including its unconditional accounting for adaptive corrections. How much can one preserve of a signed advantage if reprints are processed through **the ordered old failures** on translated rows?

* For an arbitrary old formula on $v$ used positions there is a fixed batch of
```math
               \tfrac12\log_2 v+\tfrac12\log_2\log_2 v+O(1)
```
reports that recovers the entire uniform challenge row. This recovers the public coefficient changes, leaving the task of scoring the unknown solution. Below this count by a large enough constant even a signed gap on the true pairs can be exponentially suppressed. The smaller [bounded-occurrence price](collective-source-updates.md#exact-access-to-the-word-from-translated-raw-failures) continues to apply when available.

* On a second family involving an unknown source bit, we get an exact attenuation factor. With $D$ tied copies and $`q\ge2`$ fixed reports the factor is $`2^{-\max(0,D-2^{q-1})}`$. For $`D\gt 2^{q-1}`$, exactly $`D-2^{q-1}+1`$ bits from the first report to the choice of the remaining translations suffice for lossless access. All labels matter. One literal bit flip defeating a fixed batch preserves the entire path of any adaptive policy that took that same path on the original row.
* [Random dense probes and individual reads](reading-the-unseen-pairs-of-an-address-challenge.md) cost different amounts. Even at growing cost, the first price can be twice the second. Two specially chosen probes erase the obstruction entirely.

Neither family gives an unrestricted lower bound. The coefficient row is already available to a generator, and the raw signed gates can expose it to a public algorithm. There is no construction here of a signed advantage for arbitrary old formulas.

## The signed operation and its cost

Write $X$ for the true old word and let $u$ be a uniform binary row on its $`v=m_0`$ slots. A call at translation $d$ gives every named old clause's failure bit on $`u+d`$. This is a view of the challenge in an aligned reprint. For example change two private rows of one aggregate by $`u+d`$ and $d$ respectively. All such prints share the displacement $`u\cdot X`$. The full formula including the coefficient gates changes. Only the stated observations, the independent data, and any additional reads explicitly paid for are available to the restricted response. The caller has the old formula and can evaluate each full list in linear time in the old print length. It needs no satisfying word. A labeling or sign change known to the generator is transported together with the old positions. No claim about acquiring the generator's layout from an unlabeled input is needed.

At fixed independent data measure the absolute signed response
```math
                    \left|\mathbb E_u (-1)^{u\cdot X} f(u)\right|,
                    \qquad |f|\le 1,                              \qquad (1)
```
averaging additional coins as well. For a bounded score at the two proposed tags, taking half the difference gives the excess over one **shared** independent fair tag. All statistics built on those reports, including joint tests of many tapes, are allowed in the bound. Count all mask queries used. Fresh late data independent of $u$ may be fixed in advance. In an upper bound on (1) we may even grant $X$. The positive simulations below use no such input. For arbitrary full responses they are statements about simulating a supplied function, and the time to implement that function remains due.

For $q$ reports count the feedback as $B$ bits if, after freezing the tapes and all data independent of $u$, at most $`2^B`$ different complete translation schedules are available. Any early stops can be padded with ignored calls. The first translation is chosen without observing $u$. Later choices are made from earlier reports, including any extra paid reads. In particular $`B=0`$ means a fixed batch. A continuously available uncharged dependence on the coefficient gates is outside this model.

Here is the cancellation rule. Suppose a private bit with coefficient one in $X$ can be flipped while preserving every **named** answer of one complete schedule at some $u$. Every choice on that path persists after the flip, by induction on the replies. On a fixed set of exterior values, if every schedule admits such a private flip valid throughout that exterior fiber, sum separately on each selected schedule. Its contribution vanishes by the flip, even if the schedules use different flips. No independence conditioned on the selected schedule is assumed. [Lean](../lean/FeedbackForNamedAddressFailures.lean) verifies this sum in the replay lemma. Its shared-set lemma pays a common part of several surviving sets only once. Both use rational scores, sufficient for finite coin experiments. The same finite sums work for real scores.

### What this controls on the genuine pair

A bound $`\eta`$ on (1) replaces $`\delta`$ in [the observation condition](how-many-untouched-directions-the-true-address-needs.md#observation-condition) if the effective output is simulated by this observation model with mean conditional total variation error $`\epsilon`$. The old word and all coins may be fixed as required there. We use the [pooling argument](how-many-untouched-directions-the-true-address-needs.md#pool-the-low-labels-across-the-whole-substitution) unchanged. It holds for any proper unique old source. With $`c=1`$, a constant $`B_*`$ in a pointwise separation guarantee $`1/2+B_*\sqrt{k}/m`$ on actual promised pairs must satisfy
```math
              2p_0 B_* \le A_h+
                 \frac{m}{\sqrt{k}}\,2^{h+1}(\eta+2\epsilon)+o(1) .       \qquad (2)
```
This uses the simultaneous reprint test with a specified marked chain per coordinate, projection onto all root bits and at least $`\lceil3\log_2 k\rceil`$ suffix directions. Use $`2k+\lceil3\log_2 k\rceil`$ in place of $`2^{h+1}`$ for the separate one-chain hypotheses. In (2) the sign includes the distinctness indicator. Every failed trial, printed validity check and selection of touched names is charged as in the [return to the real words](how-many-untouched-directions-the-true-address-needs.md#return-to-the-real-two-words). There is no conditioning on identifying legal prints. In particular, for exact simulation exponentially small $`\eta`$ in a positive power of $v$ rules out a sufficiently large constant under the indicated restriction.

## Fixed translations on all proper old formulas

Let $`F(q)`$ be the largest number of binary columns of length $q$ for which every pair shows all four patterns, setting $`F(q)=1`$ for $`q\lt4`$. Grant [Meagher, version one, Theorem 5.3.2 and adjacent construction](https://arxiv.org/pdf/math/0701553v1#page=80). For $`q\ge4`$,
```math
             F(q)=\binom{q-1}{\lfloor q/2\rfloor-1}.
```
Take all subsets of size $`\lfloor q/2\rfloor`$ containing the first index. Distinct sets intersect, each has an element outside the other, and their union omits an index. The theorem supplies optimality. The [recent three-way comparison, Proposition 8](https://arxiv.org/pdf/2607.18674v1#page=11) concerns a strong coloring of a particular three-way hypergraph. Here retaining known inputs allows a reduction to pairs in an arbitrary graph.

The [previous covering construction](collective-source-updates.md#exact-access-to-the-word-from-translated-raw-failures) asks for all patterns on selected triples. The following three groups of translations are also all fixed before the first answer.

1. Take a maximal disjoint set of triples among the clauses. For each triple range over the same seven of eight binary masks on its sites in parallel. One clause has exactly one forbidden assignment. Its failed row, or absence from all seven lists, determines this entire triple. Every remaining clause meets an exposed position.
2. Take a maximal disjoint set of pairs among the clauses with two unexposed names, disregarding their exposed literals. On the two sites in each chosen pair try three of the four masks in parallel. Repeat each with the earlier sites shifted all by zero and then all by one. One choice makes the earlier literal false in the selected clause. Choose which of the two lists to read at decoding time. Again the three failures or nonfailures give the pair. This step costs six lists even if different signs occur at a shared earlier site.
3. Each remaining site now has a clause with two exposed neighbors. Choose one such clause per remaining site and put an edge between its two neighbors. The resulting simple graph has at most $v$ edges. It admits a greedy coloring in reverse order of successive minimum-degree removals with $r$ colors where $`\binom r2\le v`$. Indeed encountering minimum degree $`r-1`$ needs at least $r$ remaining vertices. For $`F(q)\ge r`$ give each color one column. Leave all remaining sites unshifted. Some one of these $q$ translations falsifies both known literals in the chosen clause. Reading its failure bit then determines the last site.

This recovers every used coordinate. With the least sufficient $`q\ge4`$, Stirling's estimate gives the asserted uniform bound after adding thirteen. The column construction and all scans take polynomial time. No satisfiability test is needed.

### A pinned lower bound at the same order

Add $D$ anchors pinned to zero and one private site $`Y_{ij}`$ per pair in the single clause
```math
                         (A_i\vee A_j\vee Y_{ij}).
```
The new true private bits all equal one. These names are in disjoint positions from an arbitrary original unique formula. Use proper pin triples on the anchors, and on any padding separately, by forbidding seven patterns. We may take $`D=\Theta(\sqrt v)`$, increasing the old size polynomially to fit and reserving at least three padding names. To keep the prescribed size $`v=\lfloor m/k^3\rfloor`$, take the first sufficiently large $k$ to fit the chosen budget, then use the largest such $D$ leaving the padding. All private sites remain in the affine measurements.

In a fixed schedule draw an edge between two anchors if their columns miss a pattern. An independent set has size at most $`F(q)`$, so a maximal matching has at least $`(D-F(q))/2`$ edges. For each matching edge, with probability at least $`1/4`$ its two shifted bits are never simultaneously zero. These events are independent across the matching because the first input row is uniform. On such an edge the private site is completely invisible. Its flip cancels (1). Even with feedback, charge the union over fixed schedules to obtain
```math
                     \eta\le 2^B(3/4)^{(D-F(q))/2} .             \qquad (3)
```
One uses (3) only when $`F(q)\lt D`$. For $`B=0`$, taking the proposed leading count below $`\tfrac12\log_2 v+\tfrac12\log_2\log_2 v`$ by a sufficiently large constant makes $`F(q)\le D/2`$. This proves the lower side, including via (2) on real pairs. It also bounds a perfect full-row simulation since unbounded access to the row and $X$ could make (1) equal one.

Here the forced private bits are entirely public. A reader inspecting gates can explicitly take their contribution to the displacement. The example prices access through translated failures even when the desired orientation is known.

### Feedback when the anchor polarities are given

One can price a growing menu in the same comparison. For $`q\ge17`$ and $`F(q)=o(\sqrt v)`$ the worst-case feedback for full access is $`\Theta(v/F(q))`$ **if the true old word is supplied**. Here this grant is used to distinguish the cost of obtaining a suitable schedule from the cost of conveying it. It is unavailable to the original reader.

For the lower bound allocate a constant fraction of the old budget to disjoint pinned groups with $`D=2F(q)`$ in each. Each uses $`D+\binom D2`$ names, so $`\Theta(v/F(q)^2)`$ such groups fit. Use independent disjoint matching edges in (3) across all groups. In particular below a small enough constant times $`v/F(q)`$ even the signed response in (1) is bounded by $`\exp(-\Omega(v/F(q)))`$. This feeds (2) directly. Nothing has to be guessed on the original unique component to obtain this obstruction.

Conversely, use the same first thirteen lists as in the fixed upper bound. For every remaining site use a clause whose sole true literal is at that site in $X$. Such a clause exists by uniqueness since flipping the site must invalidate some clause. Both its other names were exposed. Form their graph as above. Call a vertex large at degree at least $`F(q-13)`$. Transmit the query bits on the large vertices to the schedule selector. There are at most $`2v/F(q-13)`$ such bits. Keep every large vertex shifted to its value in $X$ throughout the remaining lists. Color the other vertices greedily with $`F(q-13)`$ colors and give them the corresponding binary columns. Each column uses both symbols. This falsifies both earlier literals in some query whether zero, one or two endpoints are large. Again the last site is determined. The ratio $`F(q)/F(q-13)`$ is bounded by an absolute constant.

Only this last construction assumes critical clauses or the word. On the pinned groups their anchor polarities are already given by the formulas. We have no uniform procedure here to supply the needed choices on an arbitrary unique source without the grant.

## When the hidden leaves carry an unknown old bit

Let $x$ be any designated bit in the original unique source. Use $`D\ge2`$ anchors $`A_i`$ tied to that bit, taking one to be the bit itself. Enforce all pairwise equalities by binary implications padded with both signs of a third anchor or another old position outside the private sites. For **every** pair $`i\lt j`$ use two private sites $`Y_{ij},W_{ij}`$ only in the four clauses below.
```math
\begin{aligned}
 (A_i\vee A_j\vee Y_{ij}),\qquad&(\neg A_i\vee\neg A_j\vee\neg Y_{ij}),\\[0pt]
 (A_i\vee A_j\vee\neg W_{ij}),\qquad&(\neg A_i\vee\neg A_j\vee W_{ij}).
\end{aligned}
```
Every original word has a unique consistent extension with $`Y_{ij}=1-x`$ and $`W_{ij}=x`$. The names including the anchors total $`D^2`$. Use the same construction with two anchors for each other original name. Choose the size and pad with zero triples as before, now taking $D$ maximal with $`D^2`$ plus the other groups and padding fitting the old size. For a growing original length, allocating at least twice the cost of the other groups gives $`D=\Theta(\sqrt v)`$. All added clauses are proper. Repeated identical clauses can be kept just once.

Take $`q\ge2`$ and set $`C=2^{q-1}`$. For a schedule absorb the first translation into the input and normalize its row to zero. Color each anchor by the remaining $`q-1`$ bits on it. Equivalently this groups the columns up to complement. There are $`r\le\min(C,D)`$ used colors. Write $`b_i`$ for the input on the anchor after the first translation.

* A pair with different colors has shifted inputs both equal at some query and unequal at another. On any unequal query an implication fails and the identities of the failed clauses reveal the two shifted values. Using at least two colors therefore recovers every anchor by the equality clauses. On any equal query one clause on each private site is sensitive, and the named failure bit gives the shifted private value.
* Within one color, the pair is always equal or always unequal according to its initial pair. When unequal, neither private site can affect any reply. Exactly one of these two sites has true value one. Flipping its challenge bit negates the sign and preserves the **entire** list at each query.

A schedule therefore allows a nonzero contribution in (1) only when the vector $b$ is constant on every color. There are $`2^r`$ such vectors. For fixed schedules this gives
```math
                   \eta\le \pi=2^{\min(C,D)-D}.                   \qquad (4)
```
This bound is tight as an information bound. More precisely, without knowing $x$ we can simulate **any supplied full-row response** with its signed comparison multiplied by exactly $`\pi`$.

Use $`\min(C,D)`$ distinct colors. On all two-anchor groups use different colors within each group. From the first list the equality failures give the relative pattern of the anchors. Indeed absence of any mismatch means all equal. Otherwise both endpoints of every unequal pair are read, and every anchor belongs to such a pair. Thus one can recognize the event counted in (4). On it all coordinates are recovered, including the other groups and the padding. The seven clauses forbidding nonzero patterns on a padding triple identify every assignment even from one list. Add an independent common uniform translation to the entire schedule so the event has probability $`\pi`$ at **each** original $u$. On failure return zero, or a fair sign. This gives the factor in (4) before conditioning on success. For sharpness of the upper bound itself one may take the sign function if $X$ is granted.

### Exact feedback for lossless access

When $`D\gt C`$ the surviving sets of all schedules share the two constant vectors of first translated anchors. Thus even with all labels retained and unlimited processing, (1) is at most
```math
             \eta\le \frac{2+2^B(2^C-2)}{2^D}.                   \qquad (5)
```
The first translation is common after fixing coins. This gives strict loss at $`B=D-C`$, including against any selector using the private leaf reports during the choice. In particular perfect recovery of $u$ is impossible at that price.

For the converse use $`C-2`$ colors on that many single anchors and use the other two colors on the remaining $`D-C+2`$ anchors according to their relative pattern after the first report. Sending the differences from the first bit of this last group costs $`D-C+1`$ bits. For $`C=2`$, if all anchors agree initially, send a color assignment using both colors anyway. All pairs already agreed at the first query. The changed assignment permits the decoder to learn the common value at the second query. In every case the classes use at least two colors and are monochromatic in $b$. The remaining translations can now be sent together. This realizes the lower bound on bits for lossless simulation. Every mask and comparison is computed in polynomial time in the old size and number of lists. These are query-row operations. They never evaluate the unknown satisfying assignment.

## Checks against the named lists

The [peeling check](../experiments/peeling_the_anchor_pairs_in_a_batch_of_named_failures.py) on an 18-site unique formula took two triples, a pair and ten single sites. Each singleton used an edge of a five-clique of earlier sites. The $`19`$ fixed lists determined the required coordinates on all $`104`$ restrictions to the selected clause triples. The six-list covering array in the last stage is required by the four-column maximum for five lists. On a separate four-anchor pinned clique the maximum numbers of completely exposed patterns out of $`16`$ are $`4,9,16`$ at $`q=3,4,5`$, respectively. The check takes all $`256,4096,65536`$ ordered column systems up to column complements. It also checks the fixed and feedback constructions on $`6132`$ anchor patterns at $`2\le q\le4`$ and $`2\le D\le10`$.

The [tied check](../experiments/choosing_the_second_translated_failure_list_on_tied_anchors.py) uses $`D=3`$ and a genuine one-bit source chosen both ways. It imposes the equalities and pin by forbidding the other seven anchor patterns. The two signs give true nine-bit words $`168`$ and $`343`$ in the stated little-endian order. For each, grouping all $`512`$ challenge rows by actual joint lists gives $`256`$ surviving with the best fixed second translation, $`384`$ with one feedback bit and $`512`$ with two. The one-bit figure counts the union of the best two covering sets. The first list determines membership in each set. On the union the decoder selects a covering schedule and retrieves the full row. A common random translation makes the success probability independent of the original row.

For the signed test, take challenge row $1$ and flip just the active private coordinate for the first pair. This gives $9$ or $`17`$ respectively. Put $`u+d`$ and $d$ into the first two private chains by extending both chains through all nine sites. Preserve the baseline downstream contributions. At $`d=0,4`$ the two rows have identical named old failures. The first list also gives the same choice $`d=6`$ on both rows for the adaptive policy. That translation now distinguishes the two rows. The expected ordinary sign under the eight-address calibration is $`1/8`$ versus $`-1/8`$ for the first source and $`-1/8`$ versus $`1/8`$ for the other. This is a comparison at a known small source, with no automatic means of orienting general responses.

The signed evidence at 3848ae59a checks both complete words against all $`4{,}614{,}850`$ numbered clauses on each of the twelve prints, with $`1{,}110{,}940`$ names. It checks the signed identification of every old clause and all $`512`$ report rows per print, including the stability of the old name map and the physical clause indices across each compared pair. The coefficient gates themselves can distinguish the rows. [Both Lean lemmas](../lean/FeedbackForNamedAddressFailures.lean) passed at trust zero on Lean 4.19 with the standard axioms. The covering and construction arguments are on paper.

```sh
python3 -B experiments/peeling_the_anchor_pairs_in_a_batch_of_named_failures.py
python3 -B experiments/choosing_the_second_translated_failure_list_on_tied_anchors.py --literal
```
