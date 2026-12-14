# Individual wiring queries at the seven-layer prism marker

Family 947. Working test of the [lane comparison](closing-two-identical-lanes-beyond-a-prism-readers-local-balls.md) at ee829e4a. Allow global physical names. Charge individual reads of the original disjoint signed measurements, with the rest of the instance and the layout public.

## Result and access model

For every sufficiently large $L$ there is a family indexed by $L$ independent bits. The signed clauses, pins, two requested names, measured set of IDs, list length, calibration, layout and **every target bit** are fixed in that family. A query returns either the signed observation at a chosen list index or the partner, target and list index at a chosen physical ID, with a fixed symbol off the matching. All ordering is public. We also allow either kind of query to be chosen coherently. The quantum oracle XORs the fixed-width answer into a response register. Input-independent computation and randomness are free in this cost model.

For per-input total variation $1/4$ on the requested pair or its XOR, the sharp maximum numbers of reads on this family are

```math
Q_{\rm classical}=L,\qquad Q_{\rm coherent}=\lceil L/2\rceil .
```

This includes randomized algorithms, adaptive choices and private entanglement independent of the hidden bits. With early stopping the optimal worst-input expectation has an explicit price below. On these examples $L$ is of order $`n/\log n`$ for $n$ recovered vertices. In terms of the number $C$ of actual printed clauses the order is $`\sqrt C/\log C`$. The direct full-input reader is polynomial. A whole-list bit such as the parity of all crossings is a different oracle.

## Public layout with private seams

Use exactly the parent cylinder, fixed block, contact and back length. At every horizontal column boundary $i$, independently cross both lanes on **all** horizontal bonds through that boundary if $`x_i=1`$. Number the columns beginning at the root. Swap whole copies within each cell in column $i$ by the XOR of the preceding $i$ bits. Column zero is unchanged. This takes every wiring to the plain one except for the final seam, whose bit is the parity of $x$. In particular the root and outside wiring are fixed. Both total counts and both marker numerators are therefore the parent's even and odd values respectively. The calibration can be computed from the two public representatives before choosing $x$.

Write $p$ for the higher ground probability of XOR one (even), $q$ for the lower (odd), and $`\tau`$ for the common thermal allowance. For the original $N$-spin problem one can take $`\tau=2^{-13N-217}`$ by the [registered penalty](connected-unit-counts-from-a-prism-edge-with-equal-neighborhoods.md). The sector comparison gives

```math
p\ge .60253-2^{-16},\qquad q\le .10232+2^{-16},
\qquad d=p-q-\tfrac12-2\tau>.000148 .
```

At ground energy a fair first name followed by the indicated XOR is the true pair law. The hot contribution can depend on the whole input. Its bound alone is used. In particular the true thermal pair need not be an exact parity function.

### Individual physical records

Apply [the two-layer compiler](../experiments/one_edge_in_both_degree_six_prism_shores.py) once on the plain input. The [switch operation](../experiments/individually_addressed_seams_in_the_two_lane_prism.py) works **after** the assignment of source-chain tokens to service positions. At two edges $(a,b),(c,d)$ to be crossed, keep the two service sockets fixed and exchange the assigned tokens for $b,d$, carrying their correction signs with them. In logical comparisons the only change is

```math
(A,U,s),(B,V,t)\ \longleftrightarrow\ (B,U,t),(A,V,s).
```

The two edge services now check $(a,d),(c,b)$. This is a valid slot assignment because the number of incidences of each source and its list of tokens are unchanged. Every contact is single-use. The other layer, internal source links, unused old edges, repeated 01 services and four tapped bundles all remain in place. In particular there is no renumbering depending on a seam. Recompiling after first sorting the switched graph could destroy this property.

The first layer's services start after $S$ mirror links and $`S-|V_{\rm front}|`$ chain links for the first layer. Each service has two entries. Each exchanged logical entry expands to 30 raw pairs by matching corresponding indices of two physical bundles. Every alternative pairing uses exactly the same set of names. Thus both a fixed list position and a fixed ID, including its inverse position, depend on at most one seam bit. With $k$ contacts per polarity in the parent and width $w$, one seam changes $4kw$ logical entries, $120kw$ physical records and $240kw$ physical partner replies. For any one of these records the two possible crossed tokens are disjoint and so distinguish the bit.

There is even a common physical sign gauge with all observation targets zero. In the union of the all-straight and all-crossed matchings, unchanged pairs form isolated edges. Each switched group gives 30 four-cycles. At a coordinate of a four-cycle the target is an XOR of a contribution from its token and one from its service. At the first coordinate this includes the token correction and the two offsets from the signed input, at other coordinates both contributions are zero. The four targets XOR to zero. Propagate complements along each component to satisfy every potential edge. Apply them to **all occurrences** of those physical names in the common signed clauses. The names are free and disjoint from the requested pair and the pins. This fixed change of variables bijects completions and preserves the unobserved pair law for every wiring. It is also possible to order the pair list by its public service endpoint. If a convention requires a lexicographic sort by smaller endpoint, first use one public permutation within the free exterior IDs placing every exchanged service bundle before every exchanged token bundle, preserving the order within each bundle. The list of smaller endpoints is then fixed. The executed control uses the actual compiler order.

A full table of addresses and the alternative record at every position can be formed from just the all-straight and all-crossed blueprints and the public grouping into switches. The two blueprints are computed from the common layout without consulting any secret bit. This takes polynomial time in the print. At a chosen index a classical evaluator needs at most one bit. A reversible computation can look it up and uncompute it. For the exact coherent lower bound below it is more useful that **each matrix entry** of the query is affine in at most one bit, including the whole partner address.

## Cost of the marker law

For an algorithm making at most $t$ queries consider its probability of reporting XOR one. On every input of even parity this probability is at least $`p-\tau-1/4`$, and on every odd one at most $`q+\tau+1/4`$. Thus its expectation on uniform even inputs exceeds that on uniform odd inputs by at least $d$. There is no need to amplify this small separation.

A classical tree leaf probability has multilinear degree at most its depth, by multiplying record indicators and averaging over private coins. Coherently, amplitudes acquire at most one degree per query. A final effect has probability of degree at most $2t$. One may include all earlier measurement records and stopping flags, padding short branches by identities. This is the [polynomial method](entangled-row-processors-writing-the-numbered-physical-gap.md) used previously on row processors, applying [Beals et al., arXiv:quant-ph/9802049v3, Lemmas 4.1–4.2](https://arxiv.org/pdf/quant-ph/9802049v3#page=4) (September 30, 1998, published JACM 48(4), 2001). The proof uses only the degree-one matrix entries just checked. Any monomial missing a variable has the same mean on the two parity classes by flipping that missing variable. Degree at least $L$ is necessary.

Classically a representative position per seam suffices. Coherently choose one known distinguishing response coordinate at each of two positions. On a uniform superposition of the two position labels, put their response registers in the respective Fourier characters of these coordinates. Uncompute the known constant phase and preparation after one call. The two branches have signs $`(-1)^{x_i},(-1)^{x_j}`$. A Hadamard comparison reads $`x_i\oplus x_j`$ exactly. Read a leftover bit directly. The procedure works for either record or partner access. With only the in-place matching permutation, compose with the public inverse straight permutation. At each exchanged pair of service names this acts by identity or transposition, so the antisymmetric vector gives the same phase and the matching matrix still has degree one. The parity suffices to sample the corresponding ground law in expected polynomial time by transfer on the known cylinder. For bounded time even the dyadic probabilities $13/16$ on even and $1/8$ on odd work, by the displayed marker bounds, followed if necessary by a fair first name.

### Algorithms that can stop early

Let $T$ be the relevant maximum-query threshold above. For an algorithm with a classical stopping record, count actual oracle calls per run. On **each** uniform parity class the joint subprobability of stopping before $T$ and outputting each particular value is the same. Indeed one can detect each such event in $T-1$ queries by cutting off before the next call. For unbounded internal time, first impose a finite time cutoff and then take the increasing limit. The remaining probability of reaching $T$ is the same on both classes, say $`r_0`$. Only these runs can account for the difference of the class means. Thus $`r_0\ge d`$ and the average, hence worst-input, expected cost is at least $dT$.

For the reverse estimate put $`r=p-q-1/2+2\tau`$ and $`s=q+1/4-\tau`$. With probability $r$ run the exact parity algorithm and report one precisely on even parity. With the remaining probability use no query and report one with probability $s/(1-r)$. The parameters are valid since $`0\le s\le 1-r`$. This gives one-probabilities $`p-1/4+\tau`$ on even and $`q+1/4-\tau`$ on odd. An independent fair first bit lifts the result to the pair. The exact public counts and a rational thermal upper bound allow exact rational lotteries by fair coins in expected polynomial time. Bounded-time versions may reserve an arbitrarily small additional dyadic allowance.

The optimal worst-input expectation divided by $T$ is between $`p-q-1/2-2\tau`$ and $`p-q-1/2+2\tau`$. At ground energy the two agree. This is a cost of **one draw**. There is no free postselection on entering the expensive branch.

### Physical size

The cylinder has $L$ boundaries and $`w=\lceil\log_2 L\rceil+24`$ rows, with a fixed block and one fixed calibrated contact. The parent back length is at most twice the front order. Thus $`n=\Theta(L\log L)`$ and the number of observation records is $`\Theta(n)`$ by the linear service and source budgets. The ordinary minimal circular ladder side $s$ is of order $n$. Its $2s$ old vertices and $3s$ old edges give $N=38s$ vertices after adding 12 per edge. The cubic graph has $3N/2$ edges. In the [registered print](../experiments/planar_independent_sets_in_named_buffered_sat_reference_words.py) the number of pivots is

```math
P=(3N/2+2N)(2N+31)+3N.
```

The last $3N$ pin-only triangle terms are not repeated. The two encodings have $570P$ or $750P$ clauses, so $`C=\Theta(n^2)`$. With fixed-width name fields the bit length $B$ is $`\Theta(C\log C)`$ and the cost order is $`\sqrt B/(\log B)^{3/2}`$. The access bound does not include a free prefix sum, a global matching optimization or a read of a parity over a chosen family of switches.

## Checks and comparison with older readers

[Two-switch received test](../experiments/check_the_signed_partner_oracle_on_both_prism_layouts.py), 46342310. A smaller degree-one, height-two front marker is attached to a triangular ladder with two switchable boundaries. The other marker has height one and eight path vertices. Each of the four settings has **2,759** observed pairs. Actual positions changed per bit are 60 list entries and 120 partner replies, on disjoint supports. There were 47 one-targets before the common change on every setting. Afterward all targets vanish. The test passes the signed clauses, pins, observations and pair to the ordinary receiver and contracts the resulting logical interior tables independently of the intended graph. It checks the recovered marked graphs, fairness on each logical word and common scalar 27.

| Layout | Base clauses | Common exterior flips | Pair | SHA-256 of the signed stream after the flips |
|---|---:|---:|---|---|
| Bare | 1,689,480 | 49 | 925401, 838931 | `670b5760d27579d60582c17509e02965ad4638cbc3e03b1b376b7bd6abd4a9f7` |
| Decorated | 2,223,000 | 47 | 1133587, 1152379 | `c0d6880b3170ed84149887a990fa0e1b8179940c8e6639a11d62c3c9552ba1ab` |

In both layouts the back bins are (4806, 5373). At 00 and 11 the front bins are (2916, 3807), giving $170/313$. At 01 and 10 they are (3321, 4320), giving $359/660$. The verifier uses the registered repeated weight and the base clauses. The depth-twelve interval reader already meets quarter error on these reduced markers. Their small gap tests the address and sign interface only.

[Closure and cost checks](../experiments/check_parity_queries_on_the_calibrated_prism_lanes.py), f858184e. At 672 placements in the two-lane $`K_{5,5}`$ controls, reconstruct every assigned token edge and verify the column swaps and the fixed root. The Hadamard test checks 46,422 pair calls through twelve switches and 1,480 lotteries at both extremal perturbations. Reuse the parent's four-column, 16,384-copy count with one common switch per column across all copies and $j=2027761$. The ground probabilities truncated to twelve places are .602532272418 and .102322883962. The expected-cost fraction, allowing the thermal correction, lies between .000209388455 and .000209388457. These are integer counts in the known family. Its full large print was not generated.

[Five Lean 4.19 lemmas](../lean/PrismPartnerQueries.lean) at trust zero check four-cycle compatibility, parity propagation from a chosen initial swap, early mass, the lottery and the strict margin. The crossing implementation, counting proof and polynomial argument remain mathematical and executable checks outside Lean. The full-wiring reader in ee829e4a still applies. The classical versus quantum class question stays open.
