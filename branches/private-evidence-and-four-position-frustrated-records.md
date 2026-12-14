# Private evidence and four-position separation for frustrated triangle records

On the printed Euler triangle family at $`t=2^{-256}`$, arbitrary private preference signs admit exact expected-polynomial native sampling and deterministic relative partition counts when free frustrated triangles have mark distance at least **four**. This strengthens the earlier distance-eleven test. Arbitrary nonnegative rational likelihoods on private state bits, including hard pins, are allowed. A hard state pin splits the transfer cycle into open runs, and only distances within a common run count. [Original clauses, bridge estimate and distance-eleven sampler](three-frustrated-defect-locations-on-cold-euler-orders.md)

## Original variables and scalar

Call a geometric triangle record one of $000,011,101,110$ in its three mark positions. Given these records, the spin orientations and isolated core pads have a known common multiplicity. At a private link of retained difference $b$, let $`K_i^b(h,j)`$ be the literal sum over its helper fillings at private endpoint values $h,j$. Multiply each filling by its helper likelihoods, and multiply the resulting row by the likelihood of $h$. This charges every private-state field exactly once. A hard pin leaves a single possible state. The full ordered matrix trace times the geometric weights and common multiplicity is the absolute native mass of the record vector. Evidence weights need not be normalized.

The adapter checks that the weighted helper sum depends only on the retained difference, that $`0\lt K^1\le K^0`$ on allowed endpoint pairs, and that each matrix between two free endpoints has cross odds in $`[1/2,2]`$. State fields preserve the cross odds. A helper field $`(w_0,w_1)`$ on an ordinary thirteen-row link changes its cross odds to $`(t w_0+w_1)/(w_0+w_1)`$. Thus every $`w_1\ge(1-2t)w_0`$ is allowed between free states, including a helper fixed to one. With an endpoint pinned, no cross-odds test is needed there. A helper fixed to zero between two free endpoints can fail this certificate.

To restore a native word after sampling the records, first lift the geometric differences with the common free orientations and pads. Compute right-to-left suffix products of the evidenced private matrices. Draw the first state from the two diagonal contributions to the trace, then each next state from its transition weight times the suffix returning to that first state. At the chosen endpoints draw each actual helper filling with its literal weight and evidence. This includes hard pins even when their original probability is exponentially small. [Evidenced matrices and private completion](../experiments/evidenced_private_cycle.py)

## A lower distribution common to all remote completions

Fix a free triangle $j$. Two transfer positions communicate along the cycle until they meet a pinned private state. Define their distance as the minimum number of steps along an uncut path, or infinity if there is none. The distance between two record names is the minimum over their marks. A site pinned as a **record** has a known value in all radius calculations. For radius $r$, reveal the still free records within distance $r$.

From each of the three marks of $j$, look in each direction until reaching another mark of $j$, a hard state pin, or an unknown transfer. In the last case at least $r$ known transfer positions intervene. Reserve the $r$ positions nearest the starting mark as a buffer. There are at most six such buffers. They are disjoint, since two buffers pointing into the same gap from opposite ends have an unknown position between them. If a pin has already blocked the path it needs no buffer.

For a positive buffer product $`B=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)`$ and $h=ad/(bc)$, form the rational rank-one matrix

```math
 L=\min(1,h)\begin{pmatrix}a&b\\c&bc/a\end{pmatrix}.
```

Entrywise, $`\min(h,h^{-1})B\le L\le B`$. A rank-one buffer can be kept exactly. The log-odds derivative bound for each original matrix is at most $`3-2\sqrt2\lt u=7/40`$. Composition implies that a length-$`r`$ product has $`\min(h,h^{-1})\ge[(1-u^r)/(1+u^r)]^2\ge1-4u^r`$. Row and column scalings do not change this estimate. A private pin is an exact one-state separator.

Replace all the reserved buffers by their lower matrices. Every remaining unknown transfer now lies in a factor separated from the marks of $j$. For each complete exterior, these factors multiply all four candidate masses by the same number. The modified conditional $`\nu`$ of $j$ can therefore be computed with arbitrary default values at unknown records. Let $q$ be the product of the actual minimum entrywise ratios of the replacements. Every true candidate weight is between its modified weight and that weight divided by $q$. Every completion's normalized conditional thus dominates $`q\nu`$ coordinatewise, and $`q\ge1-24u^r`$.

Use cumulative radius mass at least $1-24u^r$, clipped to $`[0,1]`$, and exactly one at the greatest finite neighbor distance. At a consistent triangle the zero record has conditional probability at least $1-3t$ by entrywise difference domination. There the radius tail can additionally be capped at $3t$. For nested radii, preserve the probability already allocated to each of the four outcomes and fill the next prescribed mass from the new coordinate floors. Previous allocations remain valid for every surviving completion. The final floors are the exact four-way conditional. This constructs an exact random conditional update whose radius can be drawn before observing any neighbor. [Rational buffers and update probabilities](../experiments/frustrated_record_buffer_floors.py)

## Sampling and deterministic counts

At most six different record names first occur at each positive distance from $j$. Charge each free frustrated site weight 512 and each consistent site weight one. A frustrated site's expected parent weight divided by its own weight is at most

```math
 \frac{6}{512}\left(2+\frac{24u^2}{1-u}\right)
       +\frac{6\cdot24u^3}{1-u}<0.97.
```

The first term covers all ordinary parents and the second covers frustrated parents starting at distance four. A consistent site's expected parent weight is at most $`512\cdot6(16\cdot3t+24u^{16}/(1-u))<0.001`$. Constructor pins are constants. These bounds apply to any record signing allowed by the tests and to every further compatible record pin.

Schedule the updates cyclically and share the random outcome of each distinct site-time. The expected weight of its parents contracts, giving a terminating exact backward sampler. For a deterministic calculation, charge each distinct inspected update cost $1+R$ when its chosen radius is $R$. The pending weight change $Y$ has conditional mean at most $-0.03$ and absolute value at most $512+3072R$. Since $`\mathbb E(1+R)<4`$ and the radius has a uniform exponential tail, $Y+(1+R)/256$ has strictly negative conditional mean and a uniformly bounded exponential moment near zero. Its exponential moment is at most one at some fixed positive argument by Taylor's formula. Stop the resulting nonnegative supermartingale when cost exceeds $L$. The chance of omitting the root history decreases exponentially in $L$, also when the step crossing $L$ empties the queue. A history of total cost at most $L$ has a radius sequence encodable in $O(L)$ bits and at most $4^L$ chronological outcome choices. All local trace sums and partial probabilities have polynomial bit length at $`L=O(\log(n/\varepsilon))`$.

Adding the resolved histories certifies each one-record marginal to additive accuracy. Under successive pins choose the outcome with the greatest resolved mass, refining until missing mass is at most $`\varepsilon/(2n)`$ times this lower bound. Dividing the last exact native record mass by the resulting product of conditional bounds encloses the original partition to factor $`1+\varepsilon`$. The bounds remain relative for the initially supplied evidence. [Sampler and counting interface](../experiments/evidenced_triangle_records.py)

On any Euler order a greedy distance-four packing removes at most $`3(2\cdot3+1)=21`$ triangle names per choice. It supplies at least $`\lceil n/21\rceil`$ possible frustrated triangles. Their marks are nonadjacent, so each of the three minimum patterns in each can be realized simultaneously at native loss $c+f$, where $c$ is the number of disagreeing private preferences and $f$ counts frustrated triangles. The registered 64-triangle Euler order admits eight choices with minimum mark distance four. On its two-run signing there are 2,928 original clauses, minimum loss 198, and at least $`3^8=6{,}561`$ distinct minimizing record vectors. This is a gap-NO input. A dense set of frustrated triangles is also admissible when private-state pins put their close marks on opposite sides of cuts.

## Restoring a small set of nearby records

Join two free unrestricted record names if some pair of their marks is less than four steps apart in an uncut run. Here an unrestricted name is one whose nonzero core weights can exceed $t$ times its zero-record weight. This includes a frustrated triangle with three tied minima and also a balanced signing with a preferred nonzero record. A vertex cover $S$ of this graph makes the remaining names admissible at distance four for **every** assignment of the cover records. Endpoints of a greedy maximal matching give a cover at most twice minimum size. Existing record pins and private-state cuts are accounted for before constructing this graph.

For deterministic counting, apply the relative interval algorithm under each of the $`4^{|S|}`$ pins and sum the lower and upper endpoints. Their ratio is still at most $`1+\varepsilon`$. There is a separate exact sampling calculation for the branch weights. Draw the uncovered records $r$ under the branch with every free cover record zero. Propose uniform independent alternatives $a$ on the cover. Let $W(r,a)$ be the exact full native trace mass at this record vector. For geometric weights $`w_i`$ put

```math
 M=\prod_{i\in S}\frac{\max_b w_i(b)}{w_i(0)}.
```

Every changed transfer was at difference zero in the base branch, so entrywise domination of the private matrices implies $`W(r,a)\le M W(r,0)`$. Accept with probability $W(r,a)/(M W(r,0))$, restarting the whole trial on rejection. The mass of each accepted vector is proportional to $W(r,a)$. The all-zero cover selection alone gives acceptance at least $`4^{-|S|}/M`$. Only after acceptance lift the resulting full record vector to its original core spins, private states and helpers. For the printed three-pattern ties $`M=t^{-2|S|}`$, giving an expected-trial bound $`(4t^{-2})^{|S|}`$. Its constant at $`t=2^{-256}`$ is large. A logarithmic cover therefore yields polynomial expected bit complexity, with no exact branch normalizers required. [Conflict cover, branch counts and exact draw](../experiments/nearby_frustrated_record_cover.py)

The signed three-triangle fixtures each print 153 proper clauses. The satisfiable one prefers a nonzero record at every triangle. The NO minimum is 12, exceeding $153/16$. Both conflict graphs are complete on three names. Two cover records suffice on both, even with private evidence. Their 128 rejection identities check the absolute accepted masses. A forced rejection and subsequent acceptance check the original-word completion at the new record vector.

## Executable checks

Run these from the repository root with NetworkX available.

~~~sh
python3 -B experiments/frustrated_record_buffer_floors.py
python3 -B experiments/check_evidenced_triangle_records.py
python3 -B experiments/nearby_frustrated_record_cover.py
~~~

The first checker exercises 879 rational rank-one comparisons, 2,048 individual floor comparisons, 256 exact radius mixtures, and four full draws across hard private-state cuts. The second checks 4,096 original words and reconstructs all 256 microscopic probabilities in two pinned record fibers by branching over the actual sampler's random choices. The dense tests check 4,480 helper fillings, 32 absolute record masses and 16 further full draws. All 6,561 stated original words on the 2,928-row NO input were scored against every printed clause. The cover test checks ten partition intervals and four full native draws on the two three-name conflict graphs. [Microscopic evidence replay](../experiments/check_evidenced_triangle_records.py)
