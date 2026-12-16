# How many addressed checks change the public switch phase?

December 16, 2026. QBIAS, family 947. Test the [recovered checks](paying-for-an-orientation-by-relations-on-the-recovered-tables.md) **individually**. Keep the public mask, its repeated uses and the possibility of erasing every move. Count only the operations sensitive to changing the names of the two unary values along with their two mask shifts. This is a resource of the circuit, distinct from its total cost. We also charge the ordinary implementation on both cases.

There is a sharp threshold on the dense parity example. With $n$ distinguished primary bits, the leading price of inverse-polynomial conditional signed bias is $`n/12`$ in coherent addressed operations and $`n/6`$ in their measured version. At a typical full-rank set of actual random rows the leading prices instead become $`n/(2\log_2 n)`$ and $`n/\log_2 n`$. These examples admit polynomial public recovery. A reader for general FOUR is still missing.

## Inputs and costs

Use the [old singleton graph and signed rings](when-four-site-switches-carry-the-entire-forced-sign-problem.md), in any order. The old primary names are $`p,q`$ followed by $`n\ge2`$ data bits $`x_i`$. Each clause is $`(p,q,x_i)`$. Use $`n+2`$ active affine rows of full rank with a satisfying right hand side, meaning that the unique solution also satisfies the clauses. The active width is legal. In the first example $n$ is even and every row contains all primary bits except one, once for each omission. This matrix squares to the identity in characteristic two. In the second example draw a uniform binary matrix and right hand side conditional on the stated events. Before conditioning, at this width, the probability of the events is bounded below by a positive constant. Invertibility has probability $`\prod_{j=1}^{n+2}(1-2^{-j})`$, bounded away from zero by convergence of the sum of the failure terms. The solution is then uniform, with satisfaction probability at least $`3/4`$.

The [triangle test and gate traversal](paying-for-an-orientation-by-relations-on-the-recovered-tables.md#the-graph-can-be-read-in-both-directions) read the primary variables up to names and complements. The shared pair is the intersection of the clause scopes. Read the equations and solve the full system over the binary field. Check the recovered choices against every table. The resulting data assignment is $u$, in the coordinates inferred by the reader. The algorithm did not receive $u$. This step is a real restriction on the instances of the upper bound.

In the **new** full history, distinguish the two first-power shifts $`s_{i,0},s_{i,1}`$ attached to the two binary unary records of each data bit. Use exactly [one recovered port pair per record](reading-the-mask-after-erasing-checks-on-a-nonbipartite-switch-graph.md#the-graph-the-seed-and-the-mask-coordinates), clearing just those directions for the remaining mask $`h_0`$. Write
```math
 d_i=s_{i,0}\oplus s_{i,1},\qquad
 A_s(y)=\bigoplus_i s_{i,y_i}.
```
The group of binary vectors $g$ swaps the two shifts in each position with $`g_i=1`$, writing $`gs`$ for the result. It does not permute the actual equations or the recovered solution. In particular $d$ and $`h_0`$ stay fixed. On good forced histories the sought sign is a fixed sign times $`(-1)^{A_s(u)}`$. On the orbit the latter changes by $`(-1)^{d\cdot g}`$.

For clarity, good here means inside the parent's width band with no outside-product survivor. At fixed other data the good forced event is independent of all distinguished shifts. Thus $d$ is uniform there, with uniform shifts in each orbit. The conditional mass lost is $`O(M2^{-M})`$ for $M$ graph vertices by the same width estimate. No such symmetry of the entire law conditional on forcing has been presumed.

### A charge that permits repeated use of the mask

An assignment register $Y$ transforms by $`y\mapsto y\oplus g`$. Copies, partial records and other work may have specified group actions as well. The action at each interface is fixed independently of the changing shifts on that orbit, and is the same on the two sides of the interface. Start with invariant data, or a covariantly prepared input charged under the same rule. End with a signed measurement invariant under these actions, including in the cost any step needed to place an answer there.

For a step $`V_s`$ with input and output actions $`R,R'`$, examine
```math
             R'(g)^* V_{gs} R(g)                         \qquad (1)
```
as a function of $g$. For transition probabilities use the corresponding permutations of records. Charge zero in this count for an expression constant in $g$. In particular one may repeatedly apply the mask phase $`(-1)^{A_s(Y)}`$, since $`A_{gs}(y\oplus g)=A_s(y)`$. One may also compute the differences $d$, or run an algorithm on the entire recovered graph without these shifts. All such steps still count toward ordinary gate complexity. Dependence on the shifts through precomputed layouts or copies is subject to (1) too.

For one addressed operation allow the Fourier support of (1) to lie in $`\Gamma`$, the union of:

* zero and all singleton coordinates,
* the spans of the observed forms of **one** recovered table at a time, projected onto data positions.

The forms are those of the [record predicates](paying-for-an-orientation-by-relations-on-the-recovered-tables.md#the-graph-can-be-read-in-both-directions). Thus a gate contributes its incoming carry, the next input and their sum. A clause here contributes only its one data bit. The contributing forms are exactly zero, singletons and the projected prefixes of the actual rows, including the last carry. A primary pair shift at an addressed site also has this price. Indeed its bit under the orbit changes by $`d_i g_i`$. The corresponding access to an original mask bit is either invariant or has the same price, since $`h_0`$ is unchanged.

The coherent version charges the amplitudes of an isometry. It allows controlled selection of one address in superposition and coherent histories. The measured version charges stochastic transition probabilities. Reading a selected table into classical work, applying arbitrary local functions of its tuple or using a classical mixture of addresses has this latter cost. We distinguish it from measuring the **output** of a coherent multibranch calculation. The latter may already have interference terms involving two different addresses. The rule bounds a serial count with padding, including adaptive branches. An operation outside the set can be decomposed and charged for its factors. Free use of noninvariant information hidden in a preprocessing map would invalidate the comparison.

## Exact score up to the exceptional mass

Let $`l(d)`$ be the least number of elements of $`\Gamma`$ adding to $d$. With $a$ charged uses put $`m=2a`$ in the coherent case or $`m=a`$ in the measured one. The conditional signed mean is at most
```math
              \Pr_d[l(d)\le m]+O(M2^{-M}).                 \qquad (2)
```
When a representation within budget can be found, the probability of finding one is attainable up to the same additive error.

Grant the abelian oracle classification of [Zhandry, v1, Theorem 4.1](https://arxiv.org/pdf/1510.08352v1#page=10), also stated in [Copeland and Pommersheim, Theorem 7.1](https://arxiv.org/pdf/1812.09428#page=28). In particular we take no credit for the factor of two arising from the use of amplitudes. Here the circuit sees the actual public input, including the signed formula. The additional work is to check its transformations, identify which characters the supplied carries allow, and compute their cost on the actual law.

Indeed (1) telescopes in a product. The amplitude of the final state has orbit frequencies in sums of $a$ elements, and the signed expectation in sums of $`2a`$. Classical transition probabilities compose directly with no extra factor. Orthogonality against the target orbit character makes the contribution zero when $`l(d)\gt m`$. This argument uses neither a final assignment register nor a limit on the number of invariant steps.

For the upper bound, solve the new affine rows on the recovered true product, verify the physical word against the original signed clauses and rows, and compute the sign from $`h_0`$ and the given polarity. This gives the correct baseline on every good forced trial. The correction still to be made is
```math
              A_s(u)= A_s(y)\oplus d\cdot y\oplus d\cdot u .       \qquad (3)
```
Use a uniform $y$. Classically read the forms in a representation of $d$ on $y$, adding their bits. Quantumly start in the uniform superposition on $Y$, split the representation into two lists of at most $a$ terms, and pad by zero. Use a fair control selecting one of the two addresses at each step. Apply the corresponding phase on $y$. On one arm also apply the invariant mask phase, and the known signs for $`d\cdot u`$ and the baseline. The relative sign between arms is independent of $y$ by (3). A Hadamard-basis measurement reads it exactly. The common state of $Y$ can remain in the work. The inverse of the whole reader will reverse all these steps. On a representation failure, unsuccessful solve or verification failure use a fair output.

This protocol can build all the projected prefix wires in advance by ordinary reversible XORs, initially assigning the data wires the translation action. A prefix wire transforms by its own prefix form. Computing it into a new wire is covariant with this output action. Reading one such wire into an invariant bit, or adding a phase by its value, has the corresponding frequency cost. A controlled selection adds matrix blocks with the separate frequencies. In particular the charge is reproducible with explicit lookup and does not require a unit-time physical random access store. Compute the invariant paired differences and the phase from the actual bit positions. The full [activation cost](one-witness-from-the-average-over-forced-histories.md#construction-cost) includes computing both layouts, all inactive affines, trial signs and tags. Any copies of the public input are either kept in their matching actions or charged as information is transferred to other work. For example, a temporary printing circuit can carry the action on the input register conjugated by each successive printing prefix on input and scratch, fixed as an operator on all masks of an orbit. Reverse that circuit before the active computation. A later use of any of those printed data must account for their action rather than treating them as neutral. Pay for every reversible lookup, every failed history and the inverse of the entire computation. For the clean return the forward count is paid again in reverse. All clocks are polynomial, using caps, format checks and a fair failure branch on malformed inputs.

## The row missing one input

For the first family let $`P_j`$ have ones at data positions one through $j$, and $`e_i`$ denote a unit. Besides zero and units, the alphabet is exactly
```math
             P_j,\quad P_j\oplus e_i\quad (1\le i\le j\le n).
```
Omit a shared bit to get complete data prefixes and a data bit to get the other forms. All are genuine projected gate or input characters. The data order is recovered, since even one row omitting a data bit has an ordered chain after the two shared inputs. The rows omitting a shared bit include all data positions. To get the order without identifying which input of the first gate came first, direct edges from the earlier data bits of a carry into each later data bit. In a row omitting a shared bit, every data position except the first has this preceding carry. Thus the data order is determined. For comparison, [Choudum and Sunitha, 2003, abstract](https://doi.org/10.1016/S1571-0653(04)00532-3) treat distance on the ordinary augmented cube with singletons and unaltered prefixes up to coordinate reversal. We need the **combined** operation with one missing position at unit cost.

### Finding a shortest representation

Read from $n$ down to one, starting at bit zero just beyond the right end. A set of prefix endpoints gives a string $y$ with changes at exactly those positions. Let $`T_i`$ count changes and $`E_i`$ count mismatches of $`d,y`$ in the suffix beginning at $i$. Then
```math
 l(d)=\min_y\Big(T_1+\max\{0,\ \max_i(E_i-T_i)\}\Big).       \qquad (4)
```
Every change supplies one optional flip in its prefix. Match a mismatch to any still available change seen so far, or pay one singleton if none remains. The number paid outside the prefixes is the largest deficit over the scan, since a new paid singleton appears exactly at a new positive maximum of this deficit. Conversely two prefixes of equal length can be replaced by at most two singletons. For distinct lengths, every mismatched bit needs at least one flip, and each flip in a suffix either uses a prefix ending in that suffix or a singleton. This proves both directions, including a hole at the endpoint itself.

A dynamic program stores the last bit of $y$, the number of unmatched changes and the least cost so far. Try either next bit, charge for its change, then match a mismatch if present. Store predecessors. This has polynomial size and reads only $d$, which is invariant. In particular (2) is sharp up to the exceptional mass.

### What uniform demands cost

For $m$ allowed summands, the probability in (2) is inverse-polynomial or larger uniformly in the length **if and only if** for some constant $C$ and all large lengths
```math
             m\ge n/6-C\sqrt{n\log n}.                     \qquad (5)
```
A fixed positive linear excess over $`n/6`$ gives probability tending to one exponentially quickly.

For the lower estimate on required length, every representation using $m$ summands admits $y$ with $`T_1+E_1\le 2m`$. Minimize this latter sum, now charging changes and errors separately. The following rule is optimal.

* When the next bit agrees with the current bit, keep that bit and consume one position.
* When it differs and there is another position, consume both. If the second bit matches the old value, keep the old value on both, spending one error. Otherwise switch at the first position and spend one change.
* A final solitary mismatch costs one.

To verify optimality, on a matching singleton an alternative that changes the ending value pays at least one extra. On a mismatching pair, at least one cost is required, and finishing opposite to the second bit requires at least two. An alternative ending value can save at most one on the rest, by adjusting the next transition. This gives the rule by induction. [Lean 4.19](../lean/PrefixHoles.lean) checks the comparison including a changed incoming value in `PrefixHoles.minimal` and the two-unit consequence in `twoUnits`.

On an infinite fair string, the successive events are independent with probabilities $`1/2,1/4,1/4`$, respectively a match, an error pair or a change pair. Each step has mean length $`3/2`$, mean change $`1/4`$ and mean error $`1/4`$. These probabilities hold conditional on the entire past. For all prefixes of the first $n$ events, both counts differ from one sixth of the length consumed by at most $s$ except with probability at most $`4n\exp(-c s^2/n)`$ for an absolute $`c\gt0`$, by the bounded-sum inequality and a union bound. Truncating to $n$ bits can change the estimates by two. Thus the optimum separate sum is at least $`n/3-2s-4`$. Also the rule itself with (4) gives a representation of length at most $`n/6+3s+O(1)`$, since every suffix deficit is bounded by the same simultaneous estimates, with at most one extra step for a partial event. This proves necessity in (5) and the claim for a linear excess.

For sufficiency take $`r=\min(m,\lfloor n/6\rfloor)`$. Use $r$ pairs of each kind and $`n-4r`$ matches, requiring changes to be at least as numerous as errors at each prefix of the event sequence. All holes can be matched. Each event string specifies a distinct binary word since the rule parses it back. By the balanced-parentheses count the probability is at least
```math
 2^{-n}\binom{n-2r}{2r}\binom{2r}{r}\frac1{r+1}.
```
At the stated deviation this is at least inverse-polynomial by Stirling's bounds. Explicitly, the log of the count before division by $`r+1`$ differs by $`O(\log n)`$ from
```math
 (n-2r)\ln(n-2r)-(n-4r)\ln(n-4r)-2r\ln r.
```
This function equals $`n\ln2`$ at $`n/6`$, has derivative zero there, and second derivative $`O(1/n)`$ on this window. Since the new print length is polynomial in $n$, (5) also gives the threshold in the intended inverse-polynomial sense. The exceptional term in (2) cannot restore a uniform polynomial bound if (5) fails.

## Random full-rank rows

The number of characters is at most $`O(n^2)`$. For $`m\le(1-\epsilon)n/\log_2 n`$ at fixed $`\epsilon\gt0`$, the number of demands covered is at most
```math
        \sum_{i=0}^{m}\binom{|\Gamma|}{i}
        \le 2^{(1-\epsilon+o(1))n}.
```
Use distinct summands and the standard binomial bound, enlarging the alphabet to a fixed multiple of $`n^2`$ first. The resulting probability is exponentially small even if the coefficients of the addresses are public.

For the converse choose disjoint consecutive blocks of data bits of length
```math
            b=\left\lfloor\log_2 n-2\log_2\log_2 n\right\rfloor
```
and a possibly shorter last block, using singletons for small sizes. With probability tending to one, every binary pattern occurs on every one of these blocks among the $`n+2`$ rows. The failure probability before conditioning is at most $`n2^b\exp(-(n+2)2^{-b})`$. Also consecutive data bits occur together after at least one earlier position in some row, simultaneously for every pair, except with exponentially small probability. For any given pair it suffices that one shared input and both specified bits occur. Hence the gate order comparison recovers the data order even with the first pair unordered. Conditioning on full rank and satisfaction costs a bounded factor as above.

Process from the high end. In one row match the remaining pattern on the current block and take its prefix through that block. There is a character with exactly this projection, possibly a single input bit or zero. Nothing farther right changes. This uses at most $`\lceil n/b\rceil`$ summands for **every** $d$, and is polynomial to compile. Thus the factor-of-two comparison holds here at leading order as well. The old rows in this calculation are used to select a family of new inputs. The new force experiment is still under the original unmodified law on each of them.

## Tests and limits

[Address computation](../experiments/addressing_a_recovered_xor_gate_under_the_public_mask.py) at `37422cc9b` ran with `--print` on a clean archive of that revision.

* All $`32766`$ demands in sizes one through fourteen agreed with shortest paths. At fourteen bits the distance counts beginning at zero were $`1,117,2506,9762,3951,47`$. A separate six-bit calculation used the inferred gate order after scrambling the input graph and checked both arms, the signed group transform and both baseline signs for $`8192`$ shift and sign combinations.
* The scrambled clause print had $`255828`$ sites and $`656400`$ clauses. For a selected real history, one affine equation per table requires odd occupancy. This fixes no named entry in advance. The $`40`$ equations force a complete independent transversal because each table is a clique. Hence all survivors occupy the same modes. The test masks are supported on port-pair differences and the leading constant, with higher blocks zero. Thus the physical sign is forced, even though the free switch bits still vary. At all $`512`$ shifted masks and polarities, every assignment path gave the required relative sign. The measured costs zero, one and two occurred $`32,384,96`$ times respectively. One coherent address sufficed throughout. Adding a contradictory constant row yielded a dead control. This is an exact check at selected inputs, not a frequency estimate. The clock and the unmodified average use the argument above, not an assumption that this layout typically occurs.
* Separate full-rank row controls at $`256,1024,4096`$ data bits supported checked block sizes $`4,6,8`$ and used at most $`63,171,512`$ terms on the sampled demands. Those tests used the row lists directly without printing the corresponding large rings. The [Lean steps](../lean/PrefixHoles.lean) replayed on the same archive with trust zero and axioms `propext` and `Quot.sound`. The action and probability estimates are handwritten.

The adjacent searches covered abelian coset identification and augmented-cube routing. Priority for the remaining comparison is open. The lower price here **allows** advance computation of the solution from the public graph, so it cannot be taken as a lower bound on the difficulty of that computation. A method that solves a nonlinear source on arbitrary public rows is still missing.
