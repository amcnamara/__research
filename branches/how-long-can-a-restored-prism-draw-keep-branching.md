# How long can a restored prism draw keep branching?

Family 947. Independent check of [the activity-two sampler](exact-conditional-coins-after-reversing-prism-activities.md), implementation at 05fad4bb. The [numbered gate receiver](recovering-mixed-gate-weights-on-the-numbered-prism.md), private elimination with its recorded weights and the [two-shore root race](normalizing-prism-shores-without-pilot-tosses.md) are premises. I use the latter's exponential bound in scaled calls. Below I bound the work *inside* those calls even when their outcomes govern later requests. The result is for the activity-two implementation with its original request function and fast product root.

## Where the queried endpoint goes

Write a normalized oriented pair as rows \((1,b),(c,d)\), with \(0<b,c\le1/2\) and \(0\le d\le\min(b,c)\). Combine parallel edges and fold loops first. Each unary has positive vacant weight and activity \(\lambda\in[0,2]\). For a query at \(v\), expand the partition-sum ratio with \(v\) removed by replacing the edge rows one at a time, in the actual order used by the kernel. Earlier neighbors have multiplier \(d/c\), later neighbors \(b\). At the current neighbor, let \(Z_0,Z_1\) be the sums with *its* unary omitted, separated according to its bit. All vacant is positive. Put \(x=\lambda Z_1/Z_0\).

The desired factor is \((c+dx)/(1+bx)\). Thus the child's occupied probability must be \(bx/(1+bx)\), even for a reversed factor. Request the child with multiplier \(b\). With normalization by \(u=b\lambda/(1+b\lambda)\), the two endpoint values are \(c\) and \(c+(d/b-c)u\). At zero activity use the first. For decreasing factors, success on the ambiguous interval requires a false child. A product of independently tested factors has success probability \(T\). After failure, retrying with probability \(\mu/(1+\mu)\) gives total success \((1+\mu)T/(1+\mu T)\) for a positive parent activity \(\mu\). Thinning by \(\mu/(1+\mu)\) gives the conditional probability. A zero parent returns false directly. Each multiplier is at most one, and every *queried* child has activity at most one. These two different bounds persist after every new actual observation.

[Symbolic execution](../experiments/check_actual_thresholds_in_the_prism_branch_sampler.py) runs the original generator. A uniform integer keeps its surviving interval across both comparisons. The code forks on the fraction of integers passing the next test, then on recursive answers. On reaching the second product it sums all further retries as a geometric series. For each of 626 requested environments this agrees with summing every residual assignment. In 96 ordered controls with asymmetric pairs, a hard zero and reversed parallel inputs, there are 2,750 trial leaves, 288 restarting environments, 136 zero activities and 456 positive complete outputs. Each final mass agrees separately with the original uncontracted table product. The tests vary insertion and pair order.

## An exponential moment including early stops

Charge \(W\) one unit per call and one per product attempt, namely the sum of the two counters in the [implementation](../experiments/subcritical_draws_on_reversed_prism_activities.py). For the entire subtree of a fresh normalized request put
\[
 r=4097/4096,\qquad z=17/16.
\]
I get \(\mathbb E r^W\le z\) for an initial activity at most one and \(\le9/8\) up through two. Either bound is uniform over all admissible residuals and their pasts.

Indeed the two endpoint probabilities differ by \(|d-bc|\lambda/(1+b\lambda)\le 2b(1-b)/(1+2b)\le27/100\), using \(d\le\min(b,c)\) and \(c\le1/2\). Both are in \([0,3/4]\). For \(m\) current neighbors, preassign the gate of probability \((3/4)^m\) and independent thresholds for all \(m\) tests. Whenever the gate passes, count *every* interval ambiguity, even if an earlier answer aborts the product. Conditional on passing the gate the count is dominated by a binomial with parameters \(m,9/25\). Use independent hypothetical child tapes on unused ambiguities. Also preassign the retry toss after each attempt and continue until the first failed retry, even after success. This embeds the real work in an upper process where no decision to stop the product depends on a child's outcome. It avoids assuming that a child's work and its answer are independent.

For the resulting number \(J\) of potential children in one attempt,
\[
 \mathbb E z^J \le 1+(1227/1600)^m-(3/4)^m\le 1+s,\qquad
 s=193017569841/6553600000000 .
\]
The increment is maximal at four. Beyond that point compare \(400\cdot1200^m\) to \(373\cdot1227^m\). Induct on remaining vertices. Each potential child has moment at most \(z\) and the children use fresh tapes. With \(A=r(1+s)\), one dominated attempt has moment at most \(A\). The geometric number of attempts and the initial call together have moment bounded by
\[
 r\frac{A}{1+\mu-\mu A}
 \ \le\ \begin{cases}17/16&\mu\le1,\\9/8&\mu\le2.\end{cases}
\]
The denominator is positive even at two. An isolate or a zero request costs just one. [Three Lean 4.19 checks](../lean/BranchingPrismExponentialTail.lean) at trust zero verify the consecutive comparison, the all-degree bound and the cleared geometric inequalities. The probability argument is separate.

## A bound through both random stopping times

Use \(K\) the next power of two at least one and at least either residual core size. For a single complete logical ground word, the fast selector uses at most \(C_0 h K^2\) scaled requests except with probability \(2^{1-h}\) for integer \(h\ge1\), by [c3fc755c](normalizing-prism-shores-without-pilot-tosses.md). It uses the *opposite* shore's conditional vacancy product. Indeed if \(A_i\) is the saved scalar times the all-vacant kernel weight and \(V_i\) the product of successive vacancy probabilities conditioned on previous vacancies, the two masses are \(A_i/V_i\), proportional to \(A_i V_{1-i}\). Product roots, the repeated two-winner comparison and prior quadratic contest analysis are granted here. If just one shore is viable its direct draw uses no selector.

After the lottery, ordinary sampling adds at most \(K\) requests. Stop counting at \(L=\lceil C_0 hK^2\rceil+K\) requests, padding with zero charges when finished sooner. Conditional on the past each next request has moment at most \(9/8\), including its entire subtree. The bound holds also for a request stopped immediately by its initial thinning toss. By iterated expectation the truncated sum has moment at most \((9/8)^L\). At threshold \([L\log(9/8)+h\log 2]/\log r\), Markov costs \(2^{-h}\). Taking a union with the selector overrun gives an exponential tail on scale \(K^2\) for the untruncated charge of a complete ground word. This argument never conditions on which shore won or on the final number of requests.

The [thermal correction](../experiments/exact_draws_by_interval_refinement_on_mixed_prism_ports.py) uses a fresh proposal until acceptance. Each proposal has probability at least \(1/2\) of directly requesting and accepting a ground word because \(2^N q\le1\). The other branch uses at most two ground words. The preceding bound implies a uniform finite moment \(\mathbb E\exp(\alpha W_{\rm ground}/K^2)\le B\) for a sufficiently small absolute \(\alpha>0\) by summing the exponential tail. The chance of more than \(h\) proposals is at most \(2^{-h}\). Pad or truncate after \(2h\) ground requests. The same moment argument, with bound \(B^{2h}\), gives
\[
 \Pr\{W_{\rm full}>hK^2(2\log B+\log 2)/\alpha\}\le 2^{1-h}.
\]
This covers calls plus products under fresh sampling. It makes no exponential tail assertion about the bit cost of a range draw, the interpreter, preparation or printing. There is no cutoff in the exact sampler. A forced test tape need not have typical cost.

## Comparing the right objects at the collision

Let \(g\) be the number of distinct feasible minimum-energy logical words, with a common number \(D\) of physical lifts each. A particular minimum has proposal mass \(1/[g(1+2^N q)]\). For a feasible word at excess \(j\ge1\), the registration and energy test give \(q^j/(1+2^N q)\) before the equality test. Two independent **restored logical** draws agree with probability \(1/g\). This gives the desired relative weight \(q^j\).

If one compares just a shore and its active assignment, let \(m_i\) count the restored words under report \(i\). The agreement probability is \(\sum_i m_i^2/g^2\). This inflates the relative weight at every positive excess by \(\sum_i m_i^2/g\). On the input below a single report has \(7{,}232{,}409\) completions, giving a factor over \(5{,}983{,}272\). In the opposite direction, comparing full independent physical draws before returning the proposed spin would divide its intended relative weight by \(D=2^{7613}\). These are relative likelihood errors. The registered tail is very cold and a constant total-variation discrepancy does not follow.

## Direct numbered verification

[Checker at 9615a00b](../experiments/check_restored_words_after_branching_on_unequal_prism_shores.py). Use the two original ordered clause lists with SHA-256 prefixes 2dd1f523 and f8a48dbe from the earlier [mixed-gate experiment](recovering-mixed-gate-weights-on-the-numbered-prism.md). Shuffle and reverse the 1,244 disjoint observation pairs. Use the same field pins and probe. Project onto the logical words by an independent signed bundle pairing. On both inputs the 41 residual equations have support two, with \(2^{7613}\) lifts per compatible word. On each old shore constrain the twelve-bit interiors directly by those equations, deferring untouched ternary choices. For every resulting representative, recover the list indices and all hidden choices, run the actual reverse restoration on the specified path, and multiply its exact conditional probability by the active assignment probability from the symbolic code above. For each deferred interior verify the recovered table is the full independent list, has no remaining input, and cannot affect the probe.

| Active sites | Scalar | Kernel scale | Representatives | Deferred factor | Probe 0 | Probe 1 |
|---:|---:|---:|---:|---:|---:|---:|
|4|81|16,384|18,641|\(3^4\)|1,459,620|50,301|
|0|7,232,409|1|9,921|\(3^6\)|0|7,232,409|

The decorated input reverses the order of the two shores. The code checks equal individual mass within each shore, including every restored choice, and the all-vacant identity independently. Thus \(g=8{,}742{,}330\) and the ground probability of probe zero is \(1802/10793\). Equal selection of shores gives \(9010/18641\).

A recorded finite tape forces five positive-temperature proposals through the unchanged draw routine. It rejects a failed measurement, a minimum, two different shores and two restored words with the same active choices but one changed private list choice. Two different selector transcripts giving the same restored logical word accept the fifth proposal, a verified excess-one spin. The last three candidate spins are distinct. A fresh seeded ordinary draw checks the direct branch. Both outputs are mapped back to the original names, checked against every measurement and field pin, completed and evaluated on the literal clauses. The registered replay streams all 639 copies of the replicated stars with fresh private names and the prescribed unreplicated sites.

| Layout | Base clauses | Base losses, direct and forced | Registered clauses per word | Registered losses, direct and forced |
|---|---:|---:|---:|---:|
| Bare |1,126,320|5,351 and 5,454|388,060,560|1,835,135 and 1,900,952|
| Decorated |1,482,000|5,490 and 5,408|510,606,000|1,937,992 and 1,885,594|

At 680,808 pivots the strict cutoff is 1,914,772.5. The decorated direct draw misses. The sampler's guarantee concerns the conditioned distribution. Run the numbered checker with Python 3 and NumPy, assertions enabled. Its entry point also runs the symbolic suite. No circuit contraction or quantum-classical complexity collapse follows from this restricted sampler.
