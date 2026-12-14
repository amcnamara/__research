# Exact sign reads on the six-edge theta graph and its connected chains

Three paths of length two share both endpoints. The six edge signs $h$ are hidden. At thermal error probability $p=1/4$, a sampler must draw the exact active spin law for every signing, using adaptive individual sign reads and private randomness. The minimum worst-signing expected read count is **$`859/285`$**. This exceeds the previous $284/95$ lower bound by $7/285$. A single rational sampler attains $283/95$ on every zero-syndrome signing and $859/285$ on each other signing. These are also separately optimal as averages within their respective classes. The optimum under a uniformly random signing is $571/190$. [Prior theta bounds and sign-query model](exact-sign-reads-on-a-theta-graph.md)

For $k$ such gadgets connected in a chain by $k-1$ individual bridge edges with independent hidden signs, the exact minimax mean read cost is
```math
                   k\,\frac{859}{285}+\frac{k-1}{2}.
```
The optimum under independent fair signs on every edge is $k(571/190)+(k-1)/2$. The claims include shared randomness, adaptive stopping and arbitrarily interleaved queries across gadgets.

## Gauge symmetry and the realization constraints

Let $`\mathcal C`$ consist of the 16 six-bit edge-difference words having the same parity on all three arms. Each has two spin lifts. On input $h$ the target mass for $`y\in\mathcal C`$ is $`P_h(y)=3^{6-|h\oplus y|}/\sum_{z\in\mathcal C}3^{6-|h\oplus z|}`$. The input has zero syndrome precisely when $`h\in\mathcal C`$. Adding a common gauge $`c\in\mathcal C`$ to the simulated signs and output differences preserves the target and read costs. Permuting arms or swapping the two positions of any arm does so as well. Averaging these actions gives a symmetric procedure, preserving each sector-average cost and weakly decreasing the worst cost. An independent fair root gives the exact spin law.

Cache answers so that each edge is read at most once. At a partial state let $M$ be the set of read positions and $`b=h|_M`$. For each unread $i$ let $q(M,b,i)$ be the mass of taking that next query, including the probability of reaching the state. For $`y\in\mathcal C`$ let $s(M,b,y)$ be the mass of stopping there with output $y$. These masses are independent of the remaining signs, because each compatible input reaches a specified adaptive history on the same set of coins. Summing over histories with the same $(M,b)$ permits arbitrary ordering decisions. Write $`b_{-i}`$ for the restriction omitting $i$. The equations are
```math
 \sum_{i\notin M}q(M,b,i)+\sum_{y\in\mathcal C}s(M,b,y)
   -\sum_{i\in M}q(M\setminus\{i\},b_{-i},i)=\mathbf1_{\{M=\varnothing\}},
 \qquad \sum_{M}s(M,h|_M,y)=P_h(y).
```
The expected number of reads on $h$ is $`\sum_M\sum_{i\notin M}q(M,h|_M,i)`$. Conversely, at a reached state an algorithm chooses among the outgoing queries and stops in proportion to their nonnegative masses. Induction on $`|M|`$ gives the specified realization probabilities.

To index a flow row, encode an unread arm by A, an arm with one read by B, and two reads with even or odd answer parity by C or D. Sort the three letters and take the lexicographically smaller result after allowing a simultaneous C–D interchange. This classifies the states under the symmetry group. On incomplete arms an unread edge can absorb the parity required to extend any gauge; on completed arms all parity changes must agree. A query column adds the number zero or one of already read signs on the queried arm to this state label. Prefix the column by Q.

For a stop column, gauge-transform $y$ to zero. Encode zero reads by A, one read with zero or one queried errors by B or C, and two reads with zero, one or two queried errors by D, E or F. Sort the arm labels and prefix them by S. Read-position swaps and arm permutations identify exactly these stop columns. The target equations are indexed by the sorted triple of error counts across the arms after sending $y$ to zero. This gives 13 flow row types and ten target row types, with 70 nonnegative action variables.

## The sampler and two exact lower certificates

All nonzero action masses are the following integers divided by 18,240. They are masses per **individual** query or stop having the indicated label. Duplicate labels among the outgoing actions each receive the listed mass.

| Query | Numerator | Stop | Numerator |
|---|---:|---|---:|
| QAAA0 | 3000 | SAAA | 15 |
| QAAB0 | 176 | SAAB | 42 |
| QAAB1 | 1960 | SAAD | 36 |
| QAAC0 | 944 | SABB | 72 |
| QABB0 | 32 | SABD | 168 |
| QABC0 | 304 | SBBB | 48 |
| QBBC1 | 40 | SBBD | 528 |
| QBCD1 | 160 | SBDD | 160 |
| | | SDDE | 272 |
| | | SDEF | 24 |

Let $A$ be the integer matrix of the equations above after identifying action columns, retaining one representative per row type. Each row coefficient counts concrete actions, with incoming query actions carrying the minus sign. Let $d$ be the right-hand side and $`c_0,c_1`$ the read-cost rows for a representative signing of each syndrome class. Order the rows as follows.

    FAAA FAAB FAAC FABB FABC FACC FACD FBBB FBBC FBCC FBCD FCCC FCCD
    P000 P001 P002 P011 P012 P022 P111 P112 P122 P222

Here F introduces a flow row, and P a target row with the three arm error counts. Two dual vectors in this order are

    v0     3 12 3 12 0 -1 -2 0 -12 -8 -4 -2 -1     1 2 -3 -8 4 -9 0 -32 2 -5
    3 v1   9 36 9 36 0 -7 -2 0 -36 -20 -16 -2 -7   1 14 -15 -32 28 -33 0 -104 14 -17

They satisfy $`A^\top v_a\le c_a`$, with $`d^\top v_0=283/95`$ and $`d^\top v_1=859/285`$. The table vector $w$ is nonnegative, has $Aw=d$, and attains both values. These finite comparisons can be verified by enumerating the six-bit masks in the formulas above. For example the first flow equation gives $6(3000)+16(15)=18240$. The verifier checks every concrete partial-state orbit, all 23 rational equations and all 140 dual column inequalities. Thus every exact symmetric sampler has $`c_a w'\ge d^\top v_a`$ on each class. Twirling proves the corresponding lower bound for general samplers under either class-uniform prior. Since 16 of the 64 inputs have zero syndrome, the fair-sign average follows. [Exact certificates and executable oracle sampler](../experiments/six_edge_theta_optimum.py)

## Direct sum with interleaved reads

A difference word on the connected chain is legal precisely when each theta restriction lies in $`\mathcal C`$. Bridge differences are unrestricted, and a global fair root chooses one of two spin lifts. The active weight factors over these restrictions and the bridges. Independent use of the table therefore attains the sum of its costs. On each bridge read and copy the sign with probability $1-2p$, and otherwise draw a fair difference without a read. This gives the required error probability $p$ on either hidden sign.

For the worst-case lower bound, draw each gadget signing independently and uniformly from the nonzero-syndrome class and each bridge sign fairly. An exact chain algorithm induces an exact sampler on any chosen gadget: draw the other signs from their stated priors as private coins, answer all outside queries locally and forward only the queries on the chosen gadget. For every one of its 64 possible signings the output restriction has the required law, even when this local signing is outside the prior's support. Its mean local reads under the nonzero prior are therefore at least $859/285$. A fair hidden bridge incurs at least $1-2p=1/2$ expected reads, since a skipped sign contributes half an error in expectation and the total error probability is $p$. Sum by linearity. No independence among the algorithm's query decisions is required. Using fair gadget signings in this argument gives $571/190$ per gadget, establishing the separate uniform-prior optimum.

Run the checks from the repository root.

    python3 -B experiments/six_edge_theta_optimum.py

An independent forward traversal of the conditional action probabilities reproduces all 2,048 full spin probabilities across the 64 signings, including both global lifts, and verifies each signing's stated mean cost. The certificates and traversal use rational arithmetic and the Python standard library.
