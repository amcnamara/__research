# Hamming advice from clause phases on a signed chain

An ordinary connected proper 3CNF can have an easily recovered unique word while every shallow alternating clause-phase and single-site mixer circuit has superpolynomially small probability of beating random Hamming agreement by the required amount. On the same formulas an explicit alternating circuit attains inverse-polynomial success at the matching depth scale. On arbitrary formulas, signed components inferred from their clauses also give a deterministic library with a computable agreement guarantee. These results concern the measured assignment on the original variables. [Whole-word advice criterion](weak-literal-advice.md)

## Ordinary clauses with a unique target

Fix any word $w$ on $`n\ge 6`$ sites. Print the relation $`x_i\oplus x_{i+1}=d_i=w_i\oplus w_{i+1}`$ for each edge of a path. To print it, forbid the four wrong ternary rows on those two sites and a spectator. Use spectator $i+2$ for $`i\le n-2`$ and $n-3$ for the final edge. For a row, the corresponding proper clause is false precisely on that row. On the distinct scope $`\{1,2,4\}`$ forbid the four rows with $`x_1\ne w_1`$. The resulting $4n$ ternary clauses have bounded occurrence, no repeated clause and no auxiliaries. The four clauses of a packet share a scope. Their total violation count is exactly the indicator of the violated pair parity or the violated pin. Propagating the pin down the path recovers the unique solution in linear time.

A direct Walsh measurement already loses the complete signing on this family. Prepare a uniform assignment, compute any normalized scalar or vector phase depending on the ordered list of packet defects by the same function on all signings, apply Hadamards to the assignment and measure its frequency. Replacing target zero by $w$ translates the phase table by $w$. At each frequency $a$ this multiplies its vector amplitude by $`(-1)^{a\cdot w}`$, so the measured frequency and its conditional ancillary density matrix are identical for all $w$. The statement continues to hold for repeated independent frequency measurements, including adaptive choices from earlier such records. Under a uniform $w$, any polynomial library obtained from those records alone has Hamming advantage $a$ with probability at most $`M\exp(-2a^2/n)`$, for library size $M$. Indeed a fixed output agrees with independent fair bits. This observation specifies the information lost by that measurement. The printed clauses still reveal all signs classically.

## A depth bound on the actual measured word

Start from $`|+\rangle^{\otimes n}`$. In each round apply an arbitrary diagonal phase to each packet defect, then arbitrary single-site rotations about $X$. Both phase values and all rotation angles may vary across packets, sites and rounds, and may depend on the entire signed formula. Ordinary QAOA with the total clause violation count and common mixer angles is included. The phase assigned to a packet uses its defect bit, as a common phase angle on its four original clause costs does. Independently reweighting the four forbidden rows can break this property.

Let $Y$ be the final computational-basis word after $p$ rounds, and let $`S=\sum_i(-1)^{Y_i+v_i}`$ for **any** fixed comparison word $v$. Removing the anchor gate makes every layer commute with $`X^{\otimes n}`$, so all one-site output signs are then unbiased. A backwards light cone grows by at most one edge per round. Indeed all gates in a phase layer commute, so gates disjoint from the support at the start of that layer may be cancelled first. Removing the pin therefore leaves the marginal unchanged outside the first $p+1$ sites. In particular $`\mathbb ES\le p+1`$, uniformly in the angles and the comparison word.

Output signs at sites in one residue class modulo $m=2p+1$ are jointly independent. Their backwards cones have disjoint input supports and expectations factor in the initial product state. For centered signs $`Z_i`$ and any real $u$, generalized Hölder over the residue classes and the elementary bounded-variable moment bound give

```math
 \mathbb E e^{u\sum_i Z_i}
 \le \prod_{r=0}^{m-1}
       (\mathbb E e^{mu\sum_{i\equiv r}Z_i})^{1/m}
 \le e^{mnu^2/2}.
```

Consequently the probability of at least $n/2+a$ agreements with $v$ is at most

```math
 \exp\!\left(-\frac{(2a-p-1)_+^2}{2n(2p+1)}\right).
```

The bound survives polynomial lists of runs by a union bound, or adaptively chosen angles in fresh runs by conditioning on previous records. A preselected signed permutation of the measured coordinates just changes $v$. The argument does not cover a global decoder of the measurement and the printed signs, intermediate feedforward, or a symmetry-breaking state preparation. For any fixed $`0<\epsilon<1/2`$, $`a=n^{1/2+\epsilon}`$, and $`p=o(n^{2\epsilon}/\log n)`$ the direct success probability is superpolynomially small even on each of these YES inputs.

## A matching circuit using the printed defects

Partition the chain into consecutive segments of length $L$, with a possible shorter last segment. Leave the first site of each segment in $`|+\rangle`$. At step $j$ of a segment activate just the next edge from its current right endpoint $i$ to the fresh site $i+1$. Up to a global phase, its diagonal operation is $`\exp(-i\pi(-1)^{d_i} Z_iZ_{i+1}/4)`$, obtained by multiplying the violated-packet sector by $i$. Follow with $`\exp(-i\pi X_{i+1}/4)`$. On $`|b\rangle|+\rangle`$ the two gates output $`e^{-i\pi/4}|b\rangle|b\oplus d_i\rangle`$ when the exponential form of the first gate is used. The scalar is independent of $b$. All segments run in parallel. After at most $L-1$ rounds the measured segment words are independent, each equally likely to equal the target segment or its complement. This construction uses site- and edge-dependent angle choices in the stated circuit class. It requires only the local printed relation on each activated edge and never uses the endpoint pin.

For $`B=\lfloor n/L\rfloor`$ full segments, their signed agreement is distributed as $L(2J-B)$ with $`J\sim\mathrm{Bin}(B,1/2)`$. The remainder can cost at most $L$. Choose $L$ of order $`n^{2\epsilon}/\log n`$. Then $B$ grows polynomially and attaining signed agreement $`2n^{1/2+\epsilon}+L`$ on the full segments requires a deviation $`O(\sqrt{B\log n})`$ in $J$. A single binomial mass at that deviation is at least $`B^{-1/2}\exp(-O(\log n))`$ by Stirling's formula, hence inverse polynomial in $n$. This yields the matching depth order for the probability requirement. At $L$ of order $`n^{2\epsilon}`$ an interval of binomial masses gives constant success. Sampling one independent classical orientation per segment yields exactly the same word law.

## A library certified by original clauses on arbitrary inputs

Group each formula's clauses by their three-site scope and enumerate the at most eight allowed rows per scope. Whenever all its allowed rows agree on a pair parity, add that signed edge. An empty scope proves infeasibility. Inconsistent edge signs do also. Each connected component has a computable reference pattern, defined up to complementation. Include remaining singleton sites as components. Every global satisfying word restricts to one of the two patterns on each component, even when additional clauses couple their orientations in an unknown nonlinear way. If desired, discard inferred edges before taking components to restrict the geometric range of the calculation.

Let the component sizes be $`m_j`$ and group their indices into any $`b\le\lceil\log_2(n+1)\rceil`$ sets $G$. Take an explicit four-wise independent fair sign family on the components, and for each seed include all $2^b$ flips of the group orientations. A degree-three random polynomial at distinct points over a binary field of order between the number of components and twice that number, followed by a nonzero binary linear functional, gives polynomially many seeds. A one-component instance needs just the two orientations. The words are obtained by orienting each computed reference pattern. For any satisfying word let $`s_j`$ be its unknown agreement sign on component $j$. Under the fair seed $r$, the sum $`U_G=\sum_{j\in G}m_j s_jr_j`$ has second moment $`v_G=\sum_{j\in G} m_j^2`$ and fourth moment at most $`3v_G^2`$. Hölder gives $`\mathbb E|U_G|\ge\sqrt{v_G/3}`$. Some seed therefore has $`\sum_G |U_G|\ge\sum_G\sqrt{v_G/3}`$. The library contains the group orientations attaining this absolute-value sum. It guarantees a Hamming **agreement surplus** of at least

```math
 \frac{1}{2\sqrt3}\sum_G\sqrt{\sum_{j\in G}m_j^2}
```

toward every satisfying word simultaneously, where the attaining candidate may depend on the word. All operations use only printed clauses. When $n/L$ equal components of size $L$ are divided nearly evenly over $`\Theta(\log n)`$ groups, with $`n/L\gg\log n`$, this gives order $`\sqrt{nL\log n}`$. A nonlinear residual SAT problem on the component orientations can remain. The certificate establishes the stated weak agreement wherever the measured component sizes suffice. [Four-wise group sign construction](weak-literal-advice.md#how-much-bias-is-independent-of-the-input) · [Exact finite controls](../experiments/quantum_source_advice.py)

## Distinct unordered scopes using eight-clause parity packets

The depth obstruction and matching circuit also hold with **one clause per unordered scope**, a unique full physical solution and a bounded number of occurrences per site. Use a path of $m$ pairs of sites, $N=2m$. For three consecutive pairs $A,B,C$ and a specified parity bit $d$, print one forbidden row on each $`(A_i,B_j,C_k)`$, $`i,j,k\in\{0,1\}`$. In $Z=(-1)^x$ coordinates its three forbidden signs are
```math
 (-1)^{i+j},\qquad (-1)^{j+k},\qquad -(-1)^{k+i+d}.
```
Expanding the three literal indicators, every one-site term vanishes in the sum. For example the sign at fixed $`A_i`$ cancels on summing $j$. For each pair its product of signs is a fixed sign times the third site's forbidden sign, which alternates in that site's own index. The raw sum of the eight violated-clause indicators is therefore exactly
```math
 V_{ABC}=1-\frac{(-1)^d}{8}
 (Z_{A_0}+Z_{A_1})(Z_{B_0}+Z_{B_1})(Z_{C_0}+Z_{C_1}).
```
It vanishes exactly when each pair agrees and its three group bits have parity $d$. Repeat the packet on consecutive group triples with arbitrary parities. The zero-cost words are exactly four sequences determined by the first two group bits. Their differences satisfy $`u_j\oplus u_{j+1}\oplus u_{j+2}=0`$, so the four differences are period three and every site is flipped by some difference.

Choose one sequence to keep. For each of the other three first-two-bit choices forbid its row on one of the distinct scopes $`\{A_0,A_1,B_0\},\{A_0,A_1,B_1\},\{A_0,B_0,B_1\}`$ of the first two groups. Each such scope sees both seed bits. These three clauses exclude just the three unwanted sequences among the four. No scope coincides with a packet scope. Arbitrarily translating the literals at individual physical sites preserves all claims and allows any desired unique target. A direct solver can read the cubic coefficient of each printed packet clause, impose its corresponding three-site parity, solve this binary linear system, and check the three boundary clauses on its four solutions.

Apply a diagonal phase proportional to the raw violation count of each packet, followed by sitewise $X$ rotations. Packet angles may be independently controlled, and the boundary phases may be arbitrary. Removing the three boundary clauses leaves the four-element translation symmetry at every layer, even with nonuniform packet angles. The backwards cone grows at most two groups per round. Thus at most $4+4p$ physical bits can have nonzero mean. The two copy indices and the group index modulo $4p+1$ give $2(4p+1)$ classes of jointly independent measured signs. The preceding moment bound applies with these constants and again excludes inverse-polynomial weak Hamming success when $`p=o(N^{2\epsilon}/\log N)`$. This includes the homogeneous raw-cost QAOA circuit.

For the upper bound, the printed raw phases and sitewise $X$ rotations generate a parity-copy gate on any desired triple of a packet in a constant number of rounds. Select one copy from each pair. Conjugate $`\exp(i\pi V_{ABC}/4)`$ by all eight subsets of $X$ flips on the three **unselected** copies and multiply the conjugates. All resulting diagonals commute. Every term containing an unselected copy cancels, leaving $`\exp(-i\pi(-1)^d Z_aZ_bZ_c/4)`$ up to a common scalar. Under a literal translation the chosen triple simply receives its translated sign. An $X$ pulse itself is a sitewise $`\pi/2`$ rotation up to phase. Following by $`\exp(-i\pi X_c/4)`$ writes $`x_a\oplus x_b\oplus d`$ into a fresh $`|+\rangle_c`$, with a phase independent of the controls, just as in the two-site calculation. Other packets can be turned off; this upper bound uses independently adjustable packet and site angles.

Start each segment with one uniform seed in each of its first two groups. From $`A_0,B_0`$ generate $`C_0`$. From $`A_0,C_0`$ generate $`B_1`$; from $`B_0,C_0`$ generate $`A_1`$; from $`A_0,B_0`$ generate $`C_1`$. Thereafter use one representative from each of the two preceding groups to generate both copies of the next group. Each target starts in $`|+\rangle`$. The necessary three-site parity is read from the unique printed clause on its scope. This takes depth proportional to the segment length, with all segments running in parallel and no boundary pin used.

Take full segments of $L$ groups, $L$ a multiple of three. Each independently yields the target with probability $1/4$, and each of its three other orientations flips exactly two thirds of its sites. Thus the full segments' signed score is $2L(4J-B)/3$ with $`J\sim\mathrm{Bin}(B,1/4)`$ and $`B=\lfloor m/L\rfloor`$. The leftover sites cost at most $2L$. The same binomial mass estimate gives inverse-polynomial full-word success at $L$ of order $`N^{2\epsilon}/\log N`$. The finite control checks the cancellation on all 64 local words for both parities, all eight choices of the isolated cubic interaction, unique decoding after physical literal translations, and the exact amplitudes of a twelve-site segment. [Checker](../experiments/quantum_source_advice.py)
