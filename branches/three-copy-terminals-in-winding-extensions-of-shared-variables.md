# Three occurrence copies of a shared source variable

Summing two genuine internal bits makes a three-scope path windable on the [matched torus promises](summing-three-native-junctions-beyond-every-adjacent-pair.md). A different use of winding would split a high-occurrence variable into distinct terminal bits and ask a hidden circuit to report consistent copies. There is a sharp cost even on connected, easy source instances. For $k$ independent fair source bits with three named copies each, a single winding terminal law has full reverse second moment at least $2^k$. One terminal law attains this bound. A circuit may have arbitrarily many hidden vertices and may know every input sign.

## One triple and arbitrary conditioning

Let $Q$ be the normalized law of three exposed Boolean terminals of a winding circuit. Write $a=Q(000)$ and $b=Q(111)$. The ternary winding inequality gives

```math
 ab\ \le\ Q(001)Q(110)+Q(010)Q(101)+Q(011)Q(100)
 \ \le\ (1-a-b)^2/4 .
```

For the last bound, use the product of the total masses on the two sides of the three pairs, then the arithmetic-geometric mean inequality. Thus $`\sqrt a+\sqrt b\le1`$. With real weights equality is possible along the whole boundary. Rational biases give a dense subset of it. Copy one Bernoulli bit onto two terminals with binary equality and put an independent bit with the same bias on the third. Pinning terminals uses unary indicators and summing terminals uses all-ones unaries. Both operations preserve windability by circuit closure. The inequality therefore holds conditional on any positive-mass history of earlier terminals after summing all future terminals. [McQuillan, Lemma 16 and Theorem 6](https://arxiv.org/html/1301.2880)

For one fair copy triple even total variation has a sharp lower bound of $`\sqrt2-1`$. The overlap with the target is $`\min(a,1/2)+\min(b,1/2)`$. Take $`a\ge b`$. For $`a\le1/4`$ this is at most $1/2$. On $`[1/4,1/2]`$ the bound $`a+(1-\sqrt a)^2`$ is convex and maximized at an endpoint. For $`a\ge1/2`$ the bound $`1/2+(1-\sqrt a)^2`$ decreases. The largest overlap with real weights is $`2-\sqrt2`$, attained by the construction above at $a=1/2$. In the finite rational-weight circuit model this is a supremum. Equality would require the irrational mass $`b=3/2-\sqrt2`$. Rational biases approaching $`1/\sqrt2`$ give total variation tending to $`\sqrt2-1`$.

## Several triples and exact sharpness

Write $D(x)$ for the word repeating each of the $k$ bits of $x$ three times and $`q_x=Q(D(x))`$. For any fixed mask $e$, iterating the conditional ternary inequality down the binary tree of allowed prefixes gives

```math
                  \sum_x\sqrt{Q(D(x)\mathbin{\oplus} e)}\le1 .
```

The two branches at each node are complementary after its fixed coordinate switches. Zero-mass branches contribute zero. For any label distribution $p$, Hölder gives

```math
 \sum_x\frac{p_x^2}{q_x}
 \ \ge\ \frac{(\sum_x p_x^{2/3})^3}{(\sum_x\sqrt{q_x})^2}.
```

Missing support has infinite cost when $`p_x>0`$. Projecting a full report to its terminals can only decrease reverse second moment, by Cauchy–Schwarz on fibers.

Consider a mixture with weights $`\lambda_j`$ of $M$ fixed winding laws, followed by an informed choice of at most $h$ bit edits on the whole output. There are $`V=\sum_{i=0}^h\binom{3k}{i}`$ possible edit masks on the retained terminals. The probability of each consistent edited word is at most the sum of incoming probabilities over masks. Subadditivity of the square root gives $`\sum_x\sqrt{q_x^{\rm out}}\le V\sum_j\sqrt{\lambda_j}`$. For uniform $p$ this yields

```math
        C\ \ge\ \frac{2^k}{V^2(\sum_j\sqrt{\lambda_j})^2}
            \ \ge\ \frac{2^k}{M V^2}.
```

The bound is exponential for polynomial $M$ and $`h=\lfloor k/64\rfloor`$, since $`6H_2(1/192)<1/2`$, with $`H_2`$ binary entropy. For a selector retaining one of repeated candidates, a union bound replaces $`\lambda_j`$ by the expected number of attempts using chart $j$, provided that each fresh draw conditional on its past has its specified chart law.

At $h=0$ and $M=2^j$, $`0\le j\le k`$, use one equally weighted chart per setting of $j$ named bits. Pin their triples. For each remaining triple draw a fair binary equality pair and an independent fair third bit. Every consistent word has mass $`2^{-j}4^{-(k-j)}`$, so $C=2^k/M$ on the terminals. In particular one chart already attains $2^k$.

## A connected native control on both promises

Choose a simple connected 8-regular graph on $k$ vertices, for example the circulant with offsets $`\pm1,\ldots,\pm4`$ for $`k\ge9`$. A vertex carries payload $`x_i`$. Each edge $ij$ has a private flag $`y_{ij}`$ and one scope $`(x_i,x_j,y_{ij})`$. On YES print twice the four clauses forbidding the four corners with $y=1$. On NO print all eight forbidden corners once. Both prints have identical scopes and multiplicities, with $`s=8|E|`$. At zero flags every payload is perfect on YES. Every assignment on NO loses exactly $`s/8>3s/32`$.

For both five-row printers, the conditional mass of one scope is proportional to the product of its clause weights $`H_{|x\oplus z|}`$ over forbidden corners $z$, where $x$ here is the three-bit scope word. Changing either payload permutes the factors with the same flag. Thus all $k$ payloads are exactly independent and fair, also conditional on all flags, at the registered cold weight on both promises. An exact native draw uses one fair bit per vertex, the computable two-entry flag weight per edge, and the original private conditionals. [Literal weights and lifts](sat-loss-at-five-row-private-junctions.md)

Each payload occurs at eight distinct scopes. Any partition into groups of at most three scopes exposes it to at least three groups. If a proposed adapter reports three separate occurrences as winding terminals, exact copying embeds the native target on the diagonal $D(x)$. The price above applies to this extended report, including with exact microscopic completion of its consistent words. Sampling the single shared variable and copying its value deterministically gives cost one. The obstruction concerns retaining the separate terminal values. Other factorizations, unrestricted decoding of inconsistent terminals, and signed-input algorithms on the complete SAT reduction remain open.

The independent finite check evaluates ternary integer tables, conditional trace bounds and sharp finite mixtures. It enumerates literal private fillings at both anchor values and both printer settings, then tests connected YES and NO instances on eleven payload vertices. [Exact checker](../experiments/check_winding_copy_terminals.py)
