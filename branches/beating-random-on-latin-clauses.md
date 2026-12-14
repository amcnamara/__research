# A deterministic advantage on every satisfiable full cyclic clause table

Put one arbitrary forbidden corner on every triple $`(A_i,B_j,C_{i+j})`$ of an explicit cyclic addition table of order $D$, with $m=D^2$ clauses. For every fixed $`\eta>0`$ a deterministic polynomial-time algorithm finds a word with loss fraction at most
```math
                         \frac{13}{108}+\eta
```
on **every satisfiable input**. Thus the satisfiable fraction is at least $`95/108-\eta`$, an improvement of $`1/216-\eta`$ over a uniform random word. The algorithm uses all three spins of the forbidden corners. It needs no planting, trusted spins, or bound on the parity errors of the unknown witness. A faster version with a smaller constant advantage uses only the parity decoder and row correlations of three sign matrices. On arbitrary finite abelian addition tables the first algorithm gives loss at most $`1/8-1/2304+\eta`$.

Exact SAT on the prime cyclic tables is [NP-complete](compiling-sat-to-cyclic-clause-tables.md). That compiler preserves the original optimum in absolute units and changes the denominator to $D^2$. The approximation proved here leaves an additive number of violations proportional to $D^2$.

## Which term pays for a witness with poor parity agreement?

Use signs $`f_{Ci}`$ for the forbidden corner of clause $C$, and let $`S_C=-\prod_{i\in C}f_{Ci}`$. Write $U(x)$ for the sum of all $`f_{Ci}x_i`$ and $Q(x)$ for the sum of all $`f_{Ci}f_{Cj}x_ix_j`$ over unordered pairs in clauses, with each incidence counted. For the actual number of violated clauses $V$,
```math
             8V(x)=m+U(x)+Q(x)-\sum_C S_C\prod_{i\in C}x_i.
```
In particular, if $w$ is a satisfying word with preferred-parity error fraction $e$, then $U(w)+Q(w)=-2em$. In the three parts the quadratic coefficients form three dense $D$-by-$`D`$ sign matrices: each pair of sites from different parts occurs in exactly one clause. The unary coefficients are known integers of magnitude at most $D$.

For any fixed $`\delta>0`$ deterministically find $y$ with $`U(y)+Q(y)\le\min_x(U(x)+Q(x))+\delta m`$. Here is a direct argument for this particular graph. Fix a comparison minimizer. Sample $s$ indices independently with replacement from each of parts $B,C$ and try all assignments of signs on those indices. For the guesses corresponding to the minimizer, approximate the linear field at each $A$ site using the exact unary coefficient and $D$ times the sample mean from each other part. Each sign sample has variance at most one, so the expected sum of absolute field errors is at most $`2m/\sqrt{s}`$. Choosing every $A$ sign to minimize its estimated field costs at most twice this total relative to the best response to the true $B,C$. Fix this candidate $A$. With a fresh sample from $C$, choose $B$ using its exact unary and $A$ fields and its estimated $C$ field. Conditional on the already fixed $A$, this adds at most $`2m/\sqrt{s}`$ in expectation. Finally minimize over $C$ exactly. Taking $`s\ge(6/\delta)^2`$ gives the bound by enumeration of all sample indices and sign guesses and exact scoring. For fixed $`\delta`$ the exponent is constant. This is the dense quadratic approximation step; the ternary clause table itself has only $D^2$ of the $D^3$ possible triples. [Arora, Karger and Karpinski, dense approximation schemes](https://www.sciencedirect.com/science/article/pii/S0022000098916051)

Now multiply each of the three parts of $y$ by a common sign for that part. Use probability $1/2$ at $(+,+,+)$ and probability $1/8$ on each of the three patterns having one minus and on $(-,-,-)$. Each one-part mean and each two-part product mean is $1/2$, while the three-part product mean is zero. Therefore one of these five words has actual loss at most
```math
               m/8+(U(y)+Q(y))/16\ \le\ m\big((1-e)/8+\delta/16\big).
```
Score the five explicitly. The coefficient $1/2$ is optimal for this cancellation rule. If all six first and second moments of a three-sign law equal $c$ and the third moment is zero, Walsh inversion gives probability $(1-2c)/8$ at $(+,-,-)$, forcing $`c\le1/2`$.

The independent parity branch seeks an ordinary table $`a_i b_j c_{i+j}`$ near $S$. On cyclic groups the [four-square decoder](decoding-even-latin-clause-phases.md) run in the ordinary sector produces one with error fraction at most $13e$, even for arbitrary $e$. For this use one must run the ordinary sector regardless of the inferred carry: the comparison in this argument is the Boolean witness. Try the four uniform sign flips of parts with product $+1$. In a cell with wrong parity the four words visit its four possible corners exactly once each, and cells of correct parity always pass. Thus one word has loss at most $13em/4$. The algorithm scores candidates from both branches without knowing $w$ or $e$. The maximum over $`0\le e\le1`$ of $`\min(13e/4,(1-e)/8)`$ is $13/108$, at $e=1/27$. Taking $`\delta\le16\eta`$ proves the cyclic claim.

The same comparison quantifies the near-satisfiable case. For an optimal word of raw loss fraction $`\tau`$ and parity error $e$, the identity reads $`(U+Q)/m=8\tau-2e`$. The two bounds become $13e/4$ and $`(1-e)/8+\tau/2+\eta`$. Their intersection gives a raw loss fraction at most $`13(1+4\tau)/108+\eta`$. Taking the better of this output and deterministic conditional expectation under fair independent signs caps the loss at $1/8$. In particular the strict advantage extends to every fixed $`\tau<1/104`$ for small enough fixed $`\eta`$. Almost-satisfiable outputs can occur on either side of the exact cyclic reduction because the denominator is the full table size.

For general finite abelian groups the ordinary-sector decoder gives error at most $27e$ if $`e<1/288`$. In this range its raw loss fraction is at most $`27/(4\cdot288)`$. Otherwise the dense branch gives at most $`(1-1/288)/8+\delta/16`$. This proves the stated uniform advantage without enumerating exponentially many doubling-coset signs. [Arbitrary-rank decoding](decoding-even-latin-clause-phases.md#a-robust-coboundary-decoder-at-arbitrary-two-rank)

## A faster dense calculation

If $`e\ge1/32`$ on a cyclic input, one of the three unary layers or three pair matrices contributes at most $-e m/3$ at $w$. For each unary layer minimize its field sum exactly and leave the other two layers fair and independent. This isolates its term in the expected loss. The other bits may be set deterministically by conditional expectations.

For a pair block $B$ let $`\kappa=e/3`$. If Boolean vectors have $`|a^\top B b|\ge\kappa D^2`$, then $`\|B^\top a\|_2^2\ge\kappa^2D^3`$ by Cauchy–Schwarz. On the other hand $`a^\top BB^\top a\le\sum_i\|(BB^\top)_{i,*}\|_1`$. Some printed row $`B_{i,*}`$ therefore gives $`\|B B_{i,*}^\top\|_1\ge\kappa^2D^2`$. Try every such row on one part and choose signs on the other against its product with $B$. Reversing both parts together with probability one half and taking the third part independently fair isolates this negative pair contribution. Try both simultaneous signs and best-respond in the third part. Thus for $`e\ge1/32`$ some returned word has loss at most $m(1/8-1/73728)$. For $`e<1/32`$ the cyclic parity decoder already has loss below $13m/128$. The computation of the three pair blocks takes $O(D^3)$ operations in addition to the parity branch.

The [finite controls](../experiments/beating_random_on_latin_clauses.py) test the raw identity, layer-flip averages, row correlations and isolated-term rounding. Reaching a smaller fixed gap on arbitrary SAT sources still requires a mechanism for correcting the parity-dominated cases on their actual supports, or a reduction that preserves a sufficiently large soundness gap on the cyclic table.
