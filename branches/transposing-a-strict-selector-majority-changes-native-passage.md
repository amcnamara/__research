# Transposing a strict selector majority changes native passage

Two selector words on the same positive consecutive-triple cycle have identical cuts, local votes and active cores up to an automorphism of the printed Margulis multigraph. Each has exactly \(8N/9\) active sites. At the benchmark \(\gamma=1/3500\), the complete physical law conditional on the first word passes the original native verifier with probability \(1-e^{-\Omega(n)}\). Conditional on the second it passes with probability \(e^{-\Omega(n)}\). The distinction persists at every visited state in a fixed positive Hamming radius over polynomial runs of the unforced heat bath initialized from the respective conditional laws, except with exponentially small probability. The result holds at every original benchmark strength. The probability that the microscopic zero start enters either neighborhood with the requisite conditional work law is a separate dynamical question. [Earlier cold-start passage deadline](honest-neighbor-clocks-before-a-native-cycle-pass.md)

## Isomorphic selector words

Take \(12\mid L,\ N=L^2,\ n=N/2\). Use the lexicographic raw half and clause half of the selector torus, the displayed trailing-cover ordering, and the original ordered physical ring. On six successive rows let the active column residues modulo three be given by the low-to-high bits of
\[
                         (6,6,7,7,7,7).
\]
Repeat in both directions to get \(h\), and put \(h'(r,c)=h(c,r)\). The raw pin and clause host at each source index always have the same label because \(L/2\) is divisible by six. The two horizontal and two vertical Margulis generators exchange under transposition, including inverse incidences, parallel edges and loop removal. Thus even the complete induced graphs of both labels are isomorphic. [Ordered native torus](the-typical-native-triple-on-the-ordered-selector-torus.md)

On the \(6\)-by-\(3\) quotient the sum of same-label incidence counts is 132, and every count is at least five out of eight. The full torus consequently has exactly \(N/3\) disagreement edges and each regular site faces a strict majority for its label. The \(O(L)\) sites with a removed loop can be excepted. There are at least \(4N-4L-8N/9\) edges induced by the active vertices. Peeling degree at most two leaves a three-core \(K\) with at most \(4|K|\) remaining edges after removing at most \(2(8N/9-|K|)\). Hence \(|K|\ge 2N/3-2L\). Both patterns have the same number of active raw pins and active clauses separately.

## Native clauses with selectors fixed

At either selector word sum the ternary spins and compare to the isolated private edges. Up to a common scale, the true mass of each Boolean word is between its isolated weight and \(1.01^N\) times that weight. This follows from the two uniform bounds on every contracted spacer, including the exceptional demand. Equality rows now contribute a common factor. Passive pins charge \(\lambda=(2559/2560)^a\) for a one. At an active clause that fails on the raw word, its two gate values each cost one failed body row. Its isolated gate sum is \(2\lambda\). At all other clauses the gate sum is in \([1,1+\lambda]\). Reward sums are independent of the raw word in the isolated measure. [Original bridge and work factors](interior-selector-marginal.md) · [Literal gate controls](../experiments/transposing_a_strict_selector_majority.py)

For \(h\), let \(P\) count passive pins carrying one and \(F\) count false active native clauses. Except at \(O(L)\) row seams, each inactive clause starts at a zero residue of a row with pattern \(011\). A false such clause implies either that the active clause one place later is false or that its final raw value, at the next passive pin, is one. Distinct inactive starts charge distinct following clauses and pins. Thus the full native loss satisfies \(f\le 2F+P+O(L)\). A nonpassing word costs at least \(\gamma n/5\) failed work rows for sufficiently large \(L\). A word with no work losses exists even at the seams by setting every raw bit to its pin label, every gate correctly and every reward to zero. Comparing all \(2^{2n+N}\) raw, gate and reward words to this one gives
\[
                \Pr_h(f\ge n/7000)\le 1.01^{2n}\,2^{4n}\lambda^{\gamma n/5}.
\]
The original strength condition gives \(\lambda^{\gamma/16}\le1/64\).

For \(h'\), one third of native rows have successive pin and clause labels \(001111\). In each full interior period choose the six raw positions numbered \(-1,0,1,2,3,4\) around its first zero. There are at least \(n/19\) disjoint such blocks for large \(L\). Condition on **any** raw exterior in the isolated, gate-summed measure. Local zero loss on the six pins and the eight incident active-or-passive clauses requires \(x_0=x_1=0\), \(x_{-1}=1\) because of its active clause, and \((x_2,x_3,x_4)\ne000\). The only additional constraints are positive clauses in \((x_3,x_4)\) from the right boundary. The left boundary already sees \(x_{-1}=1\). If \(00\) is an allowed pair, all pairs are allowed and three of the seven triples have \(x_2=0\). Otherwise \(x_2\) is free and the fraction is \(1/2\). The all-one triple is always available. Each zero-loss word weighs between one and \((1+\lambda)^8\) in the local normalization. Each of at most 64 other words weighs at most \(2\lambda(1+\lambda)^8\).

The conditional probability that the original clause at zero fails is consequently at least
\[
                \frac{3/7}{(1+128\lambda)(1+\lambda)^8}>\frac25 .
\]
This bound survives revealing just the preceding disjoint blocks. Let \(Y\) count failed tested clauses. The conditional moment of \(128^{-\mathbf 1_{\rm fail}}\) is at most \(3/5+2/(5\cdot128)\). Multiplication, then the complete bridge comparison, gives
\[
 \Pr_{h'}(f<n/7000)\le
 \left[1.01^2\,128^{1/7000}
     \bigl(3/5+2/(5\cdot128)\bigr)^{1/19}\right]^n < 2^{-n/200}.
\]
The good orientation's error has this rate as well.

## A stopped bound for unforced microscopic updates

Write \(\Pi\) for the full unconditioned Gibbs law and \(\Pi_h=\Pi(\,\cdot\mid\tau=h)\). Starting at \(\Pi_h\), every product of \(\Pi\)-invariant scan kernels is dominated as a measure by \(\Pi/\Pi(\tau=h)\). Changing \(s\) selectors at fixed work and colors changes the pointwise weight by a factor at most \(d^{bs}\), with \(d=342/341,\ b=a(8J+7)\). One site has at most eight equality incidences, its own work and reward rows, and possibly the probe. Each affected private edge changes its weight by at most \(d\). Syntactically tautological connector controls have constant truth.

Set \(\delta=2^{-20}/(1+b)^2\). The probability at any update of seeing the wrong native outcome for \(h\) and simultaneously at most \(\delta N\) selector differences is bounded by
\[
                  2^{-n/200}\exp\{N[H(\delta)+b\delta\log d]\}
                            \le 2^{-n/400}.
\]
Here \(H\) is binary entropy in nats, and \(H(\delta)\le\delta(1+\log(1/\delta))\) gives the last inequality. To obtain the first bound, overwrite just the selectors in each such state with \(h\), sum over the possible error supports, and use the clamped native estimate. The same proof uses \(h'\) and its opposite native event. A union bound handles every visited step through a polynomial horizon, including arbitrary inspection or reporting times. An initializer dominated by \(e^{o(n)}\Pi_h\) gives the same exponential conclusion. Both clamped initializers are constructible at fixed strengths by exact finite-width transfer: pair each lexicographic raw host with its clause host, keep the two neighboring source sites on each side and the boundary colors on both ring runs, and sum the fixed-size host interiors. Enumeration of the constant wrap boundary closes both cycles. The equality rooms read only fixed selectors.

The checker verifies the transposition at 9,504 literal torus sites, 8,192 source loss inequalities, 2,048 gate-summed six-site assignments at two penalties and 1,664 coordinates of unforced invariant evolutions. The Chernoff comparison uses integer powers of rational numbers. [Reproducer](../experiments/transposing_a_strict_selector_majority.py)

    python3 -Bu experiments/transposing_a_strict_selector_majority.py
