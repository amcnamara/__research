# Two maximally entangled questions on a reversible clock

December 15, 2026. Family 885. Working proof for `reading-perfect-quantum-play-from-a-succinct-permutation`.

## A decision and a forced response

Let $N$ be a power of two, $N\ge 2$. Use a public reversible permutation $P$ of the $N$ names with no fixed points. A referee chooses one of

```math
 |I\rangle=\frac{1}{\sqrt N}\sum_j|j,j\rangle,\qquad
 |P\rangle=\frac{1}{\sqrt N}\sum_j|Pj,j\rangle
```

with equal probabilities. Alice and Bob receive their respective halves. They may have arbitrary finite prior entanglement and cannot communicate. They return one sign each. The correct products are $+1$ and $-1$, respectively. Use [Regev and Vidick, pp. 14–15](https://arxiv.org/pdf/1207.4939#page=14) for the game convention. The bias is twice the success probability minus one.

1. The best bias is one exactly when all cycles have even length. Local signs with **no shared resource** then suffice. Any odd cycle forces bias at most $`1-1/(4N^3)`$ even in the limit. With circuits for the permutation and inverse, deciding bias one is PSPACE-complete. The same holds for the restricted promise of exactly two cycles.
2. Even when promised **one cycle**, so a perfect answer is guaranteed, a fixed experiment on the players can ask a PSPACE-complete question. Every strategy of bias at least $`1-1/(64N^3)`$ reveals the truth value of a supplied quantified Boolean formula with a constant gap. The two extra probe states are efficiently preparable, independent of the formula at a given size. The experiment only needs binary outcomes. The same strategy must act on the probe. Its implementation receives no extra information identifying the trial.
3. Changing four Fourier modes can erase the signal at bias loss $`O(N^{-3})`$. On the hard family a single public clock bit even gives bias $1-2/N$ without evaluating the formula. This excludes an inference of the same forced response at inverse-polynomial slack in the circuit size.

The [explicit rational endpoint test](deciding-perfect-quantum-play-and-finite-attainment.md) charges the full table. The present questions come from short gates, and the two states are orthogonal with identical local marginals. [Eppstein, Theorem 4.3](https://arxiv.org/pdf/2112.11607#page=17) characterizes the power of iterating efficient bijections. We use the [indexed clean clock](one-fixed-matching-proof-on-succinct-reversible-orbits.md#a-clock-whose-clean-orbit-tests-quantified-truth) and the [midpoint idea](a-forced-physical-hall-bit-on-guaranteed-satisfiable-succinct-orbits.md) directly. Here every name, including dirty scratch, must lie on the same cycle for the forced response. [Metger and Yuen, pp. 8–9](https://arxiv.org/pdf/2301.07730#page=8) consider computing successful prover strategies for interactive protocols. Our test uses two separated players and only two questions.

## A weighted bound

More generally use a unitary $P$ of trace zero with eigenvalues $`\lambda_i`$. Use its eigenbasis on Alice's question and the conjugate basis on Bob's. The states have matched basis coefficients $1/\sqrt N$ and $`\lambda_i/\sqrt N`$. Write $A,B$ for the two Hermitian contractions, with work included. Purify any prior locally on one side of the shared state and take Schmidt coefficients $`\sqrt{p_a}`$ in matched work bases. Restriction to their supports leaves contractions. Compress $A\otimes B$ against the prior on both sides to get a contraction $C$ on the question spaces. Set

```math
 M_{ij}=\langle i,\bar i|C|j,\bar j\rangle
 =\sum_{a,b}\sqrt{p_a p_b}\ A_{ia,jb}B_{ia,jb},
 \qquad
 N\beta=\sum_{i,j}\Re\left(\frac{1-\bar\lambda_i\lambda_j}{2}M_{ij}\right).
 \qquad (1)
```

Set $`c_{ij}=|1-\bar\lambda_i\lambda_j|/2`$. Given positive numbers $`t_i`$ satisfying $`t_i t_j\ge c_{ij}^2`$, one has

```math
 N\beta\le \sum_i t_i. \qquad (2)
```

Indeed put $`w_{ia,jb}=(|A_{ia,jb}|^2+|B_{ia,jb}|^2)/2`$. Its full row and column sums are at most one. Each summand in (1) is at most

```math
 w_{ia,jb}\,c_{ij}\sqrt{p_a p_b}
 \le w_{ia,jb}\,(t_i p_a+t_j p_b)/2.
```

This is the [weighted assignment argument](rank-exchange-as-two-referee-rays-merge.md#the-assignment-with-an-arbitrary-discarded-pair), here with a common prior on the two sides of the expectation. One may fill the two deficits in $w$ by the outer product of the missing row and column sums divided by their common total if positive.

**Correction to the first test.** A separate unit bound on absolute row sums of $M$ is false. The independent reviewer supplied local swaps at both sites with two Schmidt probabilities $4/5,1/5$. This gives $`M_{ij}=\sqrt{p_i p_j}`$ with first row sum $6/5$. What holds, by the same argument with all costs one, is

```math
 \sum_{i,j}|M_{ij}|\le N,\qquad |M_{ij}|\le 1. \qquad (3)
```

The second assertion follows from contractivity. This distinction matters for arbitrary priors.

## Exact endpoint and the single cycle

With all cycles even take diagonal observables whose signs alternate around each cycle, using the same sign at both sites. For an odd cycle somewhere, the multiplicity of $1$ exceeds that of $-1$ by the number of odd cycles. Choose $`\eta=1/(2N^2)`$, prices $1-\eta$ at $1$, $1/(1-\eta)$ at $-1$ and one elsewhere. A root of unity of order at most $N$ other than $-1$ is separated from $-1$ by angle at least $\pi/N$. Thus its squared half-chord to $1$ is at most $`1-\sin^2(\pi/(2N))\le 1-1/N^2`$. All price products suffice. The drop from $N$ in (2) is at least $`\eta-N\eta^2/(1-\eta)\ge\eta/2`$, proving the bound. An explicit traversal suffices for membership in PSPACE, using counters and the current name. One can check the two given circuits are inverses and have no fixed points by the same enumeration.

On a single cycle the spectrum is simple with exactly $N$ ordered antipodal pairs. Let $u$ be the uniform unit vector and $v$ the real alternating unit vector in the name basis. They have eigenvalues $1,-1$. Put $`x=\Re\langle v,v|C|u,u\rangle`$. All coefficients away from the antipodal pairs have magnitude at most $1-g$, where $`g=1-\cos(\pi/N)\ge 2/N^2`$. On each antipodal pair the coefficient is one. By (3), if $s$ is the sum of the real parts of those $N$ entries then

```math
 N\beta\le s+(1-g)(N-s),\qquad s\le N-1+x.
```

Consequently

```math
 \left\|C|u,u\rangle-|v,v\rangle\right\|^2
 \le 2(1-x)\le N^3(1-\beta). \qquad (4)
```

Neither the individual Schmidt probabilities nor the local work dimensions enter this estimate.

## Putting every work state on the same cycle

Start with a quantified Boolean formula in prenex conjunctive form with $d\ge 1$ variables and truth $`q\in\{0,1\}`$. This input is PSPACE-complete by quantified Boolean truth, placing the auxiliary variables for a circuit's clauses existentially at the end if necessary. Use the [indexed gate construction and its clean-lap proof](one-fixed-matching-proof-on-succinct-reversible-orbits.md). Write $`H=W=2^{2d+1}`$. The $H$ ticks apply an invertible map $F$ on $W$ work labels. It XORs the answer into the low work bit and clears the work scratch when that scratch starts zero. In particular $`F^{-1}(0)=q`$ as an integer label. No assertion is needed about dirty scratch under $F$ alone.

Take $T=4H$ ticks per lap. Names are pairs $(j,w)$ of a tick and work value, $N=TW$. For the first $H$ ticks apply the indexed gates, for the next $H$ undo them in reverse order, then idle. As the clock wraps to zero, advance to the next work name in the cyclic order

```math
 0,2,\ldots,W-2,\ 1,3,\ldots,W-1.
```

The work map before that advance is the identity **everywhere**. Thus the successor traverses a single cycle of size $N$. Call the lap with initial work $w$ lap $w$. The vertex $t=(H,0)$ occurs on lap $q$. Both the successor and its inverse need only one indexed gate or one advance or its inverse. They have polynomial-size Boolean circuits, uniformly constructible. One can implement the in-place permutation coherently by computing into a clean second register, swapping, then clearing the old input by the inverse.

**Move one vertex.** Remove $(0,0)$ and place it just after $t$, changing three arrows. Comparing names with the moved vertex, its former neighbours, $t$ and its former successor suffices for both circuit directions. Write $P$ for the resulting single cycle. No visit to the unknown lap is needed to build these gates.

For the decision reduction let $a=(2H+1,0)$ and $b=(2H,1)$. Before the move, forward distance from $a$ to $b$ was $N/2-1$. The deleted occurrence is outside this interval. The insertion is inside exactly for $q=1$. Swap the outgoing arrows at $a,b$ to cut the cycle. The new cycle lengths are the distance $N/2-1+q$ and its complement to $N$. Both are greater than one. We get two even cycles for true and two odd cycles for false.

## Reading the answer from play that is always possible

Use the single cycle $P$ without cutting. On the idle ticks $2H\le j\lt4H$, the alternating sign of a vertex $(j,w)$ is, up to a common sign,

```math
  (-1)^j (-1)^{q(w\bmod 2)}.
```

Indeed before the move all lap lengths were even. After removing the initial name the parity flips until the insertion. For $q=0$ every idle part comes after that insertion. For $q=1$ all even work labels are on the earlier side, and all odd work labels on the later side.

For $i=0,1$ let $`z_i`$ have entries $`\sqrt{2/N}(-1)^{j+i(w\bmod 2)}`$ on the idle ticks and zero elsewhere. These two vectors are orthonormal and perpendicular to $u$. Prepare either of the two **joint** states

```math
 |\xi_{i,\pm}\rangle=(|u,u\rangle\pm|z_i,z_i\rangle)/\sqrt2 .
```

They are entangled. Each vector in the product terms has a short preparation by Hadamards and signs. For example, the least clock bit in the Hadamard basis distinguishes the two terms, allowing erasure of the branch bit. Only $i=1$ is needed. Write $`b_{i,\pm}`$ for the average product of the signs returned on these inputs. By (4),

```math
 b_{i,+}-b_{i,-}
 =2\Re\langle z_i,z_i|C|u,u\rangle,\qquad
 \left|b_{i,+}-b_{i,-}-[q=i]\right|
 \le 2\sqrt{N^3(1-\beta)}.
```

The center is $`2|\langle z_i|v\rangle|^2=[q=i]`$. At the stated loss the two ranges have a gap of at least $1/2$. A constant number of independent runs of the same strategy with fresh resources estimates the difference to within $1/8$ with bounded error.

Formally, on a single-cycle circuit of dimension $`N=2^{2m+2}`$ use $`W=2^m`$ and the same idle half. Ask whether the difference at $i=1$ of **perfect** play is at least $3/4$ or at most $1/4$, under that promise. By traversal, the signed sum on the idle ticks can be computed exactly in polynomial space. Its square and the size give the difference, independently of the strategy. The hard instances above have $m=2d+1$. This proves promise hardness and membership. The construction also gives a total PSPACE-complete threshold language by rejecting malformed or non-single-cycle inputs and comparing the exact difference with $1/2$.

### What obtaining a strategy would mean

The following statements are equivalent.

* $\mathsf{BQP}=\mathsf{PSPACE}$.
* Given a single-cycle reversible circuit on an even power-of-two domain, a uniform polynomial-time quantum procedure implements a strategy with bias loss at most $`1/(64N^3)`$. Include preparation of its shared resources. The local answer circuits have no communication and must act on arbitrary incoming quantum states.

For necessity run the probe on the hard family. This solves quantified truth in BQP, and BQP is contained in PSPACE. For sufficiency the alternating bit of any name relative to name zero is computable in polynomial space. Under the premise use a bounded-error quantum evaluation of this bit at each site after measuring the name. Amplify to failure probability at most $`1/(256N^3)`$ per site by polynomially many repetitions. The union bound gives the claimed bias. The same proof works if the constructor must handle only the displayed family from formulas.

Under the project's **external** premise $P=BQP$, such an efficient implementation would therefore imply $P=NP$ via $P=\mathsf{PSPACE}$. There is no construction of that efficiency from the external premise here. An existence test, a compact mathematical definition of the signs and a circuit implementing the signs are different resources.

## How a small loss can erase the signal

Use Fourier vectors $`f_k`$ on the cycle, with entries $`N^{-1/2}\exp(2\pi\mathrm i k l/N)`$ at position $l$, ordered starting with the moved name. Let $h=N/2$. The perfect involution on these vectors swaps each $k$ with $k+h$ modulo $N$. Instead pair $0$ with $h+2$ and $2$ with $h$, leaving all other pairs alone. Let $A$ implement these swaps and $B=\bar A$ in the name basis. The identity question still has correlation one. The four changed contributions to the permutation correlation are $-\cos(4\pi/N)$ in real part, before division by $N$. The bias loss is

```math
 \frac{2}{N}\left(1-\cos\frac{4\pi}{N}\right).
```

Now $`C|u,u\rangle=f_{h+2}\otimes\bar f_{h+2}`$. This has zero overlap with **both** probe products. In the idle part the positions of successive laps differ by $T$ within either parity class of work labels. Relative to $v$, the extra phase advances by $4\pi/W$ per such lap, summing to zero over $W/2$ occurrences since $W\ge8$. Thus $`N^{-3}`$ is the threshold order for forcing this signal. This erasing strategy uses the true ordering and has no efficiency guarantee.

There is also an efficient alternative. Both players return $`(-1)^j`$ on measuring the name. The deletion makes one successor pair equal in sign. Splitting the old arrow at the insertion makes one more such pair. Every other arrow still reverses sign. Thus the bias is $1-2/N$, and the same probe reports the false case for both truths. For any fixed inverse-polynomial target slack on the displayed clocks one can traverse the finitely many small sizes directly and use this alternative thereafter. This concerns the constructed family.

## Checks

[Python](../experiments/reading_a_quantified_bit_from_two_permutation_questions.py) checks all 15,108 derangements in dimensions 2, 4, 6 and 8, including 11,260 perfect cases. It tests 160 actual priors and observable pairs, including complex entries, against a direct physical state calculation. It reproduces the failed row bound. On 84 quantified clocks through size 65,536, the independent truth recursion gives 70 false and 14 true. The program checks every name in the successor and inverse before surgery, the distances and both cycle lengths, and the two readouts against the full alternating vector after surgery. At size 256 the physical correlations from the four changed modes give bias 0.999990589502 on either truth, with both differences zero to numerical tolerance. The replay expands the small tables. The complexity reduction only supplies local gates.

[Lean 4.19](../lean/TwoPermutationQuestions.lean) checks the scalar price bound, summation, antipodal deficit, accuracy and interference inequalities at trust zero with the standard axioms. The spectral argument, reduction and scope statements are by hand. This gives no unconditional class conclusion.
