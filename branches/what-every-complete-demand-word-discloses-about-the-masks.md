# What every complete demand word discloses about the masks

Even given an unmasked system, all multipliers, a feasible marker and the entire logical solution, outputting **any complete satisfying Boolean word** takes $`\Theta(N^2)`$ signed clause reads in the worst case at error at most one third. This holds classically and coherently for the [independently masked rows](hiding-a-private-demand-symbol-from-sparse-reads-of-a-row.md) at `a30a794a6`. The hidden input can vary just the masks of one fixed satisfiable body. Every mask preserves the given logical solution. No private draw is supplied as preprocessing.

The output requirement matters. The enlarged families for [decision](hiding-a-private-demand-symbol-from-sparse-reads-of-a-row.md) and [one forced answer](one-forced-demand-answer-under-a-private-exchange.md) at `36e057dd` have query cost $`\Theta(DN)=\Theta(N^2/\log N)`$ with unrestricted computation. On our fixed body the promised logical answer costs zero reads. The full output price comes from the SAT encoding.

## Reading the signs from a word

Keep the public numbering and ordered signed-clause XOR oracle of the [fixed-width print](one-private-demand-block-behind-a-numbered-clause.md) `d7aee9e0`. A coherent call can address a superposition of indices. In range it XORs the three signed names into the response. Out of range it returns zero. All secret-independent gates are free for this comparison.

In each packet, each source literal $b$ has a pair of color groups $X,Y$ with exactly one selected color apiece. This follows from the local clauses and the fixed false header bit. In particular the quinary prefixes implement the same exact-one test. At each color $i$ the signed rows include

```math
 (b\lor\neg X_i\lor Y_i),\qquad
 (\neg b\lor\neg X_i\lor Y_{i-1}).
```

If $x,y$ are the selected colors then $`x-y=b\bmod q`$, with the truth value of the signed literal on the right. This holds for every legal flow. Read the two groups at the final, positive constant of each 135-site copy. Since that constant is false, equality of the colors means a positive copy and inequality means a negative one. Of the $`\ell=q-1`$ or $`\ell=q`$ copies only the first $`q-1`$ need inspection. The positive ones are a prefix of size $`p\le q-1`$, and the coefficient is $`2p-\ell\bmod q`$. This includes the short zero slot with both signs and the long zero slot with no positive copy.

Both groups have public addresses. For column $j$ and copy $a$ starting at zero, divide $`q+135(j\ell+a)+134`$ by 40. The quotient specifies the packet. Add $q$ to the remainder for incoming links except at packet zero. The resulting source position gives both groups in the constant-size template. The [decoder](../experiments/reading_the_mask_from_a_complete_demand_word.py) consumes only private word bits at these addresses. Neither alternative bank injections nor a different permitted logical answer can conceal the coefficient.

## Independent input dimension and the two read bounds

Use the notation and ordered public basis of the [anchor construction](hiding-a-private-demand-symbol-from-sparse-reads-of-a-row.md#more-public-interpolation-data).

```math
\begin{aligned}
 D&=256d,\quad N=Dm,\quad s=99m/100,\quad K\lt D/100,\quad 0\le r\lt s,\\[0pt]
 J&=K+1+d,\quad H=D-d-J-1,\quad L=ds+s-r,\\[0pt]
 k&=HsL,\qquad P=HsJm.
\end{aligned}
```

There are $Hs$ private residual rows. To each, add an arbitrary combination of the $L$ public independent zero-right-side rows supported on the $J$ anchors. Thus $`k=\Theta(N^2)`$ trits are independent and recoverable by subtracting the public baseline on those anchors. For each row, use the same $L$ independent columns of the generator matrix to invert the combination. This needs **no distance hypothesis** on the anchors. In particular every complete word is valid for at most one mask vector. Conversely two signed clause reads per chosen column at three recover that coefficient using the same final constant. After $2k$ reads, invert, form every printed coefficient, then apply the original polynomial-time bank, link and packet completion to the supplied solution. This gives a complete answer including all private names.

Each legal clause query has at most two responses, since only one sign can vary. A depth $T$ deterministic tree succeeds on at most $`2^T`$ masks. Average over uniform trits and then the coins. The resulting classical bound is $`2^T/3^k`$. This is a counting distribution, independent of any implementation of the finite sampler.

For coherent reads we use only the necessity argument from [quantum row queries](quantum-row-queries-for-switched-source-words.md). Every matrix element of the query is constant or a function of one affine ternary form of the mask vector $z$. There are at most $P$ variable coefficient positions, however often the bits recur. For a linear part $a$ the corresponding functions are spanned by the three characters with frequencies $`0,a,-a`$ over the ternary vector space. Offsets only change constant coefficients in these expansions.

Purify the computation, including stopping decisions with idle zero queries. Gates independent of $z$ take linear combinations of amplitudes. A query adds one of these frequencies. Repeated uses of one coefficient reduce to a single ternary weight. Thus all final amplitudes lie in a common span of at most $M$ characters, with

```math
 M\le\sum_{j=0}^{\min(T,P)}\binom{P}{j}2^j
 \le 64^T(33/32)^P
 \le 2^k\qquad (8T\le k).
```

For the second bound substitute $`1/64`$ in the weight enumerator. For the last use $`(33/32)^{16}\lt 2`$ and $`P\le4k`$, since $`J\lt3.56d+1`$, $`L\gt0.99dm`$ and $`d\ge66`$.

For any final basis amplitude $f$ including unobserved registers, orthogonality and Cauchy–Schwarz give $`|f(z)|^2\le M\,\mathbb E|f|^2`$. Its output word can succeed at only one $z$. Summing over the basis, the average success is at most $`M/3^k\le(2/3)^k`$. This proves the worst-case lower bound. The same argument applies on one side of a satisfiable [paired body](one-forced-demand-answer-under-a-private-exchange.md#a-single-unit-and-a-single-print) with its changed $K,r$, because the only subtraction there is between public rows. It says nothing about unrestricted time for deciding SAT or producing an approximate word.

## The one-coefficient experiment

Take the identity matrices of size three and add $z$ times the second ternary row to the third. The neutral right sides are $`(1,0,0)`$ and $`(0,1,1)`$ at three and five. The first row of each gets $`5+\beta`$. At $`\beta=1`$, the same logical word $`(1,6,6)`$ works for all three inputs. At $`\beta=0`$, the first coordinate would vanish at both primes.

With short copies all nonconstant answers test either $`z=1`$ or $`z=2`$, up to known relabeling. The best worst-case one-read classical probability is $`2/3`$. The tree bound is attained by testing a uniformly chosen one of these trits, reporting it on a hit, and otherwise choosing zero with probability $`2/3`$ or the remaining trit.

In the ideal quantum query model the optimum is $`25/27`$. This is the three-item one-step [Grover calculation](https://arxiv.org/abs/quant-ph/9711070v2), with a specific check that the actual two binary tests and all ancillary options implement precisely the required states for discrimination. In the XOR answer character basis there are three orthogonal branches after removing known phases. The first is constant. The others change sign on a hit of the first and second test respectively. Collect each branch's fixed vector into a single unit direction with its norm on the diagonal of $B$, so $`\mathrm{tr}(B^2)=1`$. Branches of zero norm can be padded freely. Negate and swap the two test branches and remove a global minus sign on input zero. With $J_3$ the matrix of ones the three states are now the columns of $BS$, where

```math
 S=J_3-2I,\qquad U=2J_3/3-I,\qquad A=US=2I-J_3/3.
```

The short print has the two positive-constant probes at zero-based addresses 274936 and 290866. Query their sign bits in phase along with an idle branch, with equal weights, then measure after the orthogonal $U$. Squared entries give diagonal $`25/27`$ and off-diagonal $`1/27`$. Extend the guessed coefficient deterministically.

For the upper bound, $A$ is positive definite and $`S A^{-1} S=A`$. Each column $v$ of $S$ thus satisfies $`vv^*\preceq(5/3)A`$ by Cauchy–Schwarz. The three density matrices are bounded above by $`(5/3)BAB`$. The average success of any measurement is at most its trace divided by three, namely $`25/27`$. Since outputs decode the trit, the bound applies unchanged to any complete-word algorithm.

## Verification

[Physical and scaled replay](../experiments/check_distinct_full_words_under_hidden_demand_masks.py) at `a656938fe` enumerated all 128 and 131,072 local assignments at one port of each prime. Exactly six and ten satisfy. Each of three short words of 505,127 bits passed 5,533,042 clauses. One long word of 620,672 bits passed 6,558,742. Each gave back all 18 coefficients including zeros. The one-read calculation checks the signed probes and positive semidefinite bounds by integer arithmetic. Separate scaled checks reconstructed 260 independent rows of nine mask trits each from 4,680 actual clause calls. The scaled case did not enumerate the full print.

[DemandMaskReadout](../lean/DemandMaskReadout.lean) at `0a836ba3c` proves the two-color implication, extraction from two ternary copies, uniqueness given injectivity and valid sign tests, and the final power bound given the generating-function estimate. Lean 4.19 at trust zero reports only `propext` and `Quot.sound`. The print correspondence, Fourier support and measurement arguments above are mathematical proofs.

```sh
python3 -B experiments/check_distinct_full_words_under_hidden_demand_masks.py
lean --trust=0 -DwarningAsError=true lean/DemandMaskReadout.lean
```
