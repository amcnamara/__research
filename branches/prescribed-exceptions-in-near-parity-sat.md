# A near-parity SAT source with prescribed exceptional patterns

For every fixed rational $`\alpha>0`$, SAT has a polynomial many-one reduction to proper ternary formulas organized into signed triples of clauses. On each triple the preferred literal parity is odd. If a satisfying assignment misses the parity, **all three literal bits must be zero**. Write $v(x)$ for the fraction of raw clauses violated and $e(x)$ for the fraction of triples missing parity. The reduction has the following simultaneous guarantees.

* For every word, on both sides, $`|v(x)-e(x)/4|\le\alpha`$.
* A YES is satisfiable, so every satisfying word has $`e(x)\le4\alpha`$.
* A NO has $`v(x)\ge1/8-\alpha`$ for every word, so $`e(x)\ge1/2-8\alpha`$.

These are promises on the particular reduction image. The uniform two-sided estimate does not hold on arbitrary optimal-gap inputs. The proof uses the low-order estimates in Håstad's perfect-completeness Max-Not-2 PCP. They hold on every assignment to its folded proof tables. The translation below makes their consequence for native parity decoding explicit and removes repeated sites while preserving slack. [Håstad, Theorem 4.3, Equation (3) and Lemmas 4.5–4.6](https://people.kth.se/~johanh/sicompnottwo.pdf)

## From the test to proper clauses

Use spin $-1$ for literal bit one. A Not-2 constraint on three signed literals rejects the three patterns of Hamming weight two. Print one raw clause forbidding each of them, so the parity errors have weight zero or two. Write $F,G,H$ for the three queried literal spins, $T=FGH$, and $L=F+G+H+FG+FH+GH$. Pointwise,
```math
 {\bf1}_{\mathrm{wt}=2}/3=(3-L+3T)/24,\qquad
 {\bf1}_{\mathrm{even}}=(1+T)/2 .
```
Consequently $`v-e/4=-\mathbb EL/24`$ for an arbitrary distribution on tests.

In Håstad's test, $F=f(x),G=g(y),H=g(z)$ with odd tables, the first from the left prover and the remaining two from the same right table. Each input is individually uniform, so all three unary averages vanish. In each test at noise parameter $`\delta`$ the absolute expectation of each of $FG,FH,GH$ is at most $`\delta`$ by the cited lemmas. Averaging the test scales gives $`|v-e/4|\le\delta'/8`$, where $`\delta'`$ is the largest noise parameter. The perfect-completeness theorem gives a word passing every block on YES, and bounds the accepted fraction on NO by $`5/8+\epsilon`$. Thus $`v\ge1/8-\epsilon/3`$ there. The proof on page 191 allows arbitrarily small $`\delta'\le(\epsilon/10)^2`$ and arbitrarily large extension parameter $`T_0`$ above its specified bound. This uses fixed constants independently of the size of the input.

Here is a detail about distinct sites. A left-table record is separate from all right-table records. The two right queries use the same physical site precisely if $y=z$ or $y=-z$ after folding. For each of the $M$ fibres of the label projection select one index $j$. With probability $`\delta/d`$ this position is reset to $`y_j=z_j=x_{\pi(j)}`$, where $d$ is the fibre size. Otherwise $`y_jz_j=-x_{\pi(j)}`$ is fair. These products at the selected indices are independent across fibres. Since $`\delta\le1/2`$, the probability of either coincidence together is at most $c=2(3/4)^M$. The extended game's left label includes $`T_0`$ extra right labels, so $M$ can be made arbitrarily large before printing the fixed test. One can discard coinciding queries and condition the remaining distribution. Every retained scope is proper. The deleted probability changes $v$ by at most $c/3$, since a block contributes either zero or $1/3$. It changes $v-e/4$ by at most $c/3$ since the pointwise contribution ranges from $-1/4$ to $1/12$. Perfect completeness is preserved.

For fixed parameters the finite test at a label-cover edge has constant size. Approximate its weights in total variation by an arbitrarily small rational constant at equal common denominator, using only outcomes in the support. The base game uses logarithmically many random bits and its polynomially many equiprobable seeds can be enumerated. Equivalently one can discretize each fixed-size conditional test before discarding collisions globally. Repeating blocks according to integer weights outputs an ordinary unweighted proper 3CNF. The ratio and soundness errors from this discretization and deletion can be made arbitrarily small while retaining the YES witness. Choosing them, $`\delta'`$ and $`\epsilon`$ with slack proves all three displayed promises.

## Choosing exceptions, and what the choice buys

Let $A$ be the unsigned block incidence over $`\mathbb F_2`$, and let $b$ adjust its right-hand side for negated literals and preferred odd parity. For a proposed set of exceptional blocks with indicator $h$, solve $Ax=b+h$. Add the three unary equations on every block with $`h_i=1`$ prescribing that its literals all be zero. This single linear system is consistent exactly when $h$ is the parity-error set of a satisfying word. All solutions of it are witnesses, and a uniform witness in its fibre is available by affine sampling. Inconsistent pins at a shared variable rule out a candidate immediately. The choice of the indicators is the original SAT operation on this family even though their exceptional local values are printed.

For approximate search suppose a uniform algorithm promises a fixed parity advantage $`\nu>0`$ on the YES instances of this construction with $`8\alpha<\nu`$. A word with $`e(x)\le1/2-\nu`$ has native loss at most $`1/8-\nu/4+\alpha<1/8-\alpha`$. Score the original word directly. Inverse-polynomial verified success in quantum polynomial time would put SAT in BQP, and give P=NP under the external premise P=BQP. This criterion permits a decoder to leave many parity errors. The slack must be chosen before the reduction; an advantage that shrinks below its NO bound does not decide the source.

There is an exact calibration for a selector that chooses one dictator label per table. Let $s$ be the probability that the left label is the projection of the right label on a random edge of the extended game. Before discretization and deletion, average over the noise scales and put $`r=\mathbb E\delta/d`$. For a consistent pair the product is $-1$ until the chosen right coordinate is reset, and a reset has product $+1$ with probability $1/2$. For an inconsistent pair the left sign is independent and fair. Thus the parity error rate of these proofs is exactly
```math
                          e=\tfrac12-\tfrac12(1-r)s .
```
Their native loss is $(1-s)(3-r)/24$. A consistent pair always passes. For an inconsistent pair only the $GH$ pair contributes to the low-order mean, and its mean equals $r$. These identities locate the difficulty of a method that just chooses labels in the agreement of the original projection game. General native words may correspond to arbitrary folded functions.

## A stop test outside the structured source

On every unordered triple of $n$ sites print sixteen forbidden corners, with two copies of $+++$, three copies of each corner having one minus, and five copies of $---$. The unsigned word of all plus signs has parity error exactly $1/8$ and raw loss exactly $1/8$. No word has smaller parity error, since each triple's parity pays either $2/16$ or $14/16$. Yet the formula can be a gap-NO arbitrarily close to random soundness. For the spin mean $p$ of any word, drawing sites independently with replacement gives mean raw loss
```math
            \tfrac18\bigl(1+\tfrac34p^2(1-p)\bigr)\ \ge\ 1/8 .
```
Here the corner distribution has mean zero in each coordinate, pair means $1/4$, and triple mean $-3/4$. Conditioning the three drawn indices to be distinct changes the expected loss by at most $3/n$. Symmetry of the corner counts in their positions gives exactly the printed loss under this conditioning. Thus no worst-case conversion for arbitrary gap formulas can pass the raw threshold solely from a word of parity error $1/8$. This explains why the PCP's two-sided estimate changes the acceptable decoder guarantee.

The [finite control](../experiments/prescribed_clause_exceptions.py) enumerates folded proofs on a small test with two-element projection fibres, checks the collision and dictator calculations, and compares affine lifting with exhaustive witnesses. It also checks the stop family by exact Hamming-weight counts.
