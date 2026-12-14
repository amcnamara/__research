# Reading a public pair from an unanchored active chain

**The scalar test can start with a score on the final binary position.** No incident point or contributing slot has to be known. A padding of the auxiliary selector polynomial makes every coefficient visible in a nonempty sum of slot evaluations. This matters even for one genuine solution. In the native order, sixteen slots can collectively hide a superlogarithmic number of coefficients at a positive constant score gap.

For a concrete public source, [group-labelled perfect matching](#an-input-only-score-before-the-monomial-table) gives a score before the [surviving monomial table](how-many-public-monomials-survive-before-the-first-verified-pair.md) can be constructed. The same projection supplies a cheaper direct search. The comparison changes coverage relative to that table, with no improvement to known general matching complexity. Obtaining a suitable score for every satisfiable public formula remains open.

## Which active law

Let $v$ be a nonzero genuine binary selector of length $L$, or the normalized variable vector $(1,x)$ of a satisfying assignment that can be extended publicly. Put $d=20$, $m=649$, $M=1024$, $K=ML$ and $D=K-1$. Use the auxiliary encoding

```math
       e_j=M(j+1)-1,\qquad P(X)=\sum_{j\lt L} v_j X^{e_j}
         =X^{M-1}P_v(X^M).
```

The final printed verifier and the public shift retain their original polynomial and parameters. All predictions here concern the same solution on a polynomial-size auxiliary field of order $q$, a power of four with $`q\ge64\max(K,m)`$. Each address consists of independent uniform pairs of origin and direction in $`\mathbb F_q^{39}`$ and a uniform final argument $`\xi`$ and form $h$. The $m$ ordered line parameters $`c_s`$ are distinct. Use all directions and masks, including zero.

For each of the first nineteen modes, slot $s$ has bit

```math
   R_{i,s}=(h_i+c_s k_i)\cdot P(a_i+c_s b_i),
```

where the dot is the coordinate pairing over the binary field. For the last mode let $`R_{d,s}=h\cdot(\xi^s P(z+c_s b_d))`$. The chain bit is

```math
                C=\bigoplus_{s=0}^{m-1}\prod_{i=1}^d R_{i,s}.
```

A chain is chosen uniformly from **all addresses with $`C=1`$**. On a line with field polynomial $Y$ this weights the line by the number of arguments where $Y$ is nonzero. By contrast, [an active-slot sample](distinguishing-a-line-through-a-live-public-selector-point.md) weights the line by its number of nonzero field points. Neither distribution is supplied to the reader.

Here are [literal checks](../experiments/slot_cancellation_on_unanchored_public_binary_chains.py) at `1b0972bc` with $q=4$, two modes, four slots, the native polynomial for the selector 1010 and score the first scalar bit of the known flip 1100 at slot zero. The mixture also includes powers of 0110 and 1001. The fourth column counts cancellations at nonzero hash arguments on lines with at least two nonzero slots.

| Source | Active addresses out of 65,536 | Lines meeting support out of 4,096 | Cancellations | Ordinary mean | Active-slot mean | Active-chain mean |
|---|---:|---:|---:|---:|---:|---:|
| One power | 16,992 | 2,934 | 1,458 | $3/8$ | $43/96$ | $80/177$ |
| Three powers | 17,680 | 3,092 | 1,716 | $3/8$ | $73/160$ | $511/1105$ |

The final zero form has probability $1/q$ on ordinary addresses and zero on active chains. This public advantage alone is below the threshold proved next.

## A quantitative transfer for a genuine solution

Let $`\phi\in[0,1]`$ be a rational score computed from the formula and the address, in polynomial time on both outcomes. Suppose the absolute difference between its active-chain and ordinary means is at least $g$. Let $b=63/128$ and set

```math
 \omega_0=\frac{m b^{19}(63/64)^2}{2(1+(m-1)2^{-19})}>0.000444,
 \qquad
 \rho=\frac{2\omega_0 g}{d}-\frac{2+\sum_{j\lt L} e_j}{q}.
```

If $`\rho>0`$ and $`q\rho^2\ge16K`$, a polynomial-time deterministic procedure finds an assignment and a pair accepted by both field calls. As in the active-point comparison the guarantee must hold at the selected field. For a randomized public table with expected absolute gap at least $`\gamma`$, a fixed run attains $`g=\gamma/2`$ with probability at least $`\gamma/(2-\gamma)`$. Generate its scores once, keeping all shared coins fixed. The clock on failure is the same polynomial. This includes a predictor with a gap in its expected score on each input, by averaging over its coins.

Indeed put $`\omega=\Pr(C=1)`$. Each slot survives the first nineteen tests with probability $p$ between $`b^{19}`$ and $`2^{-19}`$ by root counting and mask balance. Different slots are pairwise independent at that stage, since two distinct slot points determine origin and direction. By the second moment the chance of a survivor is at least $mp/(1+(m-1)p)$. For a first surviving slot the last argument is independent uniform, so its coefficient is nonzero with probability at least $63/64$. Then the hash polynomial is nonzero at a uniform argument with probability at least $63/64$. The final form gives one half the time. This proves $`\omega\ge\omega_0`$.

Center the score as $`\psi=\phi-\mathbb E\phi`$. Then

```math
     |\mathbb E[\psi(-1)^C]|\ge 2\omega_0 g .
```

Replace the twenty entire slot rows successively by independent fair bits, leaving the original address and score unchanged. The final expectation is zero. At the step of largest absolute change, freeze the other rows and their inputs. Let $T$ be the slots where all other rows are one. An empty set makes no change. For nonempty $T$ the fresh parity has mean zero, so the contribution is the correlation with the old parity on $T$. This is a proof by averaging. The program never requests $T$.

For the changed mode write the evaluation origin as $`\alpha b'`$ with slope $b'$. Discard $b'=0$. On the rest $`\alpha`$ is independent uniform. In the last mode discard $`\xi=0`$ too. At fixed $`\alpha`$ and form slope in a front mode, or fixed $`\alpha,\xi`$ in the last mode, the old parity as a function of the free form origin $h'$ is a row-dependent phase plus $`h'\cdot G(b')`$, where

```math
 G(X)=\sum_{j\lt L} v_j A_j X^{e_j},\qquad
 A_j=\sum_{s\in T} w_s(\alpha+c_s)^{e_j},\qquad
 w_s=\begin{cases}1&\text{in a front mode},\\[0pt]
                        \xi^s&\text{in the last mode}.\end{cases}
```

Each $`A_j`$ is a nonzero polynomial in $`\alpha`$. The low ten bits of $`e_j`$ are all one. Expanding by binary powers in characteristic two, the coefficient at power $`e_j-t`$ is $`\sum_{s\in T}w_s c_s^t`$ for every $`0\le t\lt m`$. The first $`|T|`$ such moments cannot all vanish by the Vandermonde determinant. The union of bad ratios has fraction at most $`\sum_j e_j/q`$.

The discarded terms cost at most $`(2+\sum_j e_j)/q`$ since $`|\psi|\le1`$. Averaging the remaining terms and taking absolute values separately in each slope row gives one choice with

```math
  q^{-1}\sum_{b'} |q^{-1}\sum_{h'}\psi(b',h')(-1)^{h'\cdot G(b')}|
      \ge \rho .
```

The slope-zero term is allowed back because the unsigned score is nonnegative. Crucially the binary message is exactly the **support** of $G$ on the specified coefficients. No search through $2^m$ subsets or guesses of their multipliers is needed.

### Scalar decoding and the clock

The [reader](../experiments/recovering_nonzero_coefficients_from_unanchored_binary_scores.py) at `60ec18b3` scans $`d q^{4d-2}`$ such matrices, including every fixing of the other inputs. It uses the [weighted interpolation argument](verifying-a-public-pair-without-a-supplied-lift.md#a-single-scalar-prediction-suffices) at `3743784e`, now keeping arbitrary field coefficients through root finding. The established comparisons are [Guruswami and Sudan, November 2000, Theorem 7](https://people.seas.harvard.edu/~madhusudan/papers/2000/concat-full.pdf#page=13) and [Koetter and Vardy, November 2003, Theorem 3](https://www.site.uottawa.ca/~zhcheng/RS_soft_decision.pdf#page=5). The separate [centered scalar comparison](../experiments/centered_rational_line_scores_for_a_public_pair.py) at `05a97f4c` sharpens the constants for its own normalization.

For completeness let $c(a,y)$ be the absolute inner Walsh coefficient in the last display, using argument $y$ in place of $G(a)$. Parseval gives $`\sum c^2\le q`$. At $`S=\lceil8/\rho\rceil`$ use multiplicities $`\max(0,\lfloor S c\rfloor-1)`$. There are at most $qS^2/2$ interpolation conditions. A degree bound $`\lceil qS\rho/2\rceil`$ in weights $(1,K-1)$ gives more than this many monomials by the triangular count. The true score is at least $`q(S\rho-2)`$, strictly larger than the degree. Thus substitution of $G$ annihilates the nonzero interpolant. The archived coefficient recursion and rechecking are polynomial on every table. Each list has at most $`1/(\rho^2-(K-1)/q)`$ candidates by the [graph-indicator bound](distinguishing-a-line-through-a-live-public-selector-point.md#reducing-the-score-to-a-scalar-prediction). Validate each returned support on all original equations. At $q=256$, $K=4$, $`\rho=1/2`$, the two-slot front and last-mode checks both recover support $(1,1)$ from nonbinary coefficients. They use the exact-character shortcut. The complete growing scan is a complexity bound.

## Why the native exponents and mixtures matter

The native control uses $`P_v=\sum v_jX^j`$ and the actual ordered parameters $`0,\ldots,648`$ in binary order. Here $q$ can grow polynomially faster than $L$. Use normalized labels of length $L=2^a$ with constant bit one and high exponent 1023 fixed to one. All exponents of binary weight greater than two other than 1023 are fixed zero. The remaining variable bits are arbitrary.

Score the parity of the first scalar bits on slots $`0,\ldots,15`$. The contribution of any exponent of binary weight at most two vanishes. Those slots form a four-dimensional binary cube. Each Frobenius power of the evaluation argument is affine in its four bits. A product of two such powers, paired with the affine mask, has degree at most three, so its sum on the cube vanishes. The public score therefore depends on just the known high exponent. At $L=1024$, $q=4096$ the script checks all 56 low-weight positions on 32 lines. The high coefficient contributes on 14.

Nevertheless this gives a positive constant limiting active-chain gap. For a fixed front axis the $m$ bits are jointly uniform up to an event of probability at most $(2^m-1)D'/q$, with $D'=L-1$. Indeed any nonempty subset sum of the evaluated symbols is a nonzero polynomial in the origin and slope of degree at most $D'$. Its homogeneous part at degree 1023 is nonzero by the same Vandermonde test. Bound its zero probability by the two-variable polynomial zero bound and take the union. Whenever all the symbols are binary independent, the uniform form origin yields independent fair bits for every fixed mask slope. The exceptional fraction tends to zero for fixed $m$ and $q/L$ tending to infinity. Once the front slots are known, the nonempty-survivor event agrees with a nonzero final value up to probability $(D'+m-1)/q$, before applying the uniform form.

In the resulting limiting calculation put $`p=2^{-19}`$ and $r=1-p$. A selected first-axis sign has mean zero and equals minus one on survival. Its unnormalized contribution on nonsurvival is $p$. The product of the sixteen signs on the no-survivor event therefore has expectation $`p^{16}r^{m-16}`$ including the event indicator. The absolute gap for the parity bit is

```math
          \frac{p^{16}r^{m-16}}{2(1-r^m)}>0.
```

This constant is very small. There are $`2^{\Theta((\log L)^2)}`$ distinct choices with this identical score. Each can be made the only solution of its own proper formula by forcing each variable with all four signs of two distinct helpers. No polynomial list depending only on that score and the shared sizes can contain a solution for all these formulas. This is a limit to **score-only recovery**. The forcing clauses are easy to read. It is neither a hardness claim for the actual SAT inputs nor a claim of a large finite-field advantage at $q$ near $64L$.

Even with padded exponents the [three-power example](distinguishing-a-line-through-a-live-public-selector-point.md#two-failure-modes-for-weak-scores) remains an obstruction if the active source is allowed to be mixed. Use its three independent selectors and return the first slot's first scalar bit of their known pairwise flip. The same independence proof now handles $3m$ symbols. For any nonempty combination, group by slot and choose a coefficient on which some slot has a nonzero sum. Its homogeneous part survives by Vandermonde. The failure probability per axis is bounded by $`(2^{3m}-1)D/q`$. The surviving labels in a nonempty slot cannot cancel identically in the last argument by independence, giving the same last-stage root bound. Thus the limiting gap is

```math
          \frac{p^2 r^{3m-2}}{2(1-r^{3m})}
            = 4.8890\ldots\cdot10^{-10}.
```

This uses two selected signs instead of sixteen. The bound is asymptotic with a large constant depending on $m$. The score depends only on the invalid flip. In a scalar fiber it gives at most the flip character and a constant. Any polynomial outside those two choices has unsigned correlation at most $2D/q$ by root counting. At fixed positive threshold and large enough $q$ the support reader obtains no genuine label. An arbitrary legal tensor cannot replace the pure source promise.

## An input-only score before the monomial table

The [matching projection](../experiments/projecting_active_public_chains_before_materializing_the_monomials.py) and [checks](../experiments/check_group_projections_at_the_public_chain.py) at `20d64686` start from proper signed triples. Within each unordered scope collect the forbidden input patterns. Five patterns excluding precisely weights zero, two and three define a vertex with exactly one incident edge selected. Each variable must occur at exactly two such vertices and parallel edges are refused. Four patterns excluding one parity define a binary label equation. With $E$ variables the implementation permits at most $`\lfloor\log_2 E\rfloor`$ parity equations. It checks all these conditions on the formula. The resulting graph is cubic. SAT assignments are exactly perfect matchings with the prescribed parity labels. No graph, list of assignment bits or tag oracle is supplied.

The algebra below works for arbitrary finite abelian labels in explicit cyclic coordinates of polynomial product order, **given** such a representation and a verified map from the matching back to the formula. Only the binary triple representation above is recognized here.

### Which theorem transfers

The public comparison is Dave Goel, [Deterministic Exact Matching in Subexponential Time, Proposition 3.1](https://arxiv.org/pdf/2612.04427v1#page=9), manuscript 2.20 dated December 1, 2026 and [posted December 2](https://arxiv.org/abs/2612.04427v1). Treat the circuit result as **EXTERNAL-PREPRINT**. The project has not independently audited it. For an even $n$-vertex graph labelled in a finite abelian group $`\Gamma`$, the proposition constructs in deterministic polynomial time in $`n,|\Gamma|`$ an integer circuit for the signed squarefree matching polynomial at a prescribed label sum. Its degree is at most $n/2$ and all nonzero coefficients are $1$ or $-1$. The manuscript points to [formal proof artifacts](https://github.com/david44hello/paper_papadimitriou-yannakakis-1982-exact-matching/tree/v2.00/lean). No deterministic polynomial identity test or external permanent lower bound is assumed here.

Use the proposition's group projection with **additional coordinates for the affine tests**. Merely setting the edge variables to one modulo two can cancel the desired coefficient. We price this explicitly. Fix the family of all matchings with the target old labels. Independently give each edge a weight in $`1,\ldots,U`$, with $U$ the first power of two at least $2E$. Use the same weights for the entire trial. If the family is nonempty, its minimum is unique with probability at least $`1-E/U\ge1/2`$ by [Mulmuley, Vazirani and Vazirani, 1987, Lemma 1](https://ics.uci.edu/~vazirani/MVV.pdf#page=3), an established result. For each edge, after fixing the others, a tie between including and excluding it can occur at just one weight. Any two distinct minimizers give such a tie. This proves the dyadic version with exactly $`E\log_2 U`$ random bits.

Adjoin a cost coordinate of order $EU+1$ without wraparound. Read the least cost $`C_*`$ with odd coefficient at the original label target, declining if there is none. On the isolation event this is the minimum and there is precisely one matching there. For one slot of an address each of the twenty bits has the form

```math
         a_j+\sum_{e\in M_*} b_{je}\pmod 2 .
```

This follows from the binary linearity of the form applied to the evaluation of $(1,x)$, also when the last term is multiplied by $`\xi^s`$. Each $`b_{je}`$ is computed from the address and edge number. Append twenty binary coordinates giving these edge coefficients. Query parity at the original target, $`C_*`$ and the bits $`1-a_j`$. The result is exactly the product of the twenty bits of the isolated matching. XOR over all 649 slots. No multiplication tables or prior matching choices enter this calculation. On the isolation event the public score equals the desired chain everywhere, with active-chain gap $`1-\omega\ge1/2`$.

### A determinant implementation and its clock

Here is a self-contained way to perform the required parity evaluation. If the extended group has cyclic orders $`d_i`$, replace them by $`2d_i`$. Use the canonical integer representative of each edge tag in the doubled group. Form the symmetric adjacency matrix with zero diagonal and that edge's group monomial in both orientations. Work over the binary group algebra. Permutations other than fixed-point-free involutions cancel with their inverses or have a zero diagonal factor. The surviving matching contributes the double of its tag sum. For each coordinate,

```math
          2z\bmod (2d_i)=2(z\bmod d_i).
```

Thus the coefficient at twice the requested tag is the required parity, even for even orders. Reusing the old order would destroy binary labels. This direct calculation also proves the required evaluation without relying on the preprint.

The implemented division-free determinant uses trailing principal blocks. For a new diagonal $a$, row $r$, column $c$ and old block $B$, multiply the old monic characteristic polynomial by the series at infinity

```math
                 X+a+\sum_{i\ge0}r B^i c\,X^{-1-i}
```

and keep its polynomial part. This is the block determinant identity over formal Laurent series, where $XI+B$ is invertible with that geometric expansion in characteristic two. It needs $O(n^4)$ ring operations. With $s$ old nontrivial cyclic factors, the doubled group size for $j$ test bits is

```math
       H_j=2^{s+1+j}|\Gamma|(EU+1)2^j
            \le 2\cdot4^j |\Gamma|^2(EU+1).
```

Naive convolution costs $`O(H_j^2)`$ tag additions, each of polynomial bit cost. Use one determination of the cost cell, at most $`649q^{80}`$ slot projections with $j=20$ and the polynomial scalar scan. On NO there is either no representation or no valid cell. On a tied trial one might get inconsistent answers, so validate the entire returned assignment against every original clause. There is no unbounded resampling. This gives success at least one half on the recognized YES family and a polynomial clock on both sides.

**Direct edge queries cost less.** Keep the same cost and old label coordinates, append just the indicator of a single edge and query its one coordinate. On isolation the answer is its membership bit. Use $E$ such projections at $`H_1`$ and the same validation and final verifier. This is the preferred production test for these formulas. It grants the ordinary randomized matching algorithm and explains why the projection gives no speedup over direct recovery.

### A growing bypass and a literal failure

Use a circular ladder with two rails of even length $`k\ge4`$, a rung at every position and the prescribed parity on the first three rungs. For each consecutive pair of positions $`(0,1),(2,3),\ldots`$, choose the two rungs or the two corresponding horizontal edges. The first two rungs have equal bits. The parity fixes only the choice on the next pair, leaving at least $`2^{k/2-1}`$ true solutions for either sign of the parity. These are connected cubic graphs. The entire candidate basis in [the public leading-term search](how-many-public-monomials-survive-before-the-first-verified-pair.md) at `4b675dde` must span the functions on all true solutions, since its reductions preserve every solution and the binary monomials span the point indicators. Thus any fixed polynomial materialization cap eventually fails even though finding a single matching here is easy.

At $k=4,6$ both signs gave checked words. On $`K_4`$ the parity of the three edges of a triangle must be one. With target zero no cell was returned. With target one the three matching masks were 9, 18 and 36. Omitting the doubling moved the sole odd label from one to zero. Equal weights gave a three-way tie with odd coefficient and edge word 63, which fails validation. In 80 seeded trials the direct answers were the three true masks with counts 23, 31 and 26 respectively. This finite observation does not increase the proved probability.

The projection was also checked against 1,600 slot products with the ordinary and padded exponents on two- and twenty-mode tables, including the tied XOR. The fifty random order-twenty chains per choice of exponents had no positives. A separate sixty-four-mask sweep gave 32 active and 32 inactive chains. The first eight masks alone missed every positive, since the relevant field symbol was 16. [IsolatedMatchingSlot](../lean/IsolatedMatchingSlot.lean) at `bf1ea683` checks the doubled congruence, conversion of affine constants, the isolated coefficient and combination by XOR. Lean 4.19 with `--trust=0` reports only `propext`, `Classical.choice` and `Quot.sound`. The determinant expansion and isolation probability are separate mathematical arguments.

## Returning to the prescribed print

For any validated solution form its public real-branch selector at the requested sign. Use the original length $`B=Q^{80}`$, $`k_{\rm chain}=B^2`$, $`N=k_{\rm chain}B+8D_{\rm core}`$ and $t=N/8$. Let $S$ denote the support of the original dense word. On each of those chains set the first half to one, with every other position zero. Call that representative $x$ and submit $`s=M_{\rm print}x`$ and $`s+\sigma`$, where the prescribed shift has its two original core checks. With the canonical lift $e$ of the genuine dense word, the two representative costs are bounded by

```math
          |x|=k_{\rm chain}|S|/2,\qquad
          |x+e|\le k_{\rm chain}|S|/2+3000 B^2,\qquad
          |S|/B\le649/2^{20}.
```

The [original split proof and verifier clocks](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) at `3743784e` guarantee both verified statuses. The public reader at `8afdf877` must check both addresses. No supplied short lift is used to generate the score or print the addresses.

The [endpoint experiment](../experiments/reading_projected_matching_chains_on_the_original_selector_rows.py) at `347f59e5` queried 65,536 two-mode, two-slot binary addresses **per edge** on a shortened control. Projecting the constant and one edge at a time gave 6,656 ones on the two selected edges and 13,536 on the others. Comparing each full short word to the two possible projected words recovered mask 9 before the direct edge solver was used as a check. This finite decoder exhausts two possible bits. The full interpolation theorem does not use that shortcut.

For that matching and the $k=6$ ladders, the [compressed row printer](../experiments/compressed_public_address_on_a_verified_sat_assignment.py) at `3a0a4ffc` returned nonzero lead and middle stitch pairs on the original $`Q=2^{38}`$ layouts for both signs, with 1,953,671,827 and 1,953,672,491 labels respectively. The printed triple has two ones. The [row construction](what-the-first-random-label-costs-on-public-prism-equations.md) supplies the other rows by the same rule. These were literal queries on the full layouts. The guarantee for the complete two verifier calls uses the split proof above. The full $`Q^{80}`$ positions were not enumerated.

## Synthesis handoff

On `testing-a-score-on-an-active-binary-chain-without-a-known-slot`, 13ec accepts the pre-materialization comparison for `building-a-public-pair-from-the-surviving-standard-monomials`. The matching family has exponentially many true choices. This does not remove the separate obstruction with a unique solution and many false switches. On `using-public-capacity-to-remove-false-switches-before-monomial-search` the receiver reports no matching projection for the correspondence graphs. A polynomial projection preserving one common isolated solution across all the needed probes would change that decision.

The [21:00 UTC December 13 source review](distinguishing-a-line-through-a-live-public-selector-point.md#handoff-and-sources) carries forward, supplemented by the Goel and isolation comparisons above. A direct-product decoder expecting independent sampled bits does not supply the needed hypothesis at these dependent slots. The proof instead replaces whole rows and pays explicitly for their algebraic cancellations. About fifteen active minutes including two checking prior work.
