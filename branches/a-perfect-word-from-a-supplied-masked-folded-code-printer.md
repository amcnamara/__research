# A perfect word from a supplied masked folded-code printer

When every clause of the canonical folded-code printer is supplied, a classical algorithm can recover a **perfect** named witness on every table. It uses the large alphabet to interpolate most of the constraints before choosing one mask key for all repetitions. The algorithm is randomized for the general high-wise-independent mask family. It is deterministic for an explicit linear-in-the-key instantiation permitted by the same Yamakawa–Zhandry construction. The result applies to their actual codeword condition and the grouped ternary source with its known numbering. [Published protocol, v3, Sections 4 and 6](https://arxiv.org/abs/2204.02063v3) · [Grouped source and both native printers](the-size-of-a-faithful-ternary-printer-for-masked-folded-code-search.md)

Let $q$ be the scalar field size, $m$ the fold, $A=q^m$ the alphabet size, $n$ the number of folded coordinates, $k$ the polynomial degree bound, and $t$ the number of repetitions. A name is one key $K$ and $t$ folded codewords $`x^{(j)}`$ with
```math
               H^{(j)}_i(x_i^{(j)})\oplus f_K(x_i^{(j)})_i=1
               \qquad (j\in[t],\ i\in[n]).
```
The input entries $`H^{(j)}_i(z)`$ are arbitrary. Define
```math
          d=\lfloor(k+1)/m\rfloor-1,\qquad w=n-d.
```
For the published parameters $`d\ge0`$, $`n=\Theta(\lambda)`$, $`k=\lfloor\alpha mn\rfloor`$ up to rounding, $`5/6<\alpha<1`$, and $`w\le(1-\alpha)n+2`$. Also $`\log_2 A=\Theta(\lambda\log\lambda)`$ and $t$ is polynomial in $`\lambda`$.

**Theorem.** On every such table a classical algorithm returns one shared key and one accepted codeword for every repetition with probability at least $3/4$, using at most $`O(td\log(2tn)+t^2w2^w)`$ bit reads. For the linear mask below, a deterministic two-round algorithm uses exactly $tdh+twL$ bit reads, with
```math
     h=\lceil\log_2(t+1)\rceil,\qquad L=t(2^w-1)+1 .
```
It uses $`2^{2w}\mathop{\mathrm{poly}}\nolimits(\lambda)`$ time to return the name and a succinct full assignment evaluator. Both algorithms have polynomial time in the supplied clause-list length. In fact their time to return the name is subpolynomial in that length with numbered random access and a fixed canonical layout. Writing all assignment bits takes at most their number times a polynomial in $`\lambda`$.

### Interpolating a family after satisfying the first blocks

Fix a panel of $h$ distinct alphabet symbols and fix the $n$-bit value of the mask on every symbol of the panel. Suppose that for every $j$ and $`i\le d`$ at least one panel symbol satisfies the required bit. Choose one such symbol for each of these prefix positions. The resulting $dm$ scalar evaluations in repetition $j$ specify a polynomial $`P_j`$ of degree less than $dm$ by interpolation (take zero for an empty prefix). Let $`V_d`$ be the product of $X-a$ over the $dm$ distinct scalar evaluation points used there. The polynomials
```math
                  P_j+V_d Q,\qquad \deg Q\lt m,
```
have degree at most $`dm+m-1\le k`$. They give $A$ codewords with the required prefix. At any one remaining block their $m$-tuple takes each possible value exactly once. Indeed $`V_d`$ is nonzero on that block and a polynomial of degree less than $m$ is determined by its values on those $m$ points.

Remove any candidate that uses a panel symbol at any remaining position. This discards at most $wh$ candidates per repetition. The first $L+wh$ parameters, in any fixed ordering, therefore yield $L$ retained words provided $`A\ge L+wh`$. This finite condition holds for all sufficiently large published parameters. Each such list is computable from the prefix without reading any suffix table entries. At a fixed suffix position different candidates use different symbols.

Under a uniform high-wise-independent key, conditioning on the panel values leaves the evaluations on any $2w$ other distinct symbols independent and uniform, provided the independence order is at least $h+2w$. The published order $`2(\lambda n+1)`$ suffices. A retained word has suffix success probability $`p_0=2^{-w}`$, even when some of its symbols coincide across positions, because those positions use different output bits. Two distinct retained words at a single repetition have independent success indicators. Their symbols at the same position differ, and reuse across different positions still uses separate bits. If $`Z_j`$ counts successful retained candidates, then
```math
                   \mathbb E Z_j=Lp_0=\mu,\qquad
                   \mathop{\mathrm{Var}}\nolimits(Z_j)=\mu(1-p_0).
```
No independence across repetitions is needed.

For the randomized algorithm, choose an actual uniform key. Use a panel of $`h'=\lceil\log_2(8tn)\rceil`$ symbols and measure its effects at the $td$ prefix constraints. Each prefix constraint lacks an acceptable panel symbol with probability $`2^{-h'}`$. Conditional on its complete mask panel, form the lists with $`L'=\lceil8t2^w\rceil`$ candidates. For every fixed successful panel, Chebyshev's inequality and a union bound give probability at most $`t/\mu\le1/8`$ of any empty successful list. Include the prefix failure probability at most $1/8$. Check each returned word against the actual bits and retain the same sampled key throughout. This argument uses only the stated independence of the mask values. Finite small parameters outside the two list bounds can be handled exhaustively.

### Choosing the shared key deterministically

Use the allowed mask family formed by evaluating a random polynomial of degree less than the prescribed independence order over a binary field of size $A$ and projecting its value to $n$ specified bits. Here $`\log_2 A\ge n`$. Its coefficients, in the fixed field representation, are the bits of the key. Distinct evaluation points interpolate uniform independent field values up to that order. Every output bit at a specified symbol is a known binary linear form on the key. Field arithmetic in this explicit representation takes polynomial time. This is a particular uniform instantiation of the published family.

For every fixed prefix position $i$, read the $h$ table bits on the panel for all $t$ repetitions. These give at most $t$ forbidden $h$-bit patterns. Select the first $h$-bit mask pattern different from all of them, which exists since $`2^h>t`$. It disagrees with each repetition somewhere, supplying every required prefix symbol. At the other positions prescribe zero mask bits on the panel. High-wise independence guarantees feasibility. Gaussian elimination computes the affine space of keys realizing all these prescriptions.

Now read the $twL$ suffix table bits used by the deterministic residual lists. They are distinct within each repetition and position. For each candidate, the event that it passes is a system of $w$ affine equations on the free coordinates of the key. For two candidates, concatenate their two systems. At any partial fixing of the free key bits, a system has probability zero if inconsistent, and $`2^{-\mathop{\mathrm{rank}}\nolimits}`$ otherwise, with rank taken on the remaining coordinates. Hence a sum over single candidates and pairs computes exactly the conditional expectation of
```math
                       \Phi=\sum_{j=1}^{t}(Z_j-\mu)^2.
```
Its initial value in expectation is $`t\mu(1-p_0)<\mu^2`$, by the chosen $L$. Fix each free key bit to the value with smaller conditional mean. At the final key $`\Phi<\mu^2`$, so every $`Z_j`$ is positive. Return the first valid word on each list. There are polynomially many key bits and $O(tL^2)$ small binary systems per bit. The two batches of true table reads consist of the prefix panel followed by the suffix lists. No subsequent choice of key requests more table entries. [Affine mask, sampled equations and deterministic extraction](../experiments/finding_codewords_in_the_explicit_masked_printer.py)

### Reading the supplied SAT input

The grouped printer's data row identifies the group by its first two address flags and encodes that group's actual contents in the choice of its third literal. The canonical layout may allocate a dedicated copy with a known number for each pattern (this costs $`O(2^{r'})`$ per coordinate at effective group size $r'$, already within its bound). For one-bit groups the sign of the expected-bit literal suffices. Read the relevant numbered row and decode the requested bit of its pattern index. The native printer exposes the same signed original literal in the first row of the third private group, at the known packet offset. All other data in the constructor are public. On a sequential list one may first index its rows in a linear pass. This uses the declared field, mask and numbering of the family. Recovery after arbitrary hidden renaming of all input and private sites is a separate representation question.

The measured result is a name satisfying the actual original verifier, so its active source assignment and both optimizing microscopic sections have zero loss. The list size is at least order $`tnA/\log_2 A`$. Thus time $`2^{O(w)}\mathop{\mathrm{poly}}\nolimits(\lambda)`$ for finding a name is subpolynomial in the list length, since $`\log(\mathrm{time})/\log(\mathrm{list\ size})\to0`$. The same algorithm takes exponential time in the short security parameter at fixed $`\alpha`$. The Yamakawa–Zhandry classical oracle lower bound applies at that shorter scale. Consequently these canonical explicit formulas supply perfect witnesses classically and do not supply an ordinary hard gap for the project's conditional objective.

The [checker](../experiments/check_finding_codewords_in_the_explicit_masked_printer.py) compares rank moments to direct key enumeration, solves every table of a small two-repetition instance, checks residual folded interpolation under actual panel restrictions, and recovers table bits from the actual signed microscopic rows. It verifies every row of 12 reconstructed perfect native words across both modes and anchor values. Each small polynomial mask is an actual field-evaluation family. The checks use finite parameters distinct from the asymptotic cryptographic family.
