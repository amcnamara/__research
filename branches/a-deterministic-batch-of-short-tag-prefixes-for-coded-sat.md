# A deterministic batch of short tag prefixes for coded SAT

**Every heavy message can be listed using one fixed batch on the same coded input.** Allow erroneous output strings to violate the coding equations and permit adversarial signs of the estimation errors. With $p$ a known lower bound on the mass of a desired exact tag string, use the least integer $`B\ge1`$ satisfying
```math
                  B\,2^{B-1}\ge1/p .
```
Joint width $B$ and additive accuracy $`p/(128B)`$ suffice. Compared with the [short random schedules and the longer deterministic symbol queries](recovering-a-coded-sat-witness-from-small-joint-marginals.md), this removes the schedule randomness and saves about $`\log_2\log_2(1/p)`$ bits of joint width as $p$ tends to zero. The number of estimates remains polynomial in the field size and $`1/p`$, with a potentially much larger exponent.

Retain that work's code, polynomial length and root listing, signed at `dd90f7147`. A binary message $u$ of length $`k\ge2`$ gives the polynomial $`f_u`$ of degree below $k$ with its bits as coefficients in a binary extension field of order $q$. Its $`q^2`$ tags are the binary inner products $`a\cdot f_u(x)`$ over all field points $x$ and binary masks $a$. Assume $`q\gt512(k-1)B^2`$ and $`0\lt p\le1`$. The law of the tag word $Y$ is fixed. All estimates are unconditional probabilities of bit prescriptions under this law. The same tags may appear in many prescriptions.

## Direct check of the original short schedules

Fix a target $c$ with mass at least $p$. After matching a prefix on $c$, write $d$ for its event probability and $n$ for its intersection probability with one more tag being one. Even with repeated indices $`0\le n\le d`$ and $`d\ge p`$. For any width parameter $w$, let $`e=p/(128w)`$. The estimate $`\widehat d\ge p-e`$ clears the skip threshold $`p/2`$. The error in the conditional sign, before clipping, satisfies
```math
 \left|1-2\frac{\widehat n}{\widehat d}
       -\left(1-2\frac nd\right)\right|
 \le\frac{2e(1+n/d)}{d-e}
 \le\frac4{128w-1}\lt\frac1{16w}.
```
Clipping to the sign interval can only help. This includes a contradictory extension with true numerator zero. For a prefix whose conditional mean agreement over all tags is strictly above $`r_w=1/2+1/(8w)`$, the clipped mean signed correlation is therefore above $`1/(8w)`$.

For the original width $`b=\lceil\log_2(1/p)\rceil+1`$, expose independent uniform indices with replacement. Along the matching path, stop counting an extension once the preceding mean agreement exceeds $`r_b`$. Each still-counted prefix of mass $d$ contributes at most $`r_b d`$ in expected child mass, since its child probabilities average to that mass times agreement. Thus at most $`r_b^b/p\le \exp(1/4)/2\lt2/3`$ of schedules miss a strong prefix. This calculation counts only true events, independent of the estimation tape. In actual execution try all values on all prefixes through length $`b-1`$, including the empty prefix. Repeated conflicting guesses may be dropped.

The code is injective by interpolation, so there are at most $`1/p`$ heavy messages. For $`0\lt\eta\lt1`$, take $`\lceil3\log(2/(p\eta))\rceil`$ independent schedules. The union bound over the heavy messages costs at most $`\eta/2`$ since $`(2/3)^3\lt \exp(-1)`$. Allocate the other half to estimation over the entire batch. This is the original simultaneous guarantee, with no agreement condition imposed on the erroneous strings.

## An explicit deterministic set of indices

We replace stopping by one signed comparison at a fixed depth. Put $`t=B-1`$. If $`t=0`$ the target has full mass, so use the empty prefix. Otherwise round $t$ up to the power of two $L$. We need a set of schedules, allowing multiplicities, such that for **every** subset of the tag positions of density $h$, the proportion of schedules with all first $t$ positions inside it is at most
```math
                   \frac87\max(h,1/8)^t . \qquad (1)
```

Use the seed recursion of [Impagliazzo, Nisan and Wigderson](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/INW94/proc.pdf), with a different bias target at each depth. For the sparse shifts use [Alon, Goldreich, Håstad and Peralta, Construction 3](https://www.wisdom.weizmann.ac.il/~oded/PSX/aghp.pdf#page=10). We give the cost and the specific one-sided bound here.

A leaf takes $`s_0=2\log_2 q`$ bits and returns their tag index. Set $`\delta=1/(8L)`$. When combining two schedules of length $`\ell`$ with $s$ seed bits each, give the first a uniform seed $v$ and the second $`v\oplus Z`$. Generate $Z$ independently, with every nonconstant binary character having mean of magnitude at most $`\lambda=\delta\,8^{-\ell}`$. Concretely use
```math
 e=3\ell+3+\log_2 L+\lceil\log_2 s\rceil
```
and independent uniform elements $`x,y`$ of the binary field of size $`2^e`$. At coordinate $`j=0,\ldots,s-1`$ put the binary inner product of $y$ with the coordinate vector of $`x^j`$. Averaging any nonempty parity over $y$ leaves just the zeros of a nonzero polynomial of degree at most $`s-1`$, giving the bias bound. If $`s\le2e`$ simply give the second child a fresh independent seed.

If the two pass events have marginal probabilities $`x,y`$, their joint probability is at most $`xy+\lambda\sqrt{xy}`$. Indeed expand the Boolean indicators in the orthonormal binary characters on the child seeds. Averaging the first seed pairs equal characters, the two constants contribute $xy$, and Cauchy–Schwarz with the bias bound controls the rest.

Let $`h_*=\max(h,1/8)`$. The extra padded positions impose no test. A subtree with $j$ tested leaves and $m$ internal nodes has pass probability at most $`(1+\delta)^m h_*^j`$. To combine child bounds $`a,b`$, both at least $`8^{-\ell}`$, use $`\lambda\le\delta\sqrt{ab}`$, giving joint mass at most $`(1+\delta)ab`$. At the root $`(1+\delta)^{L-1}\le \exp(1/8)\le8/7`$, proving (1).

The seed grows by at most $`2e`$ per level and at most doubles. Thus $`s\le Ls_0`$ at each stage and the total final width of the seed is
```math
 S\le s_0+O\big(L+\log L\log(Ls_0)\big)=O(s_0+t).
```
Here the square of a logarithm is at most a constant times its argument. Enumerating all seeds costs $`2^S`$ times polynomial work per schedule. Finding a binary irreducible of degree $e$ by trial division through degree $`\lfloor e/2\rfloor`$ costs $`2^{O(e)}`$ bit operations, also polynomial in $`q,1/p`$. A fresh pair of field elements is used once per recursion level of the generator. Each child applies the previous deterministic function to its own derived seed.

## Why one of these prefixes works

Write $`r=r_B`$. For a possible output $y$, let $`h(y)`$ be its agreement fraction with $c$. For each enumerated schedule take the event $E$ of matching the $t$ prescribed bits of $c$. Average over schedules and examine
```math
            \mathbb E_Y\big[(h(Y)-r)\mathbf1_E\big].
```
The true atom always matches, contributing at least $`p(1-r)\ge7p/16`$ for $`t\ge1`$. Any single wrong word with agreement $`h\le r`$ has negative contribution in magnitude at most $`(8/7)(r-h)\max(h,1/8)^t`$ before weighting by its mass.

For $`1/8\le h\le r`$ we have
```math
           2(t+1)(r-h)h^t\le r^{t+1}.
```
One proof keeps the first three terms in the expansion of $`(h+(r-h))^{t+1}`$. Subtract the left side. After factoring $`h^{t-1}/4`$ the remaining quadratic is
```math
      (2h-(t+1)(r-h))^2+(t+1)(t-1)(r-h)^2.
```
Since $`r^B\le\exp(1/4)2^{-B}\le(4/3)2^{-B}`$, the negative magnitude is at most $`8p/21`$ by the definition of $B$. For $`h\lt1/8`$ it is at most $`(8/7)rB4^{-t}p\le9p/28`$. Both are below the contribution of the true atom even if the adverse words are charged total mass one. The schedule average is therefore positive. Some true prefix has conditional agreement strictly above $r$. This is simultaneous existence for the very same enumerated family for every heavy target. Different targets may use different members.

For every scheduled prefix enumerate its $`2^t`$ assignments. Ask for the event and each of its intersections with one tag bit set to one. This takes at most $`2^{S+t}(1+q^2)`$ requests, all fixed before seeing answers. Use the previous error calculation with $`w=B`$. If estimates are randomized, amplify each using independent repetitions so the chance of **any** failed estimate is at most $`\eta`$. This needs only logarithmically many repeats in the batch size divided by $`\eta`$ for initial constant advantage. Correlation between accuracies for different events does not invalidate the union bound.

For completeness let $`R_x(y)`$ be the average over $a$ of the clipped sign estimate times $`(-1)^{a\cdot y}`$. The mean over $x$ at $`y=f_u(x)`$ exceeds $`1/(8B)`$ for a strong prefix. With $`T=16Bq`$, take floor multiplicities from $`T\max(0,R_x(y))`$. At the desired polynomial their sum exceeds $`2q^2-q\gt q^2`$. Parseval gives $`\sum_y R_x(y)^2\le1`$ even on malformed guesses after clipping. Hence the total interpolation constraints are at most $`q(T^2+T\sqrt q)/2\le qT^2`$, below the monomial count at weighted degree $`q^2`$ by the field hypothesis. Apply the [existing finite root search](one-nonadaptive-batch-of-correlated-physical-gibbs-estimates.md#list-decode-the-realized-answers) and verify binary coefficients, the original clauses and any isolation conditions. Recompute the deterministic wires. Cap all calls and bit sizes even outside the accuracy promise. Approximations and rounding share the error budget.

If each positive coded instance has a heavy valid tag and all queries have deterministic polynomial estimators, this gives deterministic polynomial search. Under only verified inverse-polynomial total mass the [isolation argument](recovering-a-coded-sat-witness-from-small-joint-marginals.md#what-this-transfers-to-sat) still needs randomness. When isolation succeeds, every passing output contributes to the unique valid tag. Verification prevents false acceptance. The resulting conditional implication to randomized polynomial SAT and, under the external premise $`\mathrm P=\mathrm{BQP}`$, to $`\mathrm P=\mathrm{NP}`$, remains conditional on the proposal and estimators. Neither is supplied.

## How far this strong-prefix criterion can go

Mix mass $p$ on a true tag word with the remaining mass on independent uniform bits at all $`M=q^2`$ positions. Take a positive width $`w\le B-5`$. Even allowing any consistent prefix with at most $`w-1`$ distinct pins, the posterior of the planted component is at most $`p2^{w-1}/(1-p)`$. It vanishes if a pin disagrees. The uniform component contributes signed correlation at most $`(w-1)/M`$ in absolute value. Minimality of $B$ gives $`pw2^{w-1}\lt1/16`$, and here $`p\le1/2`$. The field hypothesis gives $`w(w-1)/M\lt1/8`$. The correlation therefore fails to reach $`1/(4w)`$ on **every** prefix, even with exact answers. This places the worst-case width for reaching the stated agreement threshold within four bits. It is no lower bound on other uses of the marginals. In the example the signs of the exact one-bit biases already reveal the planted tag.

## Checks

Run `python3 -B experiments/testing_short_tag_lists_with_adverse_marginal_errors.py`. The [signed check](../experiments/testing_short_tag_lists_with_adverse_marginal_errors.py) at `14b133010` uses two valid words for binary XOR. Their polynomials are one and $X$, with masses $`1/8`$ and $`1/4`$. The two complemented tag strings with masses $`1/4`$ and $`3/8`$ break the gates even though their old bits are valid.

- On the 129-clause extension over the four-element field the initial agreement is $`27/64`$ for both. Over 65,536 length-four index sequences including repetitions, 3,456 miss the strong prefix for the first message and none for the second. The minimum estimated correlations on strong prefixes are respectively $`766/1537`$ and $`3065/8196`$. A second law starts exactly at $`17/32`$, treated as weak. At each denominator we take the worse endpoint of every numerator error interval. As a function of reciprocal denominator the result is piecewise linear, so the check tests both ends and every clipping breakpoint.
- Both actual messages verify after the small-field interpolation at scale two. The repeated-index probes used 1,240 estimates. A further complete width-three batch used 256 schedules and 26,112 estimates. These finite interpolations lie outside the sufficient field size. At $`q=16384`$, with length bound 24, both widths three and four meet the hypothesis. Grouping indices by the two correct values sums all schedules exactly because their cell sizes are $`M/4+q/2,\ M/4-q/2,\ M/4,\ M/4`$. Neither target misses in this law. The large case checks the score and cost inequalities without materializing the interpolant.
- For a pair of 16-valued indices force the small-bias construction even though independent sampling is cheaper. All $`2^{18}`$ shifts from the two nine-bit field elements and all 65,536 agreement subsets meet (1). At $`q=16384,\ p=1/8`$ the construction uses 52 seed bits versus 56 independent bits for two indices. At $`q=16,\ p=1/256`$ padding takes 64 bits versus 48 independent bits for six indices. One may always use the shorter exact enumeration instead. The large figures measure seed lengths only.
- [DeterministicTagPrefixes](../lean/DeterministicTagPrefixes.lean) at `a506ba726` proves `combine` from the mixing inequality and `adverse` for the worst negative contribution by the three-term calculation. From the project mathlib checkout run `lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/DeterministicTagPrefixes.lean` at Lean 4.19.0. Both axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. The generator, field and list arguments are separate mathematical checks.
