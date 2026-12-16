# How much of the public diagonal must one XOR read?

December 16, 2026. Family 947, BIAS. The [two-position construction](when-two-local-bits-can-use-a-printed-parity-of-the-whole-block.md) gives a polynomial advantage for each fixed positive fraction of the matrix indices. Here is a sharper comparison at rank two. At half of the indices the power of the advantage changes from two to one. Both the nonlinear bit and the parity are chosen before seeing either word.

## Statement and cost

Use that proper formula with $m$ a power of two. The hidden source has a unique $m$-bit satisfying word. We include an alternative public circuit below that makes the two latent vectors by an even walk. Either way the rank promise is that the vectors $`v,w`$ are linearly independent over the binary field. The two possible symmetric arrays are $`vv^\top,ww^\top`$. All private positions are common. An added circuit uses XORs, constants and copies of **array** entries only. Each new wire depends affinely on cells whose matrix indices have union of size at most $`b=\lfloor\alpha m\rfloor`$. Count every intermediate wire. A chooser reads the proper clauses and arity. It returns a parity on arbitrary physical positions plus an arbitrary Boolean function of at most two individual physical positions, valid on all binary inputs to this cut. Its excess is the probability of distinguishing the two complete words minus one half. Take fixed $`0\lt\alpha\le1`$ and write $`\beta=2\alpha`$.

Define the following exponent. In the first case put $`d=\lfloor1/\beta\rfloor`$.
```math
 G(\beta)=
 \begin{cases}
 d+\dfrac{\ln((1-\beta)/((d-1)\beta))}{\ln(d/(d-1))},
                         &0\lt\beta\lt1/2,\\[0pt]
 2,                      &1/2\le\beta\lt1,\\[0pt]
 1,                      &1\le\beta\le2 .
 \end{cases}
```
It is continuous below one, including at the reciprocal integers. In particular a sixth, a quarter and a half of the indices give exponents three, two and one.

* For any fixed $`\varepsilon\gt0`$, a polynomial addition and a uniform chooser achieve excess at least $`m^{-G(\beta)-\varepsilon}`$ for all sufficiently large $m$. The roles of the positions need not be labeled. This direction holds on **both** the product and walk families, without access to the hidden source, row coefficients, walk schedule or either candidate.
* For **any** fixed uniform polynomial rule for adding such gates, a uniform polynomial chooser attaining $`m^{-G(\beta)+\varepsilon}`$ on **every** promised print in the walk family would give $`\mathrm{NP}=\mathrm{RP}`$. This holds even if the original layout is disclosed. The rules may inspect the entire print. For $`\beta\ge1`$ even $`5/m`$ suffices, against an achieved $`1/(8m)`$.

The second assertion uses specially chosen distributions of **printed polynomials** and even lengths. It does not assert the same bound for the earlier product inputs on their own. It is a reduction to the missing search step. An unconditional separation between the two guarantees would in particular rule out randomized polynomial SAT search.

Both sides charge the full polynomial length including the banks and their intermediate steps. No constant in the exponent of the running time is required to work simultaneously for all support fractions and accuracy losses. The powers above are measured in the original side length. They are not claims about the best dependence on the enlarged bit length.

## The chooser at and above half

Let $S$ be the unknown set of changed diagonal cells and $`s=|S|\ge1`$. Their positions are $`t_i`$. Let $`D_i`$ be the common change literal of the inactive test at $`t_i`$. We measure the sign $`(-1)^{C(X)+C(Y)}`$ of the cut on the two complete words. A mean sign of $`-\delta`$ gives excess $`\delta/2`$.

Label the vertices by binary strings and for each nonzero $a$ pair $i$ with $`i\oplus a`$. Pick one endpoint of each pair by a mask of bias at most $`1/(2m)`$. Use [Alon, Goldreich, Håstad and Peralta, Construction 3 and Proposition 3](https://www.wisdom.weizmann.ac.il/~oded/PSX/aghp.pdf) with field size at least $`2m^2`$. As in the [earlier bank](when-two-local-bits-can-use-a-printed-parity-of-the-whole-block.md#the-two-position-chooser-after-a-linear-size-block-is-allowed), every occurrence gives a separate diagonal XOR terminal $Y$. For small sizes full enumeration gives zero bias.

With $a$ uniform nonzero, a fixed changed vertex has its partner in $S$ with probability $`(s-1)/(m-1)`$. Otherwise at least one edge crosses $S$, so the mask sign is an affine character with nonempty support in the orientation choices. The mean sign $R$ of the terminal difference is at most
```math
                 R\le (s-1)/(m-1)+1/(2m).
```
Choose a terminal uniformly and $i$ independently uniformly. Return
```math
                         Y+t_i+D_iY .
```
On a hit the terminal cancels. On a miss the sign is its original sign. Thus the mean is $`((m-s)R-s)/m\le-1/(2m)`$, since substituting just the first term of the bound gives numerator $`-1-(s-1)^2/(m-1)`$. Pad the terminal count up to a power of two, returning a fresh fair full parity on a padded slot. This leaves excess at least $`1/(8m)`$ with a bounded clock. Permuting the terminals makes no difference.

## Moving to a shorter XOR

Fix $`\beta\lt1`$. Choose a fixed dyadic $`0\lt\eta\lt\beta`$ so close that $`G(\eta)\lt G(\beta)+\varepsilon/2`$. The operation is a random move from $z$ to $`z'=z+\eta\le1`$. For the ideal move take nested subsets $`A'\subseteq A`$ with inclusion probabilities $`(1-z')/2,(1-z)/2`$ independently across vertices. A vertex lies in $`R=A\setminus A'`$ with probability $`\eta/2`$. Only the parity $`Y_R`$ of the removed set needs a printed terminal. Use zero if empty. Return, with an independent uniform $i$,
```math
            \sum_{j\in A}t_j+t_i+D_iY_R .
```
The dense linear term is free of the restriction on **printed** XORs. A miss leaves the sign from $A$, a hit reverses that from $`A'`$. The mean sign times $m$ is
```math
                        (m-s)z^s-s(z')^s .
```

Take $`d=\lfloor1/\eta\rfloor`$, $`H=4m`$. For $`0\le j\lt d`$ use the move beginning at $`z_j=j\eta`$ with probability $`p_j=H^{-j}/4`$. Add a last move from $`z_*=1-\eta`$ to one with probability $`p_*`$ given by rounding $`H^{1-G(\eta)}/4`$ down to a binary power. These probabilities sum to less than one. Use a fresh fair full parity with the remaining probability. This rounding is effective. For $`d\ge2`$, put
```math
           r=d/(d-1),\quad u=(1-\eta)/((d-1)\eta),\quad
           \lambda=\ln u/\ln r .
```
Here $`1\le u\le r`$. Use $`p_*=H^{1-d}2^{-j}/4`$ for the least nonnegative $j$ with $`r^j\ge u^{\log_2 H}`$. For $`d=1`$ take $`p_*=1/(4H)`$.

Write $`B_j=p_j((j+1)\eta)^s`$. Each ordinary positive term after the initial zero costs at most $`B_{j-1}/4`$. Also
```math
               H p_* z_*^s\le\sum_{j=0}^{d-1} B_j .
```
Indeed for $`d=1`$ use $`1-\eta\le\eta`$. Otherwise the left side is at most the weighted geometric mean of $`B_{d-2}, B_{d-1}`$ with weights $`1-\lambda,\lambda`$. This follows by interpolating both $`(d-1)\eta,d\eta`$ and the powers of $H$. Hence the last positive term costs at most another quarter of the sum. The negative terms include the whole sum times $s$ and the final $`s p_*`$. The total mean sign is at most $`-p_*/m`$. This gains a constant times $`m^{-G(\eta)}`$.

### A polynomial menu of actual gates

Use $`r_0`$ random bits per vertex for a fixed sufficiently large $`r_0`$ to implement the dyadic thresholds. In order of the uniform labels put the removed vertices first, then those in $`A'`$, then the complement of $A$. Use independent small-bias strings across the $`r_0`$ bit positions, one string per position across all vertices. Each string has bias at most $`\delta=m^{-D}`$ by the same explicit construction. With all other positions fixed the parity of either mask on $S$ is affine in a single string. Replacing one string at a time therefore changes either mean by at most $`r_0\delta`$ in total.

Skip $`|R|\gt b`$ by returning a fresh fair parity. Under full independence the centered moment of order $l$ of $`|R|`$ about $`m\eta/2`$ is $`O_l(m^{l/2})`$ for fixed even $l$, by excluding terms with a singleton index. Each term changes by at most $`O_{l,r_0}(\delta)`$, by Fourier expansion on at most $`lr_0`$ bits. Every nonconstant character involves some nonempty string mask. Since $`\alpha-\eta/2\gt0`$, the skip probability is $`O_{l,r_0,\alpha,\eta}(m^{-l/2}+\delta)`$. Choose $`D,l/2\gt G(\eta)+1`$. Both losses are negligible compared with the gain.

The total number of random seed bits here is $`O(\log m)`$. Enumerate them to print one path for each distinct nonempty permitted $R$ and include all singleton paths. Every partial XOR uses at most $b$ indices. Recover paths and signed change literals by the [binary neighbors and XOR scopes](when-two-local-bits-can-use-a-printed-parity-of-the-whole-block.md#reading-the-shuffled-output-without-a-chart). The half construction already samples paths anonymously. For shorter supports give the sole alias of each singleton terminal at index $i$ another $`i+2`$ copies of that alias, numbering from zero. The terminal keeps one binary neighbor and that neighbor now has $`i+3`$. Thus the signed clauses expose the order for generating the coupled masks. All the added copies have support one. Complements of parity terms or of the terminal leave the sign difference unchanged because $`D_i`$ is common with its actual polarity recovered. The [implementation](../experiments/changing_the_length_of_the_single_printed_xor.py) checks both changed and unchanged branches.

## The hard inputs for the reverse implication

Use the [proper input and one-row experiment](when-two-local-bits-can-use-a-printed-parity-of-the-whole-block.md#the-proper-input) at rank two, correction size two, with the following change only to the generation of the two latent vectors. Pad the unique source to a power of two by pinned names. All field polynomials have degree less than $`K=2m^3`$. Choose a binary address length $a$ that is a sufficiently large fixed multiple of $`\lceil\log_2 m\rceil`$, optionally rounded up to a power of two. The three independent binary rows per address bit, their private prefixes, the full proper gate extensions, aliases and two-cell constraints are unchanged. Use field size $`N=2^a`$. The [walk compiler](../experiments/hiding_the_positions_of_an_even_walk_in_a_public_array.py) is independent of the private word.

At the address, evaluate the following independent polynomials with independent uniform coefficients.

1. Each vertex has one polynomial supplying one bit of $v$.
2. A separate polynomial selects a positive even length $`\ell\le T=O(\log m)`$ by a public list of $N$ entries. This list is fixed before printing any of the coefficients.
3. Each of the $T$ steps has **two** private polynomials supplying independent uniform indices $`A_t,B_t`$ on the $m$ vertices. Flip the bit at $`I_t=A_t\oplus B_t`$ on the first $`\ell`$ steps to obtain $w$ from $v$.

Make the step enables from the selector alone. Compute equality to individual values of each share separately. For each $i$ form the products
```math
                   [A_t=j][B_t=j\oplus i]\qquad (0\le j\lt m),
```
XOR them to obtain $`[I_t=i]`$, and AND with the step enable. Accumulate the changes at each $i$ separately. **Do not compute any bit of the joint index directly.** The individual products and their partial sums at $i$ vanish if $`I_t\ne i`$. Gates are ordinary deterministic signed definitions on the full input. As in the earlier construction every guard for a pair of cells touches at most four vertices. The number of gate positions is polynomial, even with the entire selector list.

The rank promise fails with probability at most
```math
              2^{1-m}+\Pr[w=v].
```
Indeed $v$ is uniform independent of the walk, and over the binary field two nonzero distinct vectors are independent. Given length $`\ell`$, a return pairs all the occurrences of identical indices. A union bound over pairings costs at most $`(\ell/m)^{\ell/2}`$, exactly $`1/m`$ at length two. We price these exceptions even though the promise need only hold on the remaining inputs.

### Why one exposed index would break the comparison

Let $`S\subset T'`$ be a quarter and a half of the vertices, with $m$ divisible by four. Suppose one common wire told whether the **first** index is in $S$. Use parity on $S$ if yes and on $`T'`$ otherwise. This takes just one multiplication if the parity on $`T'\setminus S`$ was printed. At fixed even length the unconditional sign mean is $`-2^{-\ell-1}`$. Indeed a hit reverses the first sign and each other step contributes a factor one half. In the other branch the second step already has zero mean. Testing one independent share instead gives $`2^{-\ell-2}`$. These are contributions before any promise conditioning. At lengths of order $`\log m`$ the probability of returning is superpolynomially small and cannot explain the change.

## The synthetic sign bound with both observed wires

Use the [synthetic address](when-two-local-bits-can-use-a-printed-parity-of-the-whole-block.md#the-comparison-with-an-independent-address) for the chosen cut. Reserve one unobserved early row per address bit. Given the identical print and tape replace the reserved answers by fair bits only in scoring the two formal candidates. The address is now uniform even after selection. We first estimate means averaged over latent tables, then justify simultaneous use after selection.

A parity on the added gates pulls back to a parity on the cells up to a constant. All common parity terms cancel between candidates. A correction involving only common positions also cancels. One using only varying positions, meaning cells and affine forms on them, gives the same sign function on the two latent strings. For the walk of length $`\ell`$, a Fourier character on $r$ indices has eigenvalue
```math
                        (1-2r/m)^\ell .
```
A single uniform flip negates it with probability $`r/m`$, giving the formula by independence. Compare the [lazy hypercube walk in Levin, Peres and Wilmer, pp. 162–163](https://www.stat.berkeley.edu/~aldous/260-FMIE/Levin-Peres-Wilmer.pdf#page=179). Its eigenvalue is $`1-r/m`$. We need the sign of the eigenvalue for the walk **without** holding. The even power implies a nonnegative expected sign by Parseval.

A mixed correction uses at most one varying input and one common input. If the common gate uses only the source, the early chains or the address, the same calculation works at each address. If it uses just the selector, freeze its polynomial, keeping the length even. If it uses just one share of a step, freeze that entire polynomial. The other share makes the index uniform and independent of all other steps. In each case the expected sign is still nonnegative conditionally.

For the remaining common gates let $U$ contain their local vertices, so $`1\le |U|\le4`$. Freeze the polynomials for $v$ on $U$ and write $`u=v_U`$. For the following expectation condition on the selector, on which of all $T$ indices hit $U$, and on both shares for those hits. Thus the observed gate is determined. This holds also for a partial XOR of share products. On a miss all its terms are zero, and on a hit both shares are given. Each missing index remains independent uniform on the $`n=m-|U|`$ outside vertices. The outside string of $v$ is uniform and independent of this data. Let $j$ count hits among the active steps, and $z$ be their accumulated parity vector on $U$.

Write $`f_u`$ for the pulled back parity sign on the $n$ outside bits when the inside bits are $u$. Multiplication by the correction can use only some set $J$ of at most $b$ outside bits, including either endpoint of each varying cell used by that one affine input. For an original varying cell take $b$ at least two, as is the case for large $m$. For every frequency $P$ outside $J$ define
```math
                 A_P(u)=\sum_{S\setminus J=P}\widehat f_u(S)^2 .
```
These sum to one. Multiplying by **any** sign on $J$ preserves every $`A_P(u)`$, by taking the Fourier coefficient on the complement first and then using Parseval on $J$. When $`j=0`$ the two corrected functions are identical, even if the common gate sees inactive hits.

For fixed $P$ put
```math
 x=\min_{|P|\le t\le |P|+|J|}|1-2t/n|,\qquad
 y=\min(1,x+2|J|/n) .
```
Every absolute eigenvalue base in this group lies between $x$ and $y$, even if the interval straddles a zero. The contribution on no active hit is at least $`x^\ell A_P(u)`$. On $`j\ge1`$ the contribution is at least
```math
          -y^{\ell-j}\big(A_P(u)+A_P(u+z)\big)/2
```
by the cross expansion and the arithmetic mean bound on products. Use $`0^0=1`$. These bounds do not depend on intermediate values of the frozen polynomials. Average over uniform $u$. Translation by $z$ preserves the mean $`\bar A_P`$ of the grouped energy.

Write $`p=|U|/m`$ and $`W(x)=\mathbb E x^\ell`$. For $`\beta\lt1`$ fix any $`\beta\lt\beta'\lt1`$. Put $`y'=\min(1,x+\beta')\ge y`$ for large $m$. The total negative charge at a fixed length, per unit of $`\bar A_P`$, is at most
```math
    \sum_{j=1}^\ell {\ell\choose j}p^j y^{\ell-j}
        \le \ell p (y'+p)^{\ell-1}
        \le O_{\beta'}(\log m/m)(y')^\ell .
```
Consequently the total mean is at least the minimum over $`0\le x\le1`$ of
```math
      (1-O(\log m/m))W(x)-O_{\beta'}(\log m/m)W(\min(1,x+\beta')) .
```
This is the reason to retain separate energies at **each** outside frequency. Collapsing them to the extremal eigenvalues of the whole cube loses the support dependence.

For $`\beta\ge1`$ simply choose length two. The chance of any active hit is at most $`8/m`$. Thus even the mixed sign mean is at least $`-8/m`$, with no restriction on $J$.

## Choosing the lengths

Here $`\beta\lt1`$. Choose a rational $`\beta'`$ slightly larger, with $`1/\beta'=d+\theta`$ and $`0\lt\theta\lt1`$. Take $`g=G(\beta')`$. We want a decreasing function of the absolute eigenvalue base whose exponent drops by at most one when the argument increases by $`\beta'`$.

Let $h$ be constant $`g-1`$ up to $`\beta'`$, with heights $`g-j`$ at $`j\beta'`$ for $`1\le j\le d`$ and zero at one. Join successive nodes linearly in $`\ln x`$. The following two properties determine the construction.
```math
 \begin{aligned}
   h(x)&=\min_i (a_i-c_i\ln x),\qquad a_i,c_i\ge0,\quad x\gt0,\\[0pt]
   h(x)-h(\min(1,x+\beta'))&\le1 .
 \end{aligned}
```
For $`d=1`$ both follow directly. Otherwise the magnitudes of successive descending slopes are $`1/\ln(1+1/j)`$ and finally
```math
 \frac{g-d}{\ln(1+\theta/d)}
   =\frac{1}{\ln(d/(d-1))}
      \frac{\ln(1+\theta/(d-1))}{\ln(1+\theta/d)} .
```
They increase, giving the first assertion. All extended lines are nonnegative at one. Only the last has intercept zero.

For the second assertion, at a fractional position $s$ in an interval of length $t$ in units of $`\beta'`$, the fraction of the vertical drop from node $j$ is
```math
              F_j(s,t)=\ln(1+s/j)/\ln(1+t/j).
```
This is nonincreasing in $j$ for $`0\le s\le t`$. It is the fraction of the integral of $`1/(j+u)`$ over $`[0,t]`$ taken on $`[0,s]`$. Increasing $j$ gives an increasing ratio of the new integrand to the old. This proves the comparison between consecutive full intervals. For the last pair, the drop on the preceding interval up to $`1-\beta'`$ is $`F_{d-1}(\theta,1)=g-d`$. Thus $`h(1-\beta')=1`$, and the two intervals truncated to length $`\theta`$ have equal drops. Apply the same comparison with $`t=\theta`$. Above $`1-\beta'`$ use monotonicity. Up to $`\beta'`$ use the flat initial segment.

Now multiply all the heights by $`1-\kappa`$ with $`\kappa\gt0`$ small. Use the corresponding lines with scaled intercepts and slopes. They can be replaced by nonnegative **rational** constants, maintaining slope zero on the constant line, positive slopes on the others and just the last intercept zero. Indeed all lines with positive slope stay above the flat line near zero under sufficiently small perturbations, and on the remaining compact interval the changes are uniformly small. Write $H$ for their minimum, extended continuously to zero. By continuity of $G$ below one choose $`\beta',\kappa`$, rational approximations and a fixed $`\xi\gt0`$ so that
```math
 \begin{aligned}
 H(x)-H(\min(1,x+\beta'))&\le 1-\kappa/2,\\[0pt]
 H(\beta'+\xi)&\gt G(\beta)-1-\varepsilon/2,
                  \qquad \beta'+\xi\lt1 .
 \end{aligned}
```
All these choices are fixed for the reduction. Arbitrarily small positive $`\varepsilon`$ suffice.

For a line $`a_i-c_i\ln x`$ use positive even length within two of $`c_i\ln m`$, in particular length two for the flat line. Give each positive-intercept line probability comparable to $`m^{-a_i}`$, with the final line getting all the remaining probability. A list of length $N$ suffices by taking $a$ large. One may round the probabilities down to powers of two by integer comparisons and compute lengths to additive constant precision by a series for $`\ln 2`$, since $m$ is a power of two. This takes polynomial time and gives
```math
                 W(x)\asymp m^{-H(x)}
                 \qquad(\xi\le x\le1)
```
with constants independent of $m$. For these $x$ the positive term of the synthetic sign bound dominates the negative term by the slack in the first inequality. For $`x\lt\xi`$, monotonicity bounds the entire negative charge by
```math
      O((\log m)/m)\,W(\beta'+\xi)=o(m^{-G(\beta)+\varepsilon}) .
```
The probability of rank failure fits the same allowance. The length-two weight is of order $`m^{-H(0)}`$ and costs another factor $`1/m`$ on returning. Each other length grows like a positive multiple of $`\ln m`$ and the pairing estimate is superpolynomially small.

## Paying for selection and transferring the gap

The raw **coefficients** are visible. The mean calculation alone would not bound a chooser that reads them. Use the [uniform menu and two moment bounds](when-two-local-bits-can-use-a-printed-parity-of-the-whole-block.md#uniformity-after-the-formula-is-read) as follows.

Fix the early rows and private word. Include every dense parity on the cells, every choice of up to two common positions from the base compiler, every choice of up to two allowed affine expressions on the cells and all two-bit tables. This includes all actual selections up to constants and relabeling, even if the gate rule depends on the coefficients. The number of possible descriptions is $`2^{O(m^2+\log L)}`$ for length bound $L$ polynomial in $m$. Fix the list of lengths and the positions of the base slots independently of the polynomials. Coefficient signs can affect which literals occur.

For each description do the following.

* If a common intermediate of a single share or the schedule appears in a mixed correction, freeze its polynomial. If local vertices are used, freeze just their $v$ polynomials. In the latter case the products of share equalities and their XOR prefixes are evaluated from **final share values**. They require no other polynomial intermediate. At each address subtract the conditional expectation of the sign over the other polynomials. The centered terms are independent through $K$ addresses by interpolation. This is why freezing intermediate values of the one observed type was necessary.
* In the local case the lower bound on this conditional expectation obtained by averaging the hit estimates depends on the frozen polynomials only through $u$. In particular the comparison on a tie holds for any observed multiplier and the cross estimate has removed both multipliers. The weighted sum of these lower estimates lies in $`[-1,1]`$. Apply the same limited-independence comparison to it over the frozen $v$ polynomials. In the other cases the conditional lower bound is already zero.

For any fixed large $C$ take $`a\ge(2C+20)\lceil\log_2 m\rceil`$, increasing it for the length list if necessary. For each centered average, deviation by $`m^{-C}`$ costs probability at most $`(2Km^C/\sqrt N)^K`$. This pays for the entire menu twice, including the correct reservations of the early rows. Thus the synthetic separation probability is at most $`1/2+o(m^{-G(\beta)+\varepsilon})`$ below half. At or above half it is at most $`1/2+4/m+o(1/m)`$. There the real per-print guarantee of excess $`5/m`$ still gives an inverse polynomial gap after paying at most $`(1/2+5/m)(1/m+2^{1-m})`$ for rank failure.

Apply the [one-row search reduction](when-two-local-bits-can-use-a-printed-parity-of-the-whole-block.md#acquiring-the-private-word-from-the-gap). Partition the gap by the exact two or fewer physical positions of the correction. Replace one unobserved answer per address bit in succession. For the contributing step, try all $`2^{a+2}`$ or fewer guesses for the address without the challenge and the observed early values. Recompile for each challenge row with the polynomials fixed. All late values, **including the share circuits**, can be computed from a guessed address. Compare both readings of the same cut on both formal candidates. If the selected set changes, score zero for this part of the partition. The difference of the two indicators divided by two predicts the challenge parity in signed mean on an inverse polynomial fraction of the freezes. The [Goldreich–Levin list](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4) and verification recover the unique source. [Valiant–Vazirani isolation](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=4) and deterministic extensions then give randomized polynomial SAT search. The chooser is clocked even on exceptional calls. Only verification on the original source accepts. This argument counts all guesses, fresh masks, printed gates and dummy evaluations.

## Checks and limit

The [half-size reader](../experiments/hiding_the_positions_of_an_even_walk_in_a_public_array.py) found all 112 paths in a scrambled 13,848-position input with 61,966 proper clauses. Both words passed all clauses. At all 16 field points the direct and compiled walk agreed. On all 255 nonempty diagonal differences the minimum excess was $`7/128`$, counting padded draws. One physical print realizes one difference. The other differences test the bank. Enumerating all walks of lengths two and four at four and eight vertices reproduced both the hidden-share and direct-membership signs.

The [three-position paths](../experiments/changing_the_length_of_the_single_printed_xor.py) recovered 92 terminals on each of two proper formulas with eight vertices. Both used all permitted nonempty removals at this small size. The [exact counts](../experiments/the_noise_exponents_of_a_short_printed_parity.py) include discarded draws, by expanding the signed generating function of the removed count up to the support bound. The program used independent draws at these small sizes.

| Input | Clauses | Changed diagonal mask | Excess at $`\eta=17/32`$ | Excess at $`\eta=5/8`$ |
|---|---:|---:|---:|---:|
| Product | 42,038 | 64 | $`83340071799/2251799813685248`$ | $`-264108999/137438953472`$ |
| Walk | 60,254 | 156 | $`21037682656959/4503599627370496`$ | $`474137895/68719476736`$ |

On the first input increasing the removal rate reverses the sign. The smaller rate succeeds at **every** nonempty change set on these eight vertices. Thus an asymptotic margin for truncation does not license an arbitrary rate at a fixed size. The 554,800 floating comparisons of the piecewise profile are diagnostics only.

[ChangingEveryOtherMaskAtOnePublicSite](../lean/ChangingEveryOtherMaskAtOnePublicSite.lean) verifies the ordinary level sum, final charge and matching inequality in `chain`, `last` and `half`. In the sum use $`A_j=p_jz_j^s`$ and the stated $`B_j`$, setting all terms past the ordinary levels to zero. The interpolation, Fourier argument, hidden walk implementation and search transfer remain handwritten. Clean replay at `a0afa61cb` passed the following checks. Lean 4.19 at trust zero reported only `propext`, `Classical.choice` and `Quot.sound`.

```sh
python3 -B experiments/hiding_the_positions_of_an_even_walk_in_a_public_array.py
python3 -B experiments/the_noise_exponents_of_a_short_printed_parity.py
python3 -B experiments/changing_the_length_of_the_single_printed_xor.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/ChangingEveryOtherMaskAtOnePublicSite.lean
```

The cited results supply the small-bias masks, character calculation and list recovery. I leave priority open. The tool here prices an added parity path by the support of its intermediate positions. Even a polynomially cheap path can make the local correction depend on linearly many **original** positions after substitution. The operation on all proper exactly-two inputs without those paths, and hence BIAS, remains open.

The [protected implementation](how-to-hide-one-walk-step-on-the-actual-public-positions.md) extends the rate calculation to every fixed correction size by changing the share circuit. The [address-rank test](getting-square-root-advantage-from-unsatisfied-dummy-prefixes.md) gives a complementary restriction on the raw inputs. A fixed logarithmic rank bound already permits an inverse polynomial advantage. Here the address length in the reverse implication has a multiplier chosen after the **specified power** of the advantage, as in the menu bound.
