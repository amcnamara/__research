# Where short sums of common changes start paying for a public cut

December 16, 2026. BIAS, family 947, r1871.

A correction may read just **one varying cell** and one public bit identical in the two words. On the difficult full-distance law a common bit giving the parity of order $`k\ln k`$ diagonal changes already buys inverse-polynomial advantage, even if the coefficient in that order is arbitrarily small. If every added parity involves $`o(k\ln k)`$ changes, every fixed number of correction positions still faces the search reduction. The law has order $`k^2`$ sites.

## Input, guarantee and limits

Start with [one protected block](the-exact-price-of-seeing-changes-on-a-fixed-set-of-public-vertices.md) at full alphabet. Use $`m=2^k`$ initial names, $`N=d=2^{\lceil\log_2 k^2\rceil}`$, $`r=2k`$, $`\alpha=r/N`$, $`D=\ln(1/\alpha)`$. Keep the same high address rank, all protected computations and the promise of two distinct genuine words at maximum diagonal distance $r$. Those assumptions are for the performance guarantee. The reader has a deterministic polynomial clock on all inputs.

In the common part of that print are signed literals $`D_i`$ indicating whether diagonal cell $`X_i`$ changes. Only array cells vary between the two words. Extend with any polynomial-size predetermined set of XORs of the $`D_i`$, constants and copies. Every new position, including each prefix, must itself equal a parity on at most $b$ original change literals, up to a constant, as a formal linear form. The menu and any relabelling in the hard family are fixed from the dimensions, independently of the random coefficient letters. For the time implication use efficiently constructible menus. All new gates count, have unique extensions, and may be signed and shuffled along with the entire print. The general upper comparison permits arbitrary such menus. For attainment we exhibit specific menus. The formulas remain proper ternaries. This differs from the earlier [paths of varying diagonals](how-much-of-the-public-diagonal-must-one-xor-read.md).

Write $G$ for twice the separation probability minus one. Use an arbitrary parity on every physical position, plus an arbitrary table on at most $h$ selected positions, with $`h\ge2`$ fixed. Put $`H=h-1`$. Here are upper bounds on the ideal law with an independent displacement of weight $r$, and on simultaneous formal choices after seeing the clauses as specified below. They are attained in the indicated asymptotic sense **on every promised input** in the corresponding extended family by a uniform chooser getting just numbered clauses and the number of positions.

1. If $`b=o((N/r)\ln k)`$, the upper bound is smaller than every inverse power of $m$.
2. For $`b\sim c(N/r)\ln k`$ and $`0\lt 2Hc\lt 1`$, the optimal rate is
```math
                     G=m^{\,2\log_2(2Hc)+o(1)} .                   \qquad (1)
```
3. For $`b\sim c(N/r)\ln k`$, suppose $J$ is the least positive integer with $`2Jc\gt 1`$, $`J\le H`$ and $`2(J-1)c\lt 1`$. The optimal bias is $`(h-J+o(1))\alpha`$.
4. At any of the boundaries $`1\le J\le H`$, take $`2Jbr/N=D+x+o(1)`$ for fixed real $x$. Then
```math
           G=\alpha\left(\max\{h-J-1,h-J-e^{-x}\}+o(1)\right).    \qquad (2)
```
At the last boundary $`J=H`$ with $`x\le0`$, the zero leading term admits the finer comparison
```math
                            \ln G=(x+o(1))\,r/D .                   \qquad (3)
```
The powers in (1) and (3) describe optimal **positive** bias. In particular (3) allows gains larger than any fixed inverse power of $m$ for large $k$. Use a polynomial-time width schedule, and fix which side of a boundary is claimed for the achieving construction. We do not need a real advice string to implement the reader.

The [actual-input implication](the-exact-price-of-seeing-changes-on-a-fixed-set-of-public-vertices.md#allowing-the-chooser-to-see-the-formulas) concerns an additive inverse polynomial **above the upper bounds**. It produces verified randomized SAT search from any uniform chooser with such an improvement on every promised actual input. It does not unconditionally bound time on an individual two-word formula. For example in case 1 the implication already holds for any inverse-polynomial advantage. The positive results in cases 2 through 4 apply to changed prints. Appending a common gate changes the costs of substituting a small table back into the original problem.

## Why an off-diagonal can cost just one hit

Let $P$ be the polynomial of degree at most two obtained by applying the returned linear part to the array $`vv^\top`$. All common terms cancel between endpoints. Fix the initial bits on the $q$ visible sites from the [protected inspection argument](the-exact-price-of-seeing-changes-on-a-fixed-set-of-public-vertices.md#information-available-in-an-actual-printed-gate), with $`q\le4h`$. Ignore all newly added positions in counting these sites. Denote the visible string by $a$. For each character $S$ of the outside bits $z$, let $`g_a(S)`$ be the normalized Fourier coefficient there of $`(-1)^{P(a,z)}`$.

Select one varying cell $A$ used in the table. Sum $`|g_a(S)g_{a+e_i}(S)|`$ over all $a$ and all single flips $i$ changing $A$. At each fixed $S$ this costs at most $`\sum_a g_a(S)^2`$. For a loop use the arithmetic mean of squares. For an edge, fix all visible bits except its two ends. Write $`u,v,w,y`$ for the four coefficients in binary order. The desired inequality is
```math
                   2|y|(|v|+|w|)\le u^2+v^2+w^2+y^2 .              \qquad (4)
```
If any of the last three inputs vanishes this is immediate. Otherwise $`u^2=y^2`$, so use the sum of two squares.

Here is the reason for the equality. Absorb $S$ into each of the four phases. The square of the sum of a phase is the sum of its autocorrelations over all translations. At any fixed translation the four derivatives have the same outside linear part, since $P$ is quadratic. If that part is nonzero every autocorrelation vanishes. Otherwise the four derivative signs are constant in the outside bits, and they multiply to one since the derivative exponent is affine in the two fixed ends. A phase with nonzero sum cannot be taken to its negative by a translation. Thus the last three signs are positive, hence also the first. This proves equality term by term. This is consistent with the standard affine Walsh support of a quadratic phase in [Carlet, Sections 6.2.1 and 6.2.2](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf#page=286).

[Lean](../lean/OneChargePerQuadraticCell.lean) proves (4) from the finite translation and derivative laws, including the autocorrelation step. The three surviving corners alone are not enough without the derivative hypothesis. On visible bits $s$ and $t$ the cubic phase exponent $`(1+s)(1+t)z_1`$ gives precisely $`(0,1,1,1)`$ at zero frequency, increasing the charge by a factor of $`4/3`$. This check concerns the parity part after substitution, independently of the arbitrary table.

## A finite envelope for arbitrary menus

Let $j$ be the number of added positions read by the table and $`\ell`$ the number of varying positions read. We have $`j+\ell\le h`$. If $`\ell=0`$, use the ordinary bound $`\mu_0=-\min_w K_r^N(w)/\binom Nr`$. Otherwise put $`n=N-q`$ and use
```math
 \begin{aligned}
 C_i(w)&=\frac{[z^{r-i}](1-z)^w(1+z)^{n-w}}{\binom Nr},\\[0pt]
 H_{i,s}(w)&=\max_{0\le u\le n,\ |u-w|\le s}|C_i(u)|,\\[0pt]
 L_j(w)&=q|C_1(w)|+\ell\sum_{s=1}^j\binom js H_{1,sb}(w).
 \end{aligned}
```
Then
```math
 G\ \le\ \min\left\{\mu_0+\ell\alpha,\space
 \max_{0\le w\le n}
 \left[-C_0(w)+L_j(w)+
  2^j\sum_{i=2}^{q}\binom qi H_{i,jb}(w)\right]\right\}.         \qquad (5)
```

For the first inequality, on the event that every inspected varying cell stays fixed the table makes no difference. Multiply the linear-part sign product by this event's indicator. It is the average of the sign products after adding all subsets of those cells to the linear part, so its expectation is at least $`-\mu_0`$. On the complementary event lose at most its probability. Each inspected loop changes with probability $`\alpha`$, and an off-diagonal changes with probability half the chance at least one of its ends is hit, hence at most $`\alpha`$.

For the second inequality, keep the inspection argument on $q$ sites with the ordered hit pattern there. Conditional on the frozen data, visible bits and this pattern, the **old** inspected values can be averaged independently of the outside initial string and the particular outside displacement, by the protected share bijection. The added readings are known parities of the displacement. Treat them as $j$ Boolean inputs. For each fixed visible hit pattern, the conditional table sign product is a function of these inputs bounded in absolute value by one, with every Walsh coefficient bounded by one. This remains true for dependent inputs by defining the table on all strings. At no visible hit the function is identically one. The parity of the displacement associated with a subset of the $j$ inputs has outside weight at most $b$ times its size.

Expanding in outside characters, averaging over the uniform outside initial string equates the character at the two ends. For a prescribed visible flip set $U$ of size $i$, the term at character $S$ has coefficient $`g_a(S)g_{a+1_U}(S)`$. Its remaining signed sum is a combination of the $`C_i(|S\triangle T|)`$, with $T$ the outside parity just described. The probability of this particular visible pattern is included in $`C_i`$. Thus the no-hit term pays $`C_0(|S|)g_a(S)^2`$. For a single hit, only the full subset can use more than $`(j-1)b`$ outside sites when $`j\gt 0`$. To use (4), distinguish the empty subset.

Where a single flip changes none of the varying cells, the table product is exactly one. Its empty Walsh coefficient remains one. Charge the empty subset on **all** $q$ flips by the arithmetic mean of squares. Every nonempty subset has zero coefficient for an unchanged table argument vector. For these subsets, sum (4) over the $`\ell`$ varying cells, allowing multiple charges at once if necessary. This gives exactly $`L_j`$. For multiple hits use the arithmetic mean of squares on all patterns and subsets. Parseval on $z$ completes (5).

## Evaluating the envelope

All numbers of inspected bits stay bounded. By reflection take $`0\le w\le n/2`$ and set $`t=1-2w/n`$. We use two estimates, uniform for each fixed $`t_0\gt 0`$.

* For $`t\ge t_0`$,
```math
 C_i(w)=(1+o(1))\alpha^i t^{r-i}\exp(O_{t_0}(1-t)).
```
Indeed the probability of a fixed pattern is $`(r)_i(N-r)_{q-i}/(N)_q\sim\alpha^i`$, using falling factorials. Given that pattern, take the expected sign on sampling $`r-i`$ sites without replacement. For sample size $s$ write that expectation as $`Y_s`$. The ratios $`R_s=Y_s/Y_{s-1}`$ obey $`R_1=t`$ and
```math
                       R_{s+1}=t-\frac{s}{n-s}(1/R_s-t).
```
This follows by differentiating the generating polynomial. Induction gives $`0\le t-R_{s+1}\le C_{t_0}(s/n)(1-t)`$ through $r$. Indeed while $`R_s\ge t_0/2`$, $`1/R_s-t\le 2(2(1-t)+t-R_s)/t_0`$, and $`r/n\to0`$. Multiply the ratios and use $`r^2/n=O(1)`$.
* For $`t\le t_0`$, the absolute value is at most $`O_{t_0}(\alpha^i t_0^{r-i})`$. Pair opposite factors in the generating polynomial. The absolute coefficient of order $`s=r-i`$ is bounded by the corresponding coefficient of $`\exp(nz^2+nt_0z)`$, hence at most
```math
                 \frac{(nt_0)^s}{s!}\exp\left(\frac{s^2}{n t_0^2}\right).
```
Divide by $`\binom ns`$ and insert the pattern probability. The same estimate applies after a shift if the reflected new parameter is at most $`t_0`$.

For $`t\ge t_0`$ a shift of radius $u$ increases the reflected parameter by at most $`2u/n`$. Hence for all radii used here
```math
 \frac{H_{i,u}(w)}{C_0(w)}
      \le O_{t_0,h}(1)\alpha^i\exp(2ru/(nt)).
                                                               \qquad (6)
```
When $`t=1-o(1)`$, the prefactor may be taken as $`1+o(1)`$ by the first estimate, also for a shift to the left endpoint.

In case 1 the right side tends to zero for every $`i\ge1`$ and any fixed $`t_0`$, so (5) can only give positive bias from smaller parameters. There the second estimate with $`2t_0`$ applies even after shifts. Let $`t_0`$ be arbitrarily small. In case 2 take $`t_0\gt 2Hc`$ and apply (6) with $`u\le Hb`$. Again this entire interval costs no positive bias. Below it one can use any fixed upper parameter strictly above $`t_0`$, giving the upper rate in (1) by taking limits. Thus in case 3, fewer than $J$ controls contribute exponentially little. With $J$ or more, use the first bound in (5). Here $`\mu_0`$ is smaller than any inverse power of $m$ by the same estimates without a shift.

At the boundary in (2) the same reasoning handles $`j\lt J`$ and $`j\gt J`$. Take $`j=J`$. Write $`y=2rw/n`$, so $`2rJb/n=D+x+o(1)`$. Uniformly through $`0\le y\le 2D`$,
```math
       C_0(w)=(1+o(1))e^{-y},\qquad
       H_{1,Jb}(w)\le(1+o(1))\alpha
                         e^{-(y-D-x)_+}.
```
In this range the positive contribution to (5) matters only for $`y\ge D-O_h(1)`$, since all the first-hit terms are bounded by constants times $`\alpha`$. There the unshifted and shorter shifts are $`o(\alpha)`$, by the diverging gap $`D/J`$ to their maximum radius in these units. Multiple hits cost $`O_h(\alpha^2)`$. For $`y\gt 2D`$, all first-hit windows are $`o(\alpha)`$ by the same two estimates, and a negative $`C_0`$ is exponentially small. Thus the residual maximum divided by $`\alpha`$ is at most
```math
 \sup_{v\in\mathbb R} \left\{\ell e^{-(v-x)_+}-e^{-v}\right\}
       +o(1)=\max\{0,\ell-e^{-x}\}+o(1).
```
Combine with the option of using another control, leaving at most $`h-J-1`$ varying cells.

For (3) only $`x\lt 0`$ needs a further upper estimate. The only remaining candidate has $`j=H`$, $`\ell=1`$. If $`t\ge1+(x+\epsilon)/D`$ with $`0\lt \epsilon\lt -x`$, (6) bounds the longest first-hit term divided by $`C_0`$ by $`\exp(-\epsilon+o(1))`$, with all other terms negligible. Below that threshold, every shifted parameter is at most $`1+(x+\epsilon+o(1))/D`$ since $`D/r=o(1/D)`$. The two estimates give the stated upper bound after sending $`\epsilon`$ to zero.

## Implementing a polynomial menu

Fix $`1\le J\le H`$, with $`b\sim c(N/r)\ln k`$ for $`c\gt 0`$. We first describe a random subset $B$ of mean size just below $`Jb`$. Split it in sorted order into at most $J$ pieces, each of size at most $b$. If too large, answer by a fair parity. The uniform average of that answer on distinct words has zero bias. Otherwise use the parity $`W_B=\sum_{i\in B}D_i`$ as a function of at most $J$ table arguments.

For $t$ a dyadic parameter in $`(0,1]`$, bounded away from zero, take field size $Q$ a power of two between $N$ and $`N^2`$. Include site $i$ if a uniform degree-below-$L$ polynomial evaluated there, in the fixed binary chart, has value less than $`Qp`$, where
```math
    p=\frac1Q\left\lfloor Q\frac{Jb-\lfloor k^{3/4}\rfloor}{N}\right\rfloor,
   \qquad L=\left\lceil C\frac{k}{1+\lfloor\log_2 k\rfloor}\right\rceil .
```
Clip these parameters to valid ranges at small sizes, in particular $`L\le r`$. Distinct evaluations are independent through $L$ sites by Vandermonde interpolation. Use the same explicit binary towers as for the source, rounding the field degree up to the next power of two if needed. With $`C=16(2+\lceil\log_2(1+\lceil1/t\rceil)\rceil)`$ the entire list of $`Q^L=m^{O(1)}`$ polynomials is printable. Include paths for **every** seed within capacity. The reader samples its seed by fair bits. The number of printed paths matters even for repeated masks.

We justify the needed precision. [The elementary symmetric polynomial comparison](https://theoryofcomputing.org/articles/v016a017/v016a017.pdf#page=5) motivates truncating products under limited independence. Here we only need the following elementary bound. If $Y$ consists of at most $r$ specified sites and $`a=|Y\cap B|`$, then uniformly for $`|u|\le\max(1+1/t,t^{-2}-1)`$,
```math
        \left|\mathbb E(1+u)^a-(1+pu)^{|Y|}\right|
        \le 2(1+|u|)^r\binom rL p^L .
```
Indeed terms through degree $`L-1`$ agree. The rest have total absolute value at most $`(1+|u|)^r`$ on the event of at least $L$ successes, bounded by a union over $L$ sites under either law. Since $`rp=O(\ln k)`$, the right side is exponentially small in $k$ by $`\binom rL p^L\le(erp/L)^L`$ and our choice of $C$.

For $`s=\lfloor k^{3/4}/2\rfloor\le L`$, compare factorial moments of the whole subset to get
```math
 \Pr(|B|\gt Jb)\le\frac{\binom Ns p^s}{\binom{Jb}s}
 \le\left(\frac{Np}{Jb-s}\right)^s
 \le\exp(-\Omega(\sqrt{k}/\ln k)).
```
By the product estimate at $`u=t^{-2}-1`$, $`\mathbb E t^{-2a}=k^{O(1)}`$. Cauchy–Schwarz now bounds even the lost expectation weighted by $`t^{-a}`$ by less than every inverse power of $k$. This relative calculation is needed when the desired gain already contains $`t^r`$.

## Choosing a correction on every actual pair

For cases 3 and 4 take $`t=1`$. Select $`\ell=h-J`$ independent uniform targets with replacement and form the parity $A$ of their diagonal names. Use
```math
                        \sum_{i\in B} X_i + A + A W_B .
```
The nonlinear table reads the targets and the common partial sums. For a fixed true changed set $Z$ of size $r$, the parity of target hits is odd with probability $`a=(1-(1-2\alpha)^\ell)/2`$. On such an event the result separates for every valid $B$, since $`W_B=|Z\cap B|\bmod 2`$. Otherwise the sign product is $`(-1)^{|Z\cap B|}`$. Thus up to less than every inverse power of $k$,
```math
                    G=a-(1-a)(1-2p)^r .
```
Here $`(1-2p)^r=\exp(-2rJb/N+o(1))`$. In case 3 it is $`o(\alpha)`$. At the boundary it is $`\alpha e^{-x}(1+o(1))`$. For $`x\le0`$ take one more common control in the layout and the same rule with one fewer target, if available. This proves (2) together with the fair alternative.

For (1) and (3) take $`J=H`$, one target $a$, and add independent parity terms on sites outside $`B\cup\{a\}`$, each with inclusion probability $`(1-t)/2`$. If the target is missed, averaging the extra terms gives sign $`(-1)^u t^{r-u}`$ for $`u=|Z\cap B|`$. If hit, the sign is $`-t^{r-1-u'}`$ for $`u'=|(Z\setminus\{a\})\cap B|`$, even when $B$ includes the target. By the estimates above, for every fixed $M$,
```math
 G=\alpha(t+(1-t)p)^{r-1}-
      (1-\alpha)(t-(1+t)p)^r+O_M(t^r k^{-M}).                    \qquad (7)
```
Set $`\rho=1/\lfloor\sqrt{1+\lfloor\log_2 k\rfloor}\rfloor`$. Use $`\sum_{i=r+1}^{N}1/i=D+O(1/r)`$ for $D$ in the computation below and round down to a dyadic of mesh at most $`1/k`$, with a positive minimum at small sizes. Take
```math
                         t=\min(1,2rp/(D+\rho)).
```
The log of the second principal term of (7) divided by the first is
```math
               D+\ln t - 2rp/t + O(p+rp^2+\alpha)
                          \ \le\ -\rho/2
```
for large enough $k$. In particular $`G\ge\alpha\rho t^r/4`$. In (1), $`t\to2Hc`$. In (3), $`t=1+(x+o(1))/D`$. These give the matching lower rates. Sampling uses polynomially many fair bits and has a fixed time cap. None of these calculations requires the latent initial vector or a way to sample words.

## What is recovered from the clauses

The [actual bank](../experiments/reading_short_sums_of_common_changes_on_a_signed_formula.py) uses one fresh XOR name at each step after the first element of a piece. The first element already has a name. Include $`k+1+i`$ direct copies of each $`D_i`$ with zero-based $i$, then copy every new intermediate, including those copies, once. Use the same padded two-input clauses for copies as in the original print. All aliases count toward input length. We deliberately spend these copies to communicate an ordering, fixed independently of the hard instance. All of these copies agree between the two words.

After arbitrary renaming and complementation, the [array incidence rule](../experiments/short_changes_on_all_signed_rows_of_the_public_walk.py) still applies. No array cell occurs in an added clause. Every new name occurs in a shortened binary clause and every new clause uses only non-array names. The [base and change rule](../experiments/using_one_visible_change_to_correct_the_diagonal.py) obtains each loop together with its signed change literal. Each such literal has exactly $`k+2+i`$ direct equality partners, up to complementation, counting the original copy. Indeed, in the original grammar it is a fresh XOR output. Along with its copy it appears in the loop guard and as input to products. Its two guard clauses have only the one sign of this literal, the product implications have no reverse implication, and the added three-name XORs give no two-name equality. The implementation counts equality partners on scopes with exactly the four forbidden settings of a padded equality or disequality. Padding for these copies comes from the first three initial names. The partners of the new copies are counted at those copies and do not change the count at the original. Sorting recovers $k$ and the fixed order.

Propagate signed formal sums from the original change literals through complete XOR scopes when two names are known. Every bank prefix is reached. There is no other route from two known names into the old circuit. In particular the only original complete XOR on each of these changes has its two other inputs at the latent outputs, and no complete XOR there involves two changes. The sign of a loop itself cancels when comparing the endpoints. The sign of a new control is absorbed into its table. Failure of a required count or lookup can be answered by a fair parity. The propagation adds at most the number of names, the table uses at most $h$ names, and even a false $k$ is bounded by the explicit copy counts. For a total callable implementation, decline improper or out-of-budget dimensions before running these steps. In particular no execution of the reader enumerates the producer's entire seed space.

For the converse after seeing the print, use exactly the [simultaneous estimates and registered row replacements](the-exact-price-of-seeing-changes-on-a-fixed-set-of-public-vertices.md#allowing-the-chooser-to-see-the-formulas). For clarity, an added control is no longer an observation to be protected by a free share. Its value at an address is evaluated from the resulting displacement. It enters only at that address once the polynomials are sampled. No new dependence across addresses was introduced. The frozen coefficient and row budget for old inspected names is unchanged. For the second bound in (5), first take absolute values of products of outside coefficients on each **individual** visible string $a$, with the changing-cell indicators on nonempty subsets in the single-hit term. Keep the no-hit term signed. This lower bound on the conditional mean sign product depends only on $a$ and the proposed effective parity. Its absolute value is bounded by $`1+2^h h`$ by Cauchy–Schwarz over outside characters and the pattern probabilities. Apply (4) only after averaging over $a$. For the first bound in (5) keep the conditional no-change indicator times the true ordinary sign at each $a$, and subtract the conditional chance of any observed cell changing. These terms also depend only on $a$ and the proposed parity. Their averages give the first comparison independently. The linear part still has only $`\binom{N+1}2`$ effective coefficients, and each new selected name takes $`O(\log m)`$ description bits. Thus the two concentration steps with $`2k^4`$ moments and the same union over $`2^{O_h(k^4)}`$ descriptions apply. One obtains (5) simultaneously up to $`2^{-\Omega(d)}`$ on suitable single prints with legal formal pairs of full displacement. For the actual-input implication, synthetic scoring still uses only the replaced row values, including to recompute the entire extension. The added positions are deterministic functions of these late values. They inspect no extra early chains. The same $`O(\log m)`$ guesses of row answers as bits, partition by inspected positions, weight for distinctness and polynomial-time list recovery therefore apply at any claimed inverse-polynomial additive improvement. Dead and shorter calls have zero weight. No acceptance test for the unique-source promise is used.

## Checks and scope

* [Bank and signed tests](../experiments/checking_the_public_cut_with_one_or_two_short_sum_controls.py), signed `6e4ee07c9`. With eight sites and two changes the reader obtains $`157/256`$ with one width-three control and also with two width-two controls. A tilted one-control run at width two obtains $`297/512`$. Each enumerates all 64 field seeds, targets and relevant noise bits, including the fair value for overflow on distinct words. The dormant print has zero successes. All 28 changed pairs give the same live price. The largest print has 63,306 names and 264,504 clauses. This is a reduced law.
* [Multiple targets and rounded parameters](../experiments/sharing_the_same_public_control_among_several_targets.py), signed `1a659199f` and `2688cfc13`. On a fresh signed permutation, two targets sharing two width-two sums attain $`345/512`$, counting 488 target collisions among the 3,904 in-cap choices. The variable-tilt routine was also run on that body.
* [Character and window test](../experiments/one_charge_for_each_off_diagonal_gate_in_a_public_mask.py), corrected at `4f9ee4078`. Checks 7,700 windows, 262,144 quadratic restrictions up to visible phases and the cubic failure. At $`k=128`$, $`h=2`$, $`b=165`$ the uniform fixed-size subset diagnostic gives $`G/\alpha=0.68346`$ against the rounded upper $`0.714274`$. This diagnostic enumerates no large physical bank. The initial finite calculation in `1a659199f` used the changing-cell price even on the unshifted term. The empty subset must pay for every flip, as in (5).
* Signed clean archive runs passed, including both finite Lean declarations at `65734d3e8` with Lean 4.19, trust zero and the standard axioms. The asymptotic argument and the transfer through the printer are handwritten. Independent review and priority are open. These checks settle no unrestricted search or class claim.

```sh
python3 -B experiments/checking_the_public_cut_with_one_or_two_short_sum_controls.py
python3 -B experiments/sharing_the_same_public_control_among_several_targets.py
python3 -B experiments/one_charge_for_each_off_diagonal_gate_in_a_public_mask.py
```
