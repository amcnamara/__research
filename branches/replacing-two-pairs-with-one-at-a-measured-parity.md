# Replacing two pairs with one at a measured parity

December 17, 2026. BIAS, family 947, r1882. The [adaptive determinant](choosing-a-new-occurrence-order-after-the-earlier-signs-are-known.md) could use the last four continuation values directly. Here we test a change on **all** remaining coefficients of a polynomial by linear algebra on six entries. This avoids needing the true word or a list of coherent continuations when proposing the change.

On the same two signed inputs, a fixed ordering at the occurrences needs exactly **one** other label specified at a time in the first case, **two** in the second. This minimum is for the local operation defined below. Ignoring cancellation would miss a valid step. Both successful sequences compute the measured parity. There is no general bound here on the cost of finding or completing a sequence.

## The address coefficient

Use the [literal rows](when-a-determinant-has-the-right-signed-mean-at-the-true-address.md#the-observable-and-the-hidden-word) of the old proper uniquely satisfiable formula, with $N$ occurrences. Use a field of odd prime order. Work in dimension $`2N`$ with the clause coordinates first and a second unit vector $`u_i`$ per occurrence last. Write $`\pi`$ for a permutation cycling all occurrences within each name. For the measured binary row $P$ choose signs $`s_i`$ with product $`(-1)^{d-1+P_j}`$ on the $d$ occurrences of each name $j$. At occurrence $i$ write the four vectors in order
```math
             a=R_i(0),\qquad b=u_i,\qquad
             c=R_i(1),\qquad d=s_i u_{\pi(i)}.
```
From now on $d$ in a list of four denotes the fourth vector. Write juxtaposition for exterior product. Give the two pairs $`ab,cd`$ a **common** label $`z_i`$. Put $`\omega_i=ab+cd`$, $`\rho_i=abcd`$ and take the top exterior coefficient
```math
  Q(z)=\left[\prod_i(1+z_i ab)(1+z_i cd)\right]_{\mathrm{top}}
      =\mathrm{Pf}\left(\sum_i z_i\omega_i\right).                 \qquad (1)
```
On the right a pair $`uv`$ represents $`uv^\top-vu^\top`$ for column vectors. This uses the [linear matroid matching polynomial as described by Eiben, Koana and Wahlström](https://theoretics.episciences.org/16626/pdf#page=36). In (1) each choice of pairs contributes its determinant with the product of its labels. For example, expand the top divided power of the skew form over the rationals, where a simple pair squares to zero. The identity has integral coefficients and therefore reduces modulo the prime without any division by a factorial.

For the coefficient of $`\prod_i z_i`$, each position uses one pair. Covering the name coordinates without repetition forces each name to take its first pairs everywhere or its second pairs everywhere. The cycle sign cancels the $`(-1)^{d-1}`$ in the product over that name of size $d$. Moving the name vectors behind the clause vectors gives an overall sign $`(-1)^{N(N-1)/2}`$. The clause determinant is one on the unique word $X$ and zero on every other word. Thus after removing the overall sign the answer is exactly
```math
                              (-1)^{P\cdot X}.
```
The difficulty is the coefficient selection. Direct evaluation of (1) includes terms using two pairs at some labels and none at others.

## Local operation and its cost

At a current occurrence take the six pair coordinates in the order $`ab,ac,ad,bc,bd,cd`$. In these coordinates write $`w=(1,0,0,0,0,1)`$. Permissible replacements are products of two linear combinations of **these four vectors**, with coordinates $y$ satisfying
```math
                     f(y)=y_1 y_6-y_2 y_5+y_3 y_4=0 .             \qquad (2)
```
Necessity follows by expansion of the minors of two rows. For sufficiency write the six entries into a skew four-by-four matrix. At a nonzero entry $`(i,j)`$, wedge rows $`i,j`$ and divide by that entry. Equation (2) gives precisely the original six entries. Zero also decomposes.

Choose some other remaining labels $G$. Require exactly one pair at the current label and at every label in $G$. Leave all other labels free as polynomial variables. Test whether substituting $y$ for $w$ preserves this entire coefficient polynomial. The tested map $`L_G`$ on six entries is linear. A valid step satisfies
```math
                      y-w\in\ker L_G,\qquad f(y)=0 .               \qquad (3)
```
If successful, keep the two rows of the replacement, multiply the running factor by their signed pivot determinant, and pass all other rows to the quotient by their span. If the rows are dependent the output coefficient is zero. The labels in $G$ are still ordinary remaining labels at the next step. A choice of replacement must be independent of the remaining polynomial variables. Condition (3) preserves the desired coefficient by extracting all remaining first powers. Replacing the two rows by any other factorization of the same nonzero pair has the same effect.

Define the cost of a sequence as the largest $`|G|`$ it uses. This cost counts neither how many candidate sets are tried nor the time to select the sequence. Both matter separately. The following test applies to a proposed set of logarithmic size.

Take a prime of polynomial magnitude greater than $`4N`$. Each coordinate of $`L_G`$ can be evaluated by Pfaffians and at most $`2^{|G|+1}`$ sign choices. Substitute a single basis pair for the current position and take the first power there and at the specified labels by the odd part in each variable. Each degree is at most two. This uses field operations even if the evaluation matrix is singular.

The span of these evaluation rows has dimension at most six. As long as a sampled span is smaller than the true coefficient span, some linear combination zero on the samples has a nonzero polynomial of degree at most $N$. A fresh evaluation outside its zero set increases the rank. Sampling each variable independently from a set of at least $`2N`$ field elements gives probability at least one half of such an increase, by the elementary polynomial root bound. Use a power of two of suitable size for an exact coin clock. Six batches of $l$ draws miss full rank with probability at most $`6\cdot 2^{-l}`$ by testing for at least one increase per batch until completion. The same argument works conditionally on past choices. Search the six field coordinates for a solution of (3) in polynomial time.

Consequently a uniform polynomial strategy finding complete sequences of logarithmic cost with inverse-polynomial probability over the challenges and its own coins would suffice. Choose $l$ to make the total probability of erroneous ranks smaller than a quarter of that success probability, using a polynomial cap on the number of attempts. Charge any error as minus one, and abstain with zero on a failed attempt to finish the entire strategy. A successful exact computation has the correct sign on every unique old input. Thus a polynomially noticeable signed mean survives, sufficient by the [genuine measured-row comparison](when-a-determinant-has-the-right-signed-mean-at-the-true-address.md#the-observable-and-the-hidden-word). All computations must remain clocked off promise, and the outer search verifies candidates as before. The missing hypothesis is that such a strategy works across the isolated sources. Even the existence of a short successful sequence for each source would not alone give the strategy.

## Fast simultaneous tests at one other label

The [comparison code](../experiments/pricing_an_extra_label_on_a_measured_pfaffian.py) uses one inverse at a point to produce evaluation rows for **every** current site $j$ and every choice of at most one other label $k$. Write $E$ for the exterior product on the left in (1) before extracting the top part. At a nonsingular sampled skew matrix $M$, the top part of $E$ times an ordered list of vectors, divided by $`\mathrm{Pf}(M)`$, is the Pfaffian of their pairings by $`-M^{-1}`$. One can check this after a change of basis to unit two-by-two skew blocks. On basis vectors only complete pairs contribute and both sides give the sign of the ordering. Multilinearity handles general vectors.

For the probe at position $j$ with basis pair $v$, multiply $E$ by
```math
 \left(v-z_j v\omega_j\right)
 \left(\omega_k-2z_k\rho_k\right),                                \qquad (4)
```
omitting the second factor when there is no other label. Indeed the inverse of the local product at $j$ is $`1-z_j\omega_j+z_j^2\rho_j`$. Multiplying this by $v$ kills the last term. At $k$ the same calculation uses $`\omega_k^2=2\rho_k`$. Thus (4) is the desired probe, scaled by the common nonzero Pfaffian when using the pairings. Lists of length at most eight suffice. Samples at singular matrices can be skipped for a **lower bound** on rank. The finite code compares these formulas to direct Pfaffians. Its successful steps are also verified separately, without relying on probabilistic upper bounds on rank.

## A sharp comparison at a real measurement

Use the same [two signed inputs](choosing-a-new-occurrence-order-after-the-earlier-signs-are-known.md#on-the-same-printed-input) and the same layout dictionary. Their seven old clauses on three names admit respectively just the words 1 and 2 with the first bit low. The recovered mask is 2. Use the field modulo 101, clauses in lexicographic signed order with the three names in order, occurrences numbered from zero, and these successors.
```math
          (18,7,8,0,19,11,12,4,5,6,16,14,3,10,17,9,1,20,15,13,2).
```
The three cycles have length seven. Apply each measured sign at the first occurrence of its name.

**Lower bound.** At the first step, $`ac`$ and $`bd`$ contribute zero, since every other pair uses one vector of each kind. The evaluation rows have rank four for every first site, even with any one additional label specified. Hence the only possible replacements have coordinates
```math
                           (1,t,0,0,1/t,1)
```
with $`t\ne0`$, by (2). It suffices to test $`t=1`$. A common scaling of all clause coordinates by $r$ and name coordinates by $`1/r`$ preserves all original pairs and changes $t$ by the factor $`r^2`$. We may use an algebraic closure for this lower bound. At the next site the induced transformation on the six coordinates has the same scaling on the two same-kind entries and fixes $w$ and (2). Taking a quotient by the first pair commutes with the change up to a choice of basis. The same polynomial identities are tested.

For every one of the 420 ordered choices of first and second position, the second test with **no** extra label has rank six on both prints. With one extra label there are $`21\cdot20\cdot19=7980`$ possibilities. The rows computed by (4) give the following certificate counts.

| Forced word | Rank six | Rank five already excluding | Valid second replacement |
| --- | ---: | ---: | ---: |
| 1 | 7806 | 160 | 14 |
| 2 | 7826 | 154 | 0 |

Here rank five in the middle column means five independent rows suffice to exclude. If $v$ spans their null line and $`v_1+v_6=f(v)=0`$, then
```math
               f(w+tv)=1+t(v_1+v_6)+t^2 f(v)=1
```
for every scalar. The calculation is unchanged in any field extension of characteristic 101. For the last column the code verifies an actual solution of (3) at each exceptional triple. [Lean](../lean/WhenAPairedOccurrenceCanBeReplaced.lean) checks the necessary pair equation, the null-line refusal and invariance under reciprocal scaling. The ranks are finite modular calculations.

**Attainment.** The same routine tries a start at occurrence 6, then if necessary a restart at 3 followed by 12 specifying 13 and 14. These starting replacements have $`t=1`$. Subsequent choices test the lines in a sampled null basis. They need not find every available replacement. For word 1 the first two positions are 6 and 11, the latter specifying 9. For word 2 the restart works and only the step at 12 needs two other labels. The code prints both full sequences of 21 replacements.

Each difference $`y-w`$ used here is a simple pair or, at a starting replacement, the sum of the two same-kind pairs. The check treats the latter terms separately and tries both arms for each specified label. After quotienting by the prescribed rows, consider the remaining pairs, **allowing** the selection of both or neither at any label. Delete pairs dependent modulo already chosen rows. Insufficient total rank precludes a basis. If removing a pair drops rank below the required dimension, include it and continue. When needed branch on taking a pair or removing it. This certifies the absence of any contributing determinant in all but one check of the two successful sequences.

At position 14 of the second sequence, ten residual pairs on ten coordinates admit exactly two bases of five pairs. Their zero-based positions are
```math
                         (0,3,4,7,8),\qquad (0,3,4,7,9).
```
The complete check of $`\binom{10}{5}=252`$ choices gives determinants 1 and 100. Both use the same label monomial, so the difference vanishes. Treating the two arms as carrying distinct labels would lose this step.

The final factors are 1 and 100. The reader computes the trial from the recovered clauses and measured mask before the previous four-entry calculation. It uses neither that calculation nor the old word to select a sequence. With agreement on signed site 422125 in the same diagonal correction, the new predictions give $`17/32`$ separation of the actual pair versus $`1/2`$ after substituting the measured bit on each of the two 4,614,862-clause prints. The earlier three split results per input are replayed separately.

This distinguishes local replacement costs for a specified order and representation. The seven-clause truth table itself can be read directly. The computation supplies neither a bound on the cost under reordering nor a general algorithm for obtaining a signed advantage.

## Allowing a different exact label for each summand

For the same print forcing word 2, enlarge the permitted difference in (3) to
```math
       y-w\in\sum_{|G|\le 1}\ker L_G .
```
Each term separately leaves the all-first-powers coefficient unchanged. The sum can be computed by the same polynomial test, with one span for each choice. More generally a proposed polynomial list of sets of logarithmic size also works. This enlargement opens 16 previously blocked starts of length two. **No such start extends to length three**, even over an algebraic closure of the field of order 101. Thus if the cost of a step is now the maximum set size per summand, the full sequence still needs and attains cost two.

Here is the [finite check](../experiments/combining_two_corrections_to_one_measured_pfaffian.py). At a first position all the null spaces are the same two-dimensional space as before. Normalize the first choice as before. Of the 420 ordered second choices, the sums of **sampled** null spaces have dimensions zero, one, two in respectively 296, 108, 16 cases. These contain the sums of the actual null spaces. Every contributing direction is either $`ac`$ or $`bd`$ in the local pair coordinates. Only dimension two allows (2). In all 16 such cases both directions work separately with different other labels. The check verifies both arms of each of the 32 witnesses by the previous rank pruning. The entire possible family of second choices is therefore
```math
             y(t)=(1,t,0,0,1/t,1),\qquad t\ne0 .
```

At a third site, keep one draw of all the remaining variables fixed and one set $G$. Compute a row on the six coordinates at the third site as in (4), undoing the normalization by the sampled Pfaffian and multiplying by the second pivot determinant. This gives exactly the row from **before** contracting the second site with $`y(t)`$ inserted there. In particular, despite possible changes in pivot coordinates, multiplying the row by $t$ gives
```math
                       A + t B + t^2 C .
```
Interpolate this row at $`1,2,3`$. Skip the draw if one of the three matrices is singular. The interpolated identity itself holds even where a matrix would be singular, since the row before contraction is linear in $`y(t)`$. A degenerate second pair would give zero total coefficient, already ruled out by its preservation. The code also compares interpolated rows at 43 with direct probes.

For each third site and each $G$ form the homogeneous linear equations
```math
             A v_j+B v_{j+1}+C v_{j+2}=0,\qquad j=0,1,2
```
for all used draws, in five six-vectors. For any nonzero scalar $t$ and any actual null vector $v$ at that scalar, $`v_j=t^{j-2}v`$ solves these equations. Hence the projection of the solution space onto $`v_2`$ contains every possible direction, including at exceptional scalars. This remains true after extending the field since taking the null space and projecting commute with extension. Sum those projected spaces over all $G$, so that even summands coming from different scalars are allowed in this upper bound.

Of $`16\cdot19=304`$ third choices, 296 give zero space and eight give one direction with $`v_1+v_6=f(v)=0`$ in the six-coordinate numbering of (2). None changes the value one in (2). This calculation uses finite field row reductions in Python. Only the single-line refusal uses the earlier Lean identity. It concerns a fixed representation and the cost of getting the same measured sign. It leaves other changes of labels and the unrestricted comparison open.
