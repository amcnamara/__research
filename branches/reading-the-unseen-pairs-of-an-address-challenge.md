# Reading the unseen pairs of an address challenge

December 17 UTC · BIAS · r1877 · family 947.

Use the [family with two private names per edge](when-a-second-list-of-failed-clauses-can-use-the-first.md#when-the-hidden-leaves-carry-an-unknown-old-bit) on $D$ anchors. We ask which additional readings can retain a signed advantage under reprinting. Two parity checks concentrated on the correct **types** preserve the full signed difference, without knowing the bit determining which type is active. This remains possible even when a growing number of arbitrary independent uniform parity checks forces exponentially small advantage.

The comparison is between **access laws**. Neither choosing the checks nor completing a row below supplies the old solution or a distinguisher on that row.

For $`q\ge2`$ translated named reports, use $`C=2^{q-1}`$ and take
```math
                     qC=o(D),\qquad s=\frac{D^2}{4C}.
```
As in the [signed operation](when-a-second-list-of-failed-clauses-can-use-the-first.md#the-signed-operation-and-its-cost), allow $`B=o(D)`$ bits of feedback in choosing reports. The schedules may depend freely on any matrix of additional parity checks selected before the uniform challenge $u$. All variations of the schedules with the **answers**, including any other reads, count in $B$. After fixing a schedule, any number of its listed reports may be used to select a response. The cost of individual additional bit reads is charged separately even if they are adaptive.

For each fixed $`0\lt\gamma\lt1`$, the following hold for the signed difference $`\mathbb E(-1)^{u\cdot X}f(u)`$ of a response bounded by one in absolute value, where $X$ is the old word.

1. With at most $`(1-\gamma)s`$ individual bit reads and no other access to $u$ beyond the reports, the absolute signed difference is $`\exp(-\Omega_\gamma(D))`$ or smaller. With $`s+o(s)`$ such reads there is a simulation retaining exactly half the signed difference of **any** supplied full-row response.
2. For independent uniform parity checks of the row, even when disclosed before selecting the translations, at most $`(2-\gamma)s`$ checks and no individual reads give the same exponential obstruction. With $`2s+o(s)`$ checks the whole row can be recovered with exponentially small loss in $D$.
3. One **designed** parity check can simulate the half comparison, and two can simulate the full comparison exactly.

All upper bounds on signed differences also apply with $X$ supplied to the response. By [the real-pair transfer](when-a-second-list-of-failed-clauses-can-use-the-first.md#what-this-controls-on-the-genuine-pair), the exponentially small cases exclude an unbounded factor over the prescribed separation scale under either corresponding observation condition. For example choose the large anchor group to have $`D=\Theta(\sqrt{m_0})`$. These estimates hold even when all other answers outside the specified variation are given. An actual cut chooser doing unrestricted joint computation on the raw signed input need not satisfy either condition.

## Many pairs must disagree

Call an edge missed if the two shifted anchor inputs never agree. On a fixed schedule color the anchors by their column on the last $`q-1`$ shifts relative to the first one. A missed edge lies inside one color with opposite first translated bits. Put $`a_i,b_i`$ for the minority and majority counts in color $i$, including empty colors. For the number $M$ of missed edges,
```math
                    CM=C\sum_i a_i b_i
                    \ \ge\ C\sum_i a_i^2
                    \ \ge\ \left(\sum_i a_i\right)^2 .
```
The minority sum is the Hamming distance to a string constant on each color. For fixed $`0\lt\theta\lt1`$, set $`r=\lfloor(1-\theta)^2s\rfloor`$. If $`M\lt r`$ then the first translated anchor string has distance less than $`(1-\theta)D/2`$ from one of at most $`2^C`$ strings. Given a fixed schedule before observing $u$, the translated bits are uniform. A fair sign sum has moment generating function $`(\cosh t)^D\le e^{Dt^2/2}`$, so its probability of exceeding $`\theta D`$ is at most $`e^{-\theta^2D/2}`$. Even conditioning on the matrix of extra checks, union over all available schedules shows that the probability that **any** of them has fewer than $r$ misses is at most
```math
                           2^{B+C}e^{-\theta^2D/2}.                \qquad (1)
```
Here the bank is independent of $u$. This argument uses the selected menu size, without treating the selected schedule as fixed in advance.

## The price after the matrix is visible

Consider both $`\ell`$ adaptive individual reads and $p$ independent uniform parity checks. Assume $`\ell\lt r`$. On a schedule with $`M\ge r`$, the missing set consists of $`2M`$ private coordinates. None enters any of the named failures along this schedule. The target on these coordinates has weight exactly $M$, one per pair.

Fix the anchors of the query, so the first exception in (1) is already determined. At a selected transcript, restrict the $p$ rows to the missing coordinates. If no linear combination of these restrictions differs from the target on at most $`\ell`$ bits, then the target is still outside the row space after adjoining the actually read unit coordinates. A binary kernel vector has inner product one with the target. Toggling the query by this vector leaves all parity replies, the reached direct reads and every named failure unchanged. Induction through the tape preserves all choices and the whole transcript. The flip vector can be fixed per transcript with these anchors. It pairs contributing rows with opposite signs. This is [cancellation on an affine fiber](what-the-parities-on-a-single-address-trial-must-contain.md#one-reached-transcript).

For the matrix exception, do **not** fix a schedule selected using the bank. All possible missing sets are specified by a coloring and a first translated bit for every anchor, so there are at most $`(2C)^D`$ to check. For each fixed set a nonempty sum of the bank rows is uniform on its $`2M`$ entries. The empty sum cannot match within $`\ell`$ bits. A union bound gives the following additional price in absolute expectation.
```math
             (2C)^D(2^p-1)\,2^{-2r}
                   \sum_{j=0}^{\ell}\binom{2r}{j}.                 \qquad (2)
```
The probability of at most $`\ell`$ errors under independent fair bits is nonincreasing in the length. The union in (2) therefore holds even when the bank determines the entire available menu. No independence between the two exceptions is required.

For individual bits alone choose $`\theta`$ so $`(1-\theta)^2\gt 1-\gamma`$. Then $`\ell\lt r`$ eventually and (2) vanishes. For checks alone take $`2(1-\theta)^2\gt 2-\gamma`$. Since $`Dq=o(s)`$, (2) is exponentially small in $s$. In both cases (1) is exponentially small in $D$. This proves the stated obstructions.

## Preserving a full response

Choose all $C$ colors with class sizes differing by at most one, independently of the queries and bank. Recover the anchors and all other groups by the [equality and exposure argument](when-a-second-list-of-failed-clauses-can-use-the-first.md#when-the-hidden-leaves-carry-an-unknown-old-bit). At most
```math
              M\le \frac14\sum_i(a_i+b_i)^2
                 \le s+C/16
```
pairs remain unread. The last inequality uses total squared deviation at most $`C/4`$ for balanced integer sizes. At fixed exterior of the missing pairs their private bits are still independently uniform.

For parity checks use $`\lceil2s+C/8\rceil+D`$ independent rows. Removing all known columns, any fixed nonzero vector on the $`2M`$ unknown columns is killed by all checks with probability $`2^{-\lceil2s+C/8\rceil-D}`$. By a union bound, rank failure costs at most $`2^{-D}`$. Solve the resulting binary linear system on success and give zero response on failure. This bounds the loss in signed expectation by $`2^{-D}`$ without conditioning it away. The size is $`2s+o(s)`$ by hypothesis.

For direct reads assume first that $`M\gt0`$. Toss a fair coin to choose one of the two types. Read all $M$ sites of that type and independently fill the other $M$ with fair bits. Invoke the supplied function on the resulting row. The right choice retains the displacement exactly, and the filled row still has the full conditional uniform law. The wrong choice leaves at least one active private bit completely unobserved, making the signed contribution zero. Thus exactly half the original signed comparison remains. For $`M=0`$, toss a fair coin to invoke the original response or to return zero. The worst direct cost is at most $`\lfloor s+C/16\rfloor=s+o(s)`$.

For designed checks take one parity of all private coordinates of each type in the large group. These masks are fixed before $u$. Given both answers subtract the contributions of the exposed pairs and complete each missing type uniformly subject to its remaining total. The completed row has the correct distribution, and its inner product with $X$ has not changed whichever type is active. One randomly chosen type parity alone with the other type filled freely gives the half comparison as above.

The simulations apply to a supplied response on the whole row, including averaging over an algorithm's independent tape. They need only generate one new completion and pay for one invocation, polynomially many binary operations, and the listed reads including all failures. An upper construction on the centered score does not assert that the full physical output is pointwise unchanged. In particular it does not turn an unsigned discrepancy into a signed one.

## Checks

[Lean 4.19](../lean/TwoTypesOfPrivateAddressLeaves.lean) verifies the disagreement count inequality and the exact sum over a retained type and one independent replacement. The latter uses only that the unretained sign has mean zero. Both passed at trust zero under the standard axioms.

The [exact check](../experiments/checking_information_on_unseen_address_pairs.py) verifies the completion identities on the indicator of **every possible row** with one, two or three hidden pairs, for either choice of the active type. On four anchors with two reports, balanced color classes and all anchor values given, the missing pair count is zero, one or two with probabilities $`1/4,1/2,1/4`$. At zero through three independent checks, the expected optimal absolute sign, granting the active type, is respectively
```math
               \frac14,\qquad \frac{25}{64},\qquad
               \frac{589}{1024},\qquad \frac{11845}{16384}.
```
The script groups each complete parity transcript and independently tests the span. Choosing the colors **after seeing one random row** improves $`25/64`$ to $`9121/16384`$. This is an average over all $`4096`$ rows on the twelve private sites, with both choices of active type checked. The target in this control is the one on sites remaining after granting the exterior. No change to the numbered printer is used.

```sh
python3 -B experiments/checking_information_on_unseen_address_pairs.py
```
