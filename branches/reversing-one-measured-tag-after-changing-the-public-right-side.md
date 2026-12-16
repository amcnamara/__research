# What changing one hash bit must do to a measured mask label

December 16, 2026. QBIAS, family 947. Suppose a public reversible reader already beats chance by inverse polynomial on the [original forced histories](one-witness-from-the-average-over-forced-histories.md#one-activated-input). Can we get the signal by preparing a complicated common state and using simple changes for different right sides?

A change can fail completely at a prescribed bit. Yet many bits must make large changes, even with a common initial operation of unbounded complexity. This test uses the **same reader in both directions**, with arbitrary workspace. It controls the response to a change of the active constants. It does not bound general polynomial computation.

* For any source with $`W=2^{\Omega(n)}`$ solutions, at some public coefficients, changing a bounded number of active bits requires $`W^{1-o(1)}`$ possible mask-label changes in **each** odd power block above the linear one. The test below quantifies coverage by lists, even after adapting to the public matrix.
* On a linear-size padding of **any** satisfiable source, the changes on about half the blocks together need affine dimension $`\Omega(n\log^2 n)`$. This applies to the propagation of single-bit Pauli operators inside the circuit. It permits arbitrary Clifford processing and charges non-Clifford rotations in the affected part. The padding gets its own hash.
* An affine solver illustrates the limit. For fixed coefficients the linear block can change by just one fixed vector, even when the cubic block changes in $`W/2`$ ways. The favorable solver is uniform and efficient, so the necessary propagation is affordable in that case.

## Two physical readings

Use $n$ used source names, $`q=2^{\lceil\log_2(n+2)\rceil}`$, $`t=\max(3,\lfloor 1+\log_2 n\rfloor^2-1)`$. Use the original field of binary dimension $l$ and tags
```math
              E(x)=(1,x,x^3,\ldots,x^{2t-1}).
```
Let $S$ be the satisfying words. Fix the width bits, active matrix $H$ of $m$ rows, and all inactive rows with their constants. Keep the active constants $`b\in\mathbb F_2^m`$ uniform. The bucket $`S_b`$ comprises the words with $`Hx=b`$.

Grant the [single inverse and mask calculation](what-one-inverse-at-the-original-forced-hash-recovers.md#charging-the-original-seed). With $`1\le |S_b|\le t`$, let $`A_b`$ be the set of all odd sums of tags in this bucket and $`w_b`$ its force probability under a fresh question. Then $`w_b|A_b|=1`$. Else set both to zero, counting no success there. For the small buckets the mask conditions are linear, so at $`b,b'`$ using the very same **external** uniform mask, the joint force probability is at least $`w_b w_{b'}`$. Polarity does not affect forcing.

The reader receives the whole public problem. Keep basis inputs as controls, copying into reversible work as necessary. Let $`V_b`$ be the whole Walsh transform experiment, including the forward computation of the answer, its phase corrected by the polarity, and the inverse. Use new internal mask and polarity wires with Walsh gates before and after the phase experiment. Its first column on clean outputs is the Walsh transform of the polarity-corrected mean response over masks. Write
```math
 \alpha_b(a)=\langle a,0|V_b|0\rangle,\qquad
 P_b=\sum_{a\in A_b}|\alpha_b(a)|^2,\qquad p=\mathbb E_b w_b P_b .
```
For a fixed external history there is no need to recognize $`A_b`$. Measure the clean flag and mask label, decode the putative odd support and check a word on the original clauses and rows. Members of $`A_b`$ pass. In the proof $`P_b`$ only counts these outcomes.

Let $D$ be the size of any nonempty set of changes. Independently sample two uniform elements of this set and take their XOR $s$. The set may use the fixed fields but not $b$. After a clean measured return, keep the measured label in place. Apply $`V_b^*`$, change the active right side, then apply $`V_{b+s}`$. Measure and check again. For $`b'=b+s`$ the transition entry is
```math
 T_{a'a}=\langle a',0|V_{b'}V_b^*|a,0\rangle .
```
All work is used between these factors. Copy the first measurement out and uncompute any checks on its basis value before starting the transition. This uses three complete experiments including three reader calls, three adjoints, all input construction, and polynomial-time checks. Selection of changes here is an analysis of the circuit. An algorithm would also pay for computing the set and sampling it. For a prescribed efficiently indexed list one can use a power-of-two length and a fixed number of coins. The numerical lower bound uses both forced events under the original shared mask. The experiment need not know whether they hold. The double return itself only helps **after** the first bias.

For $`s\ne0`$, choose any excluded set of changes $`a+a'`$ depending on the fixed fields and $s$. Let $e$ be the expectation over $`b,s`$ of the number of excluded pairs in $`A_b\times A_{b'}`$, multiplied by $`w_b w_{b'}`$, taking zero at $`s=0`$. Let $J$ count the joint probability of both forces and both measured outcomes in the indicated sets, with $`s\ne0`$ and outside the exclusion. Then
```math
                    pJ\ \ge\ (p^2-p/D-e)_+^2.                  \qquad (1)
```

Indeed with $`\Pi_b`$ the indicated clean projection put $`v_b=w_b V_b^*\Pi_b V_b|0\rangle`$. The mean of $`\langle v_{b'},v_b\rangle`$ is the mean squared norm of the average over changes of $v$ at a uniform center. It is at least $`p^2`$ by testing against the initial vector and using convexity. Equal changes cost at most $`p/D`$. An excluded pair in the expansion costs at most its weight since the three matrix entries have modulus at most one. On the rest, bound the absolute sum using Cauchy with factors
```math
     \sqrt{w_b w_{b'}}|\alpha_b(a) T_{a'a}|,
     \qquad \sqrt{w_b w_{b'}}|\alpha_{b'}(a')|.
```
The first mean sum of squares is at most $J$. The second is at most $p$ by $`w_b|A_b|\le1`$. [TwoMaskReadouts](../lean/TwoMaskReadouts.lean) checks the common-center step, the weight cancellation and the summation.

## Why there is enough mass

Let $`\delta`$ be a positive inverse-polynomial signed mean conditional on force, $P$ the probability of force. Grant the original $`3/(32q)\le P\le18/q`$, width weights at most $`5/q`$ and the bound $`\min(\mu,6/\mu)`$ on forcing at a width with $`\mu=W2^{-m}`$. Take the band
```math
               \delta/4096\le\mu\le4096/\delta .
```
Outside, two geometric sums cost at most $`70\delta/(4096q)`$. At more than $t$ survivors the lost mass is at most $`2^{1-t}`$ by tag independence. Together this costs less than $`\delta P/2`$ eventually. On counted histories the signed mean with zero contribution off force has absolute value at most $`\sqrt{w_b P_b}`$ at fixed $b$, by the parent character argument.

Write $`p_*`$ for the average of $p$ over fixed fields **conditional on this band**, whose width-law mass is $B$. Cauchy gives $`B p_*\ge\delta^2P/4`$ and $`B/P=O(1+\log(1/\delta))`$. In particular $`p_*`$ is inverse polynomial. Conditional on the band the probability of fixed fields with $`p\ge p_*/2`$ is at least $`p_*/2`$.

For any rule choosing the set of changes with $`D\ge8/p_*`$, suppose the mean exclusion cost on the band is negligible, meaning smaller than every inverse polynomial. By Markov, fields with $`e\gt p_*^2/16`$ cost negligible mass. On the remaining fields with $`p\ge p_*/2`$, (1) gives $`J\ge p^3/4`$. Thus there are inverse-polynomially many such fields in probability, and the double event has inverse-polynomial probability conditional on the first force. More precisely the remaining mean of $p$, counting zero elsewhere on the band, is at least $`p_*/3`$, so the conditional probability is
```math
                \Omega\left(\frac{\delta^6}{(1+\log(1/\delta))^2}\right)
```
by Jensen. This is a test of a necessary behavior. It supplies no way to recognize these fields.

## One nonlinear block on the unmodified source

Assume $`W=2^{\Omega(n)}`$. Allow all changes of at most a fixed number of active bits. For any fixed $`\eta\gt0`$, in **each** odd exponent $d$ from three to $`2t-1`$ exclude any list of at most $`W^{1-\eta}`$ possible values of the $d$ block of $`a+a'`$. The union has negligible mean cost. The lists may depend on $H$ but must be common across $b$.

To prove it, fix nonzero $s$ and $d$. Draw independent $`b,c`$ at the same matrix. Consider a collision at this block between some allowed pairs of labels at $`b,b+s`$ and $`c,c+s`$, without any lists. There are four odd subsets. Append to each of their words the two binary indicators for which pair it is in. Count repetitions as separate rows. Each row has an additional mark specifying whether its side was shifted. Let the resulting augmented rows, **without** the mark, have binary rank $r$.

Choose a row basis. Write $A$ for the binary matrix expressing all rows in that basis. The first indicator column lies in the column space of $A$. So does the mark vector. Indeed a coordinate of $s$ is one, and the corresponding coordinate of $`(H,b,c)`$ evaluated on each augmented row gives that mark. The two columns have dot product one by oddness. Thus $`A^\top A\ne0`$, the [Gram test](../lean/TwoMaskReadouts.lean).

If $`y_i`$ are the field words on the basis rows, the collision requires
```math
                        \sum_j\big(\sum_i A_{ji} y_i\big)^d=0.
```
A nonzero diagonal of the Gram matrix gives a pure $d$-th power coefficient. A nonzero off-diagonal gives a nonzero coefficient of $`y_i^{d-1}y_{i'}`$ since $d$ is odd and larger than one. Thus the polynomial is nonzero. [Schwartz–Zippel, Theorem 9.2](https://www.cs.cmu.edu/afs/cs.cmu.edu/academic/class/15850-f18/www/scribes/lec09.pdf#page=2) gives at most $`d W^{r-1}`$ choices even before imposing rank or requiring the dependent words to be legal.

There are at most $`4t`$ rows and $`2^{O(t^2)}`$ choices of lengths, indicators, marks, basis rows and coefficient matrices. For each assignment of actual rank $r$ the equations on the basis rows cost exactly $`2^{-mr}`$ over $`H,b,c`$. Thus the collision probability is at most
```math
                 2^{O(t^2)}\max(1,\mu)^{4t}/W.
```
For fixed fields let $`u_z`$ be the chance over $b$ that some allowed pair realizes value $z$ in this block. The expectation of $`\sum_z u_z^2`$ is at most the displayed collision bound times $`2^{2t}`$, since a collision can be counted once per distinct common value. Apply Cauchy to any adaptive list of the stated size. The resulting bound $`W^{-\eta/2}2^{O(t^2+t\log(1/\delta))}`$ is exponentially small, even summed over all the exponents and the polynomially many possible shifts. This bounds the mean of $e$ since the weights cancel the full pair counts. No randomness assumption on the solution set is used.

## A joint test after padding

Take any proper bounded-occurrence source. Add independent signed triples on which a specified parity is imposed, using four proper clauses per triple. We may first add one or two fixed-size proper components with a unique solution to adjust the number of sites modulo three. For example pin all three bits by the seven wrong-pattern clauses, and if necessary pin one further site by all four completions of the wrong literal with two old sites of that component. Repeating disjoint components of size four gives either residue. Take total size $`n=4^j-1`$ large enough that the free translation subspace $R$ from the added parity triples has dimension $`h\ge 0.60n`$. The least such size is linear in the original size up to an additive constant. Every name occurs, degrees remain bounded, and satisfiability is unchanged. Here $`l=n+1`$. Use every tag block with
```math
                 d=7,11,15,\ldots,\quad d\le2t-1,
                 \qquad M=l\cdot\#\{\text{these blocks}\}.
```
For any fixed $H$ and nonzero shift $s$, **even one chosen from the matrix**, the cost for these blocks to fall in any given affine subspace of codimension $c$ is at most
```math
                       2^{-c}+2t\,2^{l/2-h}.                    \qquad (2)
```
All the other fixed fields are allowed in choosing the subspace.

Indeed average additionally over translation $`u\in R`$ of all words and update $b$ to $`b+Hu`$. This preserves uniformity. Translation bijects both buckets to the new ones and preserves their sizes. On counted pairs the odd subsets index the labels uniquely. Fix two such subsets before translation and combine their words in one list $`x_i`$. Its length is even and $`v=\sum_i x_i`$ is nonzero since $`Hv=s`$.

Every nontrivial character of the projection of the change has exponent given by the absolute trace of
```math
                   \sum_d \lambda_d \sum_i (u+x_i)^d
```
for some field coefficients, by nondegeneracy of the trace pairing. Let $d$ now be the largest exponent used. The top power cancels. The coefficient at $`d-2`$ is $`\lambda_d v^2\ne0`$ since $`\binom d2`$ is odd. Under the trace an even power can be halved by square rooting its coefficient. The power $`d-1`$ thus drops below $`d-2`$, and no other term can affect that leading odd power. Add any linear character of $u$. The [Weil bound, Theorem 4](https://arxiv.org/pdf/1910.05894#page=5) now gives absolute sum at most $`2t\,2^{l/2}`$ on the full field. Expand the indicator of $R$ using its annihilator, whose normalized coefficients sum to one, and divide by $`2^h`$. Expanding the affine subspace indicator in the same way proves (2). Average over the original labels with weights $`w_b w_{b+s}`$.

## A consequence for single input bits

Put the controlled experiment on one register of right sides, $`V=\bigoplus_b V_b`$. The operator
```math
                         L_i=V X_i V^*
```
changes one bit of the right side between readings. Products implement the corresponding XORs without resetting work. Even an arbitrary right factor of $V$ commuting with the tested flips drops out. This includes a complicated common change of basis. We use **operator norm** for approximating $`L_i`$. A small normalized trace error can contain the whole clean input.

Fix a positive constant $`0\lt\alpha\lt1`$. On the band $`m=\Theta(n)`$ in both tests. Choose a fixed positive integer $a$ large enough that $`\binom{\lceil n^\alpha\rceil}{a}\ge8/p_*`$ for all sufficiently large sizes, using the inverse-polynomial guarantee. Given a purported set of $`\lceil n^\alpha\rceil`$ easy bits, take all weight-$a$ changes on it as the set of size $D$. Thus $s$ uses at most $`2a`$ bits. If no such set exists choose any set of this size. At a single bit a restriction on changes means that **every** nonzero computational matrix entry of an approximating operator satisfies it, on all inputs and work. The following hold on fixed fields of at least inverse-polynomial probability, with all but fewer than $`\lceil n^\alpha\rceil`$ of the bits requiring the indicated costs.

* In the unmodified test take a particular nonlinear power. Fewer than $`\lceil n^\alpha\rceil`$ bits can each have a list of size at most $`W^{1/(4a)}`$ for that block. Even allowing a different choice of an easy block per bit costs at most a factor $t$ in the exceptional bit count, or use a smaller $`\alpha`$ first.
* In the padding test fewer than $`\lceil n^\alpha\rceil`$ bits can each have changes on the selected blocks contained in an affine space of dimension at most $`M/(4a)`$.

For either assertion require approximation error at most $`p_*^2/(100a)`$. Indeed in the product, the lists add as sets and their sizes multiply at worst. Affine dimensions add at worst. This excludes all approximate paths using lists of size $`W^{1/2}`$ or affine spaces of dimension $`M/2`$, respectively. The norm error in the product is at most $`(1+p_*^2/(100a))^{2a}-1\le p_*^2/25`$. On each measured starting state the true probability of reaching outside the specified support is bounded by the square of this error. This contradicts $`J\ge p^3/4`$ on the good fixed fields from (1). To apply the argument to all exceptional sets at once, at each fixed field choose one offending set if any, together with its approximants, before seeing $b$. The exclusions may depend on the whole rule. Neither proof needs a union bound over the lists.

For example, in a Clifford circuit with arbitrary rotations about Pauli strings, propagation from $`X_i`$ starts with one Pauli. A Clifford conjugates all terms by a binary linear transformation of their Pauli labels up to phases. A rotation can add at most its one axis to the space of differences. An axis commuting with every current term adds nothing. The mask positions changed by a Pauli term are a linear projection of that term's label. Thus in the padding test $`\Omega(n\log^2 n)`$ axes must contribute to the propagation at almost every bit at some fixed fields. The same rotations can serve many bits. There is no multiplication of this count by the number of bits.

For a different example, suppose $`V=K U R_0`$, with $K$ an arbitrary Clifford and $`R_0`$ commuting with all tested flips. Suppose $U$ consists of single-qubit gates and a constant depth $`d\ge1`$ of disjoint controlled sign layers of arbitrary arity on $N$ wires. Use [Anshu, Dong, Ou and Yao, Lemma 3.5](https://arxiv.org/pdf/2410.06499v4#page=17) with parameter $`\lceil\log_2^2 N\rceil`$ on the degree-one operator. The error in approximating the unitary there is negligible, so the conjugation error is negligible by the triangle inequality. The approximated conjugate has Pauli degree $`O_d(N^{1-3^{-d}}\log N)`$. If $`N=O(n^{1+\epsilon})`$ for $`(1+\epsilon)(1-3^{-d})\lt1`$, this uses at most $`2^{o(n)}`$ Pauli terms by counting subsets of sites and Pauli choices. The final Clifford preserves that count, though it can increase the degree. This contradicts the unmodified test. This restricted comparison grants all fixed-field computation, but any dependence on the active constants has to respect the factorization. The circuit on the full printed input need not respect the wire bound.

## Physical checks and limits

The [replay](../experiments/returning_a_second_public_tag_after_one_measured_label.py) uses a six-name affine source with eight words and a 2,087-name activation body. It contracts all 256 equally sized evaluation classes of the 65-bit mask, widths one through four including a dependent row, and checks 480 numbered trials. It votes among the actual survivors, breaking ties by the first. Scanning those words is charged and only a small control. On a work qubit prepare Hadamard, eighth-root phase, Hadamard and flip the output according to the vote corrected for polarity. Compare adding a $Z$ **before** the preparation if the right side has odd parity. The prepared states agree exactly. At width three all buckets are singleton. Both first clean rates are $`1/2`$. Yet the probability of both clean verified returns at one fixed bit flip changes from $`1/2`$ to zero. For uniform independent changes among all eight, excluding equality, the respective joint masses are $`7/16`$ and $`3/16`$, both above $`9/128`$ in (1). Incorrectly keeping only clean intermediate work would give $`7/64`$ for both.

For a positive public comparison use just disjoint parity triples. At the width equal to the dimension of their affine space, Gaussian elimination gives one word when the restriction is bijective. This has probability $`\prod_{i=1}^{m}(1-2^{-i})`$ over the rows, bounded below by a positive constant. Answer exactly on that event and fairly elsewhere, at a polynomial reversible clock including the rank test, verification, sign and inverse. This gives constant conditional correlation by the width and force prices. For fixed successful rows the change of word is a constant nonzero vector $v$ at any fixed nonzero shift. The cubic change $`v^3+v^2x+vx^2`$ is two-to-one on the affine space since its linear part has kernel $`\{0,v\}`$ there on differences. This explains the full exponent in the list test and why it cannot include the linear block.

At 15 names, the explicit independent rows in the replay give one linear change and 512 cubic changes on 1,024 right sides. The selected higher blocks have affine rank 93 out of 96. At 63 names the sample of 1,536 right sides already has affine rank 1,024 out of 1,024. These are exact rank checks of the affine solver using the actual field, without a large activation print.

The single-bit condition concerns the reader with one measured mask return undone. It is compatible with polynomial preprocessing of a genuine survivor when available. It does not construct the first such survivor on unrestricted sources or exclude polynomial-time quantum readers.
