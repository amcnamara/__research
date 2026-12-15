# Charging a forced parity to the next empty affine region

December 15, 2026. Family 947. This changes the [fixed-order experiment](the-forced-prefix-charge-for-odd-power-tags.md). Keep the hidden affine promise and the [public power tags](one-witness-from-the-average-over-forced-histories.md). The filter may inspect the entire circuit. It commits before seeing the test region in the initial experiment and before the fresh mask in the forced-bit score.

## Implication on inputs promised affine

Let $L$ be the padded circuit length and $n$ the number of original witness bits. Fix $`\alpha\gt0`$ and $`\delta\gt0`$. Suppose a polynomial-size randomized transformation returns a polynomial-size retention circuit and on **every** sufficiently large circuit whose satisfying set is nonempty affine and has at most $`L^\alpha`$ elements it achieves probability at least

```math
 \frac{2}{\alpha\log_2 L+1-\delta}
 \qquad (1)
```

that some satisfying word remains and a fresh uniform parity of the tags is constant on all survivors. Then $`\mathrm{NP}\subseteq\mathrm{P/poly}`$. The same holds with $n$ throughout the promise and the guarantee. For $`0\lt\alpha\lt1`$ even $`\delta=0`$ suffices. In particular the leading numerator $2$ agrees with the lower sampler of [the harmonic comparison](the-harmonic-cost-of-thinning-a-small-witness-set.md), which works on arbitrary small witness sets. No second-order equality with that sampler is asserted.

Only the linear recovery of the input bits from the tags is used in the upper bound. The odd powers contain the word itself in the first field symbol. More generally the word may be an affine function of the encoding, with polynomial-size encoding circuits available for evaluation. The statement concerns the occurrence of forcing. It does not supply a method to predict the bit or to find a retained witness.

[Ben Daniel, September 2026, Theorem 1.2](https://arxiv.org/pdf/2609.29302v1#page=2) treats singleton isolation at a particular logarithmic rate on small affine inputs. [Ben Daniel, ECCC TR26-201, Theorem 1.1](https://eccc.weizmann.ac.il/report/2026/201/download/#page=1) uses indistinguishability obfuscation in a singleton result for arbitrary positive inverse-logarithmic constants. Grant the [earlier regional comparison](random-prefixes-remove-the-list-price-in-affine-witness-isolation.md) without a cryptographic premise. Its fixed coordinate order gave leading numerator $3$ for injective tags and the refined fixed-order calculation gave $`2.632843\ldots`$ for odd powers. The new step allows fresh independent linear constraints from a publicly fixed list, and accounts for their dependence on earlier choices.

## The precommitted slots

Take $d$ free bits $u$ and a list of $m$ binary linear forms $`a_i`$ on those bits, with repetitions allowed. This list is chosen **before** the transformation. For each index $i$ prepare two source slots. On inputs of source description length $`\ell`$, pad each source's witness to length $`q=\ell`$, retaining a unique padded word on a positive slot and none on a negative slot. Form the circuit

```math
 H(u,x_1,\ldots,x_m)=\bigwedge_{i=1}^m H_{i,a_i\cdot u}(x_i),
 \qquad n=d+mq
```

before optional fixed-zero padding. The all-positive graph has exactly $`2^d`$ words, and is affine because

```math
 x_i=w_{i,0}+(a_i\cdot u)(w_{i,0}+w_{i,1})
```

for the two unique words in that pair. Each $u$ gives a distinct input. A constant form is harmless. Gate order, each form and both source slots are fully visible.

Choose a uniform depth from zero through $d$. For each step choose uniformly among list **indices** whose form is outside the span of the previous choices, then choose a fresh fair right side. The list will span. Equivalently run the full sequence and sample its depth. Every prefix is consistent. At depth $j$ it cuts out an affine region of dimension $`d-j`$. For each selected index prescribe $`a_i\cdot u=b_i`$ and designate slot $`(i,1-b_i)`$ for replacement by a negative source. Previously selected indices never recur.

The graph over this region is known from the $`2m-j`$ untouched slots alone, even if some unselected forms are already constant on the region. Each intermediate replacement fixes one more independent equation, preserving the nonempty affine promise. All designated slots negative makes the whole graph equal to the region. Nothing in the initial circuit needs to encode the actual choices of indices or right sides.

## Accounting for dependent forms

Use the [small-bias convention](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/bias.pdf#page=4) of Naor and Naor. For a uniform index the expectation of every nontrivial parity sign of its coefficient vector has absolute value at most $`\epsilon\lt1`$. In particular the list spans. Every linear subspace of the form space then gets its uniform mass up to additive error $`\epsilon`$. Indeed its indicator is the average of characters on the orthogonal subspace. This conclusion holds **simultaneously** for all subspaces, including one selected after inspecting the list.

Fix the entire initial graph, transformation coins and retained subset. Let $T$ be the set of retained free strings at a node of depth $`j\lt d`$. If $T$ is empty all subsequent contributions vanish. Otherwise define

```math
 D=d-j,\qquad p=2^{-D},\qquad
 r=\dim\mathop{\mathrm{span}}\nolimits(T-T).
```

The force probability $f$ is at most $`2^{-r}`$ since the encoded differences project linearly onto the free differences. Let $c$ be the chance an **unconditioned** list index is constant on $T$, and $v$ the chance its form lies in the preceding span. These are both subspace tests. Thus $`f\le c+\epsilon`$ and $`v\le p+\epsilon`$. Each dependent form is constant on $T$. If $h$ is the probability that the actual, independent next equation leaves no point of $T$, a constant form kills it on exactly one right side. Consequently

```math
 c=v+(1-v)2h,\qquad
 f\le (2-p)-(2-2p)(1-h)+2\epsilon .
 \qquad (2)
```

The second inequality uses $`h\le1/2`$. Directly bounding $f$ by $`2h`$ would be wrong. For example, when $`D=1`$ and both points survive, every independent next form splits them, although their force probability is one half.

At a live node give potential $`2-2^{j-d}`$, and at an empty node give zero. The next live potential is $`2-2p`$. Thus (2) charges the score to the present potential minus the **expected** next potential, with an additive error at most $`2\epsilon`$. At depth $d$ the score equals the potential. The sum over all depths is therefore at most $`2-2^{-d}+2d\epsilon`$. Divide by $`d+1`$ for the test score. With the complete list and the original affine bits as the encoding, equality holds for every nonempty retained set, since both subspace tests and the projected rank are then exact.

## How little bias the proof needs

There is also an error estimate **independent of depth**. The expected potential decrease is nonnegative at every node and $`2^{-r}\le1/|T|`$. Thus the actual positive error on a live node is at most $`\min(2\epsilon,1/|T|)`$. For each $`i\ge0`$, count visits to

```math
 2^i\le |T|\lt2^{i+1}.
```

The count of surviving strings never increases. Starting with the first visit, at $b$ further steps the conditional expected count is the first count times $`2^{-b}`$, even if the choice of form depended on the earlier history. Each current string agrees with the fresh right side with probability one half. After the terminal step use zero counts as an upper-bound convention. By Markov the expected number of visits, including the first, is at most $`\sum_{b\ge0}\min(1,2^{1-b})=3`$. Hence a second upper bound on the expected total is

```math
 2-2^{-d}+3\sum_{i\ge0}\min(2\epsilon,2^{-i})
 =2-2^{-d}+O(\epsilon\log(1/\epsilon))
```

as $`\epsilon\to0`$. Constant small bias therefore suffices for any fixed increase in the leading numerator. It does not establish the additive correction in (1) with a fixed nonzero bias.

## Constructing the list and charging the gates

For fixed target error one may choose $`O(d/\epsilon^2)`$ independent uniform forms and fix a good sample as advice by the exponential tail bound and a union bound over nonzero parities. Here are explicit costs for an alternative with a short circuit evaluating all the forms. We give details so that even a high-dimensional bank does not require a dense matrix in the **printed circuit**.

Choose an integer $`J\ge3`$. Let $h$ be the least integer at least two with $`2^h\ge J\lceil d/h\rceil`$. Pad the $d$ bits to whole field symbols over $`\mathbb F_{2^h}`$. Use these as polynomial coefficients in increasing degree. Evaluate on the entire field. Each nonzero word gives a nonzero polynomial that vanishes on at most a $`1/J`$ fraction of the evaluation points.

At each field symbol use the same $`N=8hJ^2`$ inner binary functionals with bias at most $`1/J`$. Here is a deterministic construction. For every nonzero $h$-bit vector $z$ let $`S_z`$ be its current sum of parity signs. At each step choose the functional minimizing

```math
 \sum_{z\ne0}\big(\tau^{S_z}+\tau^{-S_z}\big),
 \qquad \tau=1+1/J
```

after its addition. The average multiplier is $`(\tau+\tau^{-1})/2\le \exp(1/(2J^2))`$. But $`\ln\tau\ge1/J-1/(2J^2)`$, so even one $`|S_z|\ge N/J`$ at the end would exceed this iterated bound starting at $`2(2^h-1)`$, since $`N/(4J^2)=2h\gt\ln(2^{h+1})`$. Clear common denominators to compare integers of polynomial bit length. Brute-force field construction and all these comparisons cost polynomial time in $`d,J`$.

The final list consists of coefficient vectors of the binary output bits. Its bias is at most $`2/J`$. For $`J\le\mathrm{poly}(d)`$ we have $`h=O(\log(d+1))`$ and $`h 2^h=O(Jd)`$ by minimality. Thus $`m=O(J^3 d)`$. The program materializes the rows directly. For the circuit bound use additive evaluation, as in the [finite-field FFT comparison](https://www.math.clemson.edu/~sgao/papers/GM10.pdf). The following looser cost suffices.

For a flag of additive subspaces, the monic root polynomial of a subspace is a sum of powers $`X^{2^j}`$ with field coefficients. Start at $X$. To adjoin an independent direction $v$, replace $P$ by $`P(X)^2+P(v)P(X)`$, the product for the two cosets. Translating a subspace adds just a constant. Recursively reduce the polynomial modulo the monic root polynomials of the two half cosets. Each has at most $`h+2`$ terms, so long division takes at most $`O(h 2^h)`$ field operations per level across all nodes. At singletons the remainders are the values. This is $`O(h^2 2^h)`$ field operations with fixed multipliers, each using $`O(h^2)`$ binary gates. Inner products take $`O(mh)`$ more. All these values are internal gates, so the satisfying input graph is still the stated affine one.

With addressed gate lists and a pair of length $`\ell`$ source slots per index, the description length before padding is bounded by

```math
 O\left((m\ell+h^4 2^h+mh)\log(2+m\ell+h^4 2^h)\right).
```

For the occurrence of an arbitrary **fixed** leading gap, take $J$ a sufficiently large constant. This makes the input arity $`O_\mathrm{gap}(d\ell)`$ and the length at most this times a polylogarithmic factor. For large $d$ the scope requires a polynomial test on a known region, for example explicit unions as below. If one asks for a gap of order $`1/d^2`$, one can instead take $`J=\lceil d^3\rceil`$ for large $d$, with $`m=O(d^{10})`$. We charge the larger arity in that case. In particular an inverse-arity assertion does not follow by pretending that $`n=d`$.

The index and depth draws themselves require no exponential tables. Row reduction after each choice finds the eligible list. Uniform selection from a finite list by binary rejection takes fewer than two rounds on average. Truncating after $`O(\log((d+1)/\xi))`$ rounds per choice makes the total distribution error at most $`\xi`$ for any specified positive tolerance below one. The existence proof below fixes one sequence by averaging, so no exact bounded-bit sampler for those fractions is necessary.

## From the fee to the promise decision

Fix laws on unique and empty source circuits of a given length and sample all slots independently from the former. On the all-positive circuit the chosen path is independent of the filter, even though the list is completely visible. Thus the initial expected score on the path's region is bounded as above. Successively replace the designated slots by independent draws from the empty law, leaving all unused steps as identities. Keep the filter's random tape fixed along the comparison, permitting its actual output to change. The final regional score equals its score on the full surviving affine graph.

For $`d=O(\log\ell)`$, enumerate the known region on its free coordinates and evaluate the filter on every graph word there. Compute the rank of encoded differences for the exact score. For growing polynomial $d$ one may instead handle a union of polynomially many explicit affine systems. Intersect each with the known graph by elimination, enumerating and merging points up to a polynomial cap $B$. Above the cap the probability is at most $`1/B`$ by injectivity, so outputting zero loses at most this much. An inverse-polynomial margin permits that truncation. This larger-dimensional statement needs efficient evaluation on a region. It does not extend the enumeration argument to arbitrary pruning at large $d$.

For an inverse-polynomial increase in expected regional score, one step gains at least the increase divided by $d$. The regional evaluation needs no witness from the variable slot. Fix the chosen path, all other bytes, the untouched witnesses and the coins by averaging, including any coin realizing the dyadic score. These data have the same distribution on the two sides and are independent of the challenge. The varying slot is designated by the path, which is chosen independently of every slot's bytes. This gives a distinguisher in the direction of higher acceptance on empty instances. Grant [the finite minimax and promise transfer](random-prefixes-remove-the-list-price-in-affine-witness-isolation.md#from-a-gap-for-distributions-to-a-decider). For each distribution on pairs use its two marginals independently within the comparison. This gives nonuniform decision and then $`\mathrm{NP}\subseteq\mathrm{P/poly}`$.

For (1), take $`d=\lceil 2\alpha\log_2\ell\rceil`$ and $`J=\lceil d^3\rceil`$. The pre-padding length is $`\ell\,\mathrm{polylog}\,\ell`$. Pad to $`L=\lceil2^{d/\alpha}\rceil`$ with unused display space, or to the next whole gate record using at most logarithmically many further bits. This is polynomial in $`\ell`$. If the parameter is arity, pad $n$ instead with input bits fixed to zero. In either version $`2^d`$ lies within the promise and the relevant logarithm times $`\alpha`$ is $`d+o(1)`$. The initial score is at most $`(2+O(d^{-2}))/(d+1)`$. The guaranteed excess is at least a positive constant times $`\delta/d^2`$ for large $d$.

For $`\alpha\lt1`$ take $`d=\lceil b\log_2\ell\rceil`$ with fixed $`b\gt\alpha/(1-\alpha)`$. Display all $`2^d`$ forms, at cost $`O(2^d\ell\,\mathrm{polylog}\,\ell)`$ before the same padding. This fits since $`b+1\lt b/\alpha`$. Now the excess of $`\alpha\log_2 L`$ above $d$ from rounding is $`O(d2^{-d/\alpha})=o(2^{-d})`$, also valid for arity. The exact initial upper bound $`(2-2^{-d})/(d+1)`$ leaves an inverse-polynomial gain even at $`\delta=0`$. The padding costs in these arguments use the promise for every sufficiently large length. None provides uniform decision by itself, including under the external premise $`P=\mathrm{BQP}`$.

## Replays

[The generator and path laws](../experiments/the_empty_half_of_a_committed_affine_graph.py) and [the public and combinatorial controls](../experiments/forced_power_readings_before_a_new_linear_constraint.py) use

```sh
python3.14 -B experiments/forced_power_readings_before_a_new_linear_constraint.py
```

* Every one of the 256 and 65,536 subsets at dimensions three and four was checked at each indicated list. The complete lists give maximum total forces $`15/8`$ and $`31/16`$ before dividing by the depth count. The affine-bit score gives these totals on **every** nonempty set. With form seven removed in dimension three, bias $`1/7`$, the largest power-tag total is $`41/20`$, larger than the zero-bias bound. In dimension four, appending indices one, one and zero gives bias $`3/19`$ and maximum total two. Subset transforms compute all totals, independently checked by direct summation at sampled subsets.
* In dimension three with the full list, the uncorrected estimate fails on 415 of 549 region and survivor combinations. The worst shortfalls by depth are $`1/8,1/4,1/2`$. With a seven-form list it fails on 379 of 519. The corrected estimate always passes.
* At six free bits and thirteen original bits the 64 words have power-tag rank 57, beyond the guaranteed independence count 30. The affine rank with a leading one is seven. Thus using the independent fee beyond its range would undercount the probability. The projection comparison still applies. Three deterministic concatenated lists with 1,728, 3,072 and 8,192 indices have measured biases zero, $`1/8`$ and $`1/8`$.
* On a separate binary graph of three free bits use the seven forms numbered zero through six. Regional evaluation after each of the choices $`(3,1),(5,0),(4,1)`$ uses only the slots outside the replacements. The supplied filter keeps four initial free assignments. The four successively restricted graphs use 17,845 public names each and leave four, three, two and one filtered words. All independent projected mask patterns give counts in order dead, forced zero, forced one, flexible of $`(0,2,2,28),(0,2,2,12),(0,2,2,4),(0,2,2,0)`$. Both prime rows were checked on 80 full marked completions at the extreme mask patterns with both offsets. These are explicit small parity constraints compiled after restriction. They test the affine semantics and public score. The large hidden-circuit input and fast evaluation costs are proved mathematically.

[Lean 4.19](../lean/EmptyAffineSlice.lean) checks the scalar conditioning bound and finite telescoping with standard axioms at trust zero. The probability, circuit and complexity arguments are mathematical proofs. Priority is open.
