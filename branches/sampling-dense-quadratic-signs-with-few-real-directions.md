# Sampling dense quadratic signs with few real directions

For an ordered list of $n$ spins put $`s_i=(-1)^{x_i}`$ and take the sign of

```math
             F(x)=c+\sum_i a_i s_i+\sum_{i\lt j} H_{ij}s_i s_j
```

with a fixed rule at zero. Write $f$ for the resulting Boolean sign. The numbers in the file are rational. Let $d$ be the maximum **real rank** of $`H_{[1,j],[j+1,n]}`$ in this order. For fixed $d$ the complete Walsh measurement of $f$ can be classically sampled to TV error $`\epsilon`$ in time polynomial in the printed length and $`1/\epsilon`$. The result covers arbitrary fields, dense nonzero interactions and arbitrarily small nonzero margins. We also give the error on the actual verified word.

### Prior operations

[Gopalan, Klivans and Meka, Theorem 13](https://proceedings.mlr.press/v23/gopalan12/gopalan12.pdf#page=7) already learn ordered branching programs with membership queries for functions admitting small metric covers of their prefixes. [Basu, Pollack and Roy, Theorem 5.1](https://arxiv.org/pdf/math/0603256#page=7) bounds the number of realizable polynomial sign conditions, including zeros, in fixed dimension. We grant both. The [ordered Fourier reader](sampling-a-fixed-threshold-of-dependent-public-characters.md#a-bounded-draw-from-the-actual-signed-vector) already measures a finite sign diagram. Here we identify the real cut condition directly on the printed dense interactions, implement a common sample of suffixes for each cut, and charge the error through the signed draw. This is an application of the prefix-cover method.

### Raw input and width

For example a score given as a sum of $d$ rational multiples of squares of linear forms in the spins, plus arbitrary affine terms, has cut ranks at most $d$. Expand a square with coefficients $v$ multiplied by $w$. Add $`2wv_i v_j`$ to each pair and $`w\sum_i v_i^2`$ to the constant. A product of two different forms uses at most two directions. The converse factorization is unnecessary. Given the pairs alone, compute each cross rank directly by exact elimination. Determinants after clearing denominators have polynomial bit length, so standard fraction-free elimination works. The construction uses only values of $f$, which can be evaluated by summing the actual terms after clearing a common denominator. Use an integer zero test for ties. We supply no search for a different order of low cross rank.

At a cut write the prefix spin vector as $u$ and suffix as $v$. With any rank factorization of the rectangular interaction, the value has the form

```math
             F(u,v)=F_L(u)+F_R(v)+\langle P u,Q v\rangle
```

where $`P u`$ and $`Q v`$ have length at most $d$. For $K$ chosen suffixes the vector of signs over these tests comes from $K$ affine functions of at most $d+1$ prefix features, namely $`F_L(u)`$ and $`P u`$. Hence there are only $`O_d((K+1)^{d+1})`$ patterns. One can also bound their number by $`(K+1)^{d+2}`$ directly. Move the common threshold infinitesimally to implement the tie rule on the finite grid of all prefixes and tested suffixes. This is only for counting. With the additional constant coordinate the rows classify $K$ vectors by homogeneous linear forms on $d+2$ coordinates. A linear dependence prevents shattering by signing nonzero coefficients in the direction of the dependence. The subset bound for VC dimension thus gives at most the sum of binomial coefficients through $d+2$, at most the stated power. No numerical perturbation is needed in the algorithm.

In particular a full zero-diagonal matrix of large rank does not decide this test. Conversely, dense nonzero pair support alone forces a large cut in [the character-column algorithm](sampling-a-character-threshold-across-a-branching-cut.md). For the complete graph on $n$ vertices the columns are all unit pairs. A set of edges of binary rank $r$ has at most $`\binom{r+1}2`$ edges, by summing over connected components and concentrating their ranks. Some edge of any subcubic leaf tree puts at least one third of the pair columns on each side, by taking a centroid for pair-leaf weight. This remains true if unary terms are present. Each side has rank at least $`n/\sqrt3-O(1)`$, so the intersection has dimension at least $`(2/\sqrt3-1)n-O(1)`$. A single dense square suffices for this contrast.

## Learn and measure on a bounded clock

Take $`0\lt\epsilon\le1`$, $`n\ge1`$, and set

```math
 \rho=\frac{\epsilon^2}{16n},\qquad
 \eta=\epsilon/2,\qquad
 K=\left\lceil(3n+\lceil\log_2(1/\eta)\rceil)/\rho\right\rceil .
```

The root stores the empty prefix. At each level extend every retained representative by both next bits. Draw a **common** set of $K$ uniform suffix trials with replacement for that level. Where the entire suffix cube has size at most $K$, enumerate it instead. Group the candidate prefixes by exact equality of the sign vectors on the panel, choose the first prefix in each group and record both transitions from every previous state. At the last level the suffix is empty, so the output at every final state is exact. This constructs the deterministic diagram once the panels are fixed. It never enumerates the cells of the sign arrangement. The width at every layer is at most $`B=(K+1)^{d+2}`$, even if every comparison is uninformative.

For any fixed pair of prefixes with suffix disagreement greater than $`\rho`$, the chance of merging on one such panel is at most $`e^{-K\rho}`$. There are at most $`n4^n`$ pairs across all levels. Except with probability $`\eta`$ every actual merge is within the tolerance, including adaptive choices of representatives. This observation also yields a metric prefix cover for the earlier learning theorem.

For uniform input, compare at each step the original sign on the old representative concatenated with the unread string to its value on the new representative concatenated with the remaining suffix. With the panels fixed, the representative and the next input bit depend only on the input prefix. Conditional on those bits the remaining suffix is uniform. The probability of a change on good panels is at most $`\rho`$ per step. Thus at most $`n\rho`$ of the signs are wrong. This proof does not use a lower bound on how many input strings reach any one state.

The normalized input sign vectors differ in Euclidean norm by at most $`2\sqrt{n\rho}=\epsilon/2`$. This bounds the Walsh TV error and every subsequent event error, including after a deterministic verification. Counting bad panels at cost one gives unconditional TV at most $`\epsilon`$. A success guarantee of $p$ requires choosing $`\epsilon`$ small relative to $p$ before drawing. Independent trials including fresh panels can then amplify inverse-polynomial verified success.

At most $`2nBK+B`$ exact sign evaluations and $`O(Kn^2)`$ fair random bits suffice for learning. Sorting or dictionary equality of explicit binary signatures and copying the representatives cost polynomial time in these parameters. The integer Gram draw takes $`O(nB^2)`$ arithmetic operations on polynomial-length integers plus $2n$ fair bits. In the earlier reader take columns equal to the individual coordinate vectors, with every transition live. The implementation reuses its exact split and integer draw. This samples the learned sign, including cancellations. No approximation of tiny conditional Fourier probabilities by division is involved. The same argument works for any supplied-order Boolean oracle with the stated polynomial bound on sign patterns of the suffix panels, with an explicit width cap if the access promise needs policing.

## Fixed controls

Run `python3 -B experiments/sampling_dense_quadratic_signs_with_few_real_directions.py --physical`. The [signed reader](../experiments/sampling_dense_quadratic_signs_with_few_real_directions.py) takes the expanded edges, fields and offset, with no access to the factors during learning. It checks all 64 completions on each of the three 577,080-clause sources and uses the [previous public output map](sampling-a-fixed-threshold-of-dependent-public-characters.md#checks-on-fixed-coefficients) on the first twelve Fourier bits. Seeds reproduce finite tests, whereas the theorem calls for independent fair bits.

On twelve sites a single square has 1,000-bit positive coefficients, arbitrary 2,000-bit field draws and an offset chosen for a tie at input 35. The checker compares every expanded energy with the factored evaluation. There is just one tie. With positive ties the exact verified probabilities are $3251/524288$, $2087/262144$ and zero. The first five rows use deliberately shorter panels with replacement at seed 11. The last uses the proved budget for requested TV $1/2$, which on this small instance enumerates all suffixes.

| Trials per cut | Maximum width | Calls including repeats | Sign mistakes | Raw TV | Unique verifier |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 2 | 31 | 3,798 | 282951/1048576 | 0 |
| 8 | 4 | 364 | 1,190 | 26399/32768 | 0 |
| 64 | 14 | 4,448 | 79 | 204231/2097152 | 32451/4194304 |
| 512 | 17 | 15,536 | 2 | 10915/1048576 | 6627/1048576 |
| 2,048 | 17 | 21,280 | 0 | 0 | 3251/524288 |
| 29,184 | 17 | 23,346 | 0 | 0 | 3251/524288 |

The first trial changes nearly all signs. A global negation would have zero TV, so sign error is only an upper-bound tool. At negative ties the true unique probability is $26067/4194304$ and the 64-trial panel makes 45 mistakes with TV $72545/1048576$. Twenty actual integer ranks per diagram were checked against independent cumulative Walsh intervals. Two ten-site examples had full rank after setting diagonal entries to zero, but the real cut ranks were two on the difference of two squares and one on a path. Permuting the path to put alternate sites first raised its cut rank to five and the exact learned width from 11 to 40.

For the complete 48-site graph take the square of the spin sum minus 576, with positive ties. The requested TV $3/4$ gives 199,339 trials per long cut. After verifying constant edge and field values from the input, the checker identifies sampled suffixes of equal weight. Every prefix has the same response within such a group. This finite speedup uses exchangeability specific to the control. The sampled diagram used 28,482 sign tests on its panels. An exact comparison diagram sees every possible suffix weight at every level. Both reached width 27. A dynamic program on diagram states and true Hamming weights counted 1,420,606,022 differing signs among $`2^{48}`$. Summing all first-twelve-bit Gram intervals gave unique-verifier probabilities

```math
  \frac{8263321958929}{144115188075855872}
    \quad\text{and}\quad
  \frac{4129558366561}{72057594037927936}
```

for exact and sampled respectively. Both rejected the impossible input. These numbers test the measured law itself. Neither the diagram learner nor a low numerical rank supplies a lower bound on verified success for unrestricted SAT.

The comparison assumes the sign acts on a **uniform** register. Once an earlier transformation has concentrated the input, even small uniform error can be a poor measure of physical error.
