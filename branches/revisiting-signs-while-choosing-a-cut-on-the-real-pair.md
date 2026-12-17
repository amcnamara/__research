# Revisiting signs while choosing a cut on the real pair

December 17, 2026. BIAS, family 947, r1880.

**A reader given a linear number of adaptive sign reads can still miss even an inverse-polynomial signed difference on the genuine pair.** Allow arbitrary old-data preprocessing, charge the bits communicated with that side and charge the space retained by the part handling the new measurement. For every constant number of linear scans, the sum of these two charges has to exceed some positive constant times the number of varying signs. There is no restriction to scanning in order. The next address can depend on every result still held by the program. Even a superlinear number of reads leaves exponentially small correlation in the range below.

The earlier [threshold test](charging-real-thresholds-in-the-bits-of-a-signed-cut.md) permits separate procedures at different mask bits. Here a single execution reports the cut. It can perform arbitrary computations on its state and arbitrary processing of everything revealed before the sign queries. Neither test excludes a polynomial-time search that just stores the input. In particular **this leaves the NP versus RP question open**.

## The family and the prices

Start with any fixed proper unique instance $`H`$ on $`n`$ bits. As in the [twelve-copy test](how-the-real-pair-changes-on-twelve-signed-copies.md#twelve-independent-tests-on-genuine-words), complement the incidences of its variables by a binary vector $`\beta`$, giving the genuine word $`Y=x+\beta`$ from the original word $`x`$. In the old formula compute and retain the outputs

```math
               V_j(Y)=\sum_{0\le i\lt i'\lt n,\ i+i'=j}Y_iY_{i'}
               \quad(0\le j\le 2n-2)
```

over the binary field. Give each its own position. Bisect the list recursively. Across the two children multiply the polynomials having the corresponding bits as coefficients, keeping their original offsets. Add all the contributions at each index. At each level the total number of coefficients in the products, omitting offset zeros, is $`O(n)`$. The [binary interpolation circuit](how-the-real-pair-changes-on-twelve-signed-copies.md#twelve-independent-tests-on-genuine-words) gives $`O(n\log^5 n)`$ old positions in total, with complete gate definitions and unique extensions. Pin unused positions. Choose the [source](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $`c=1`$ with $`m=2^k`$ large enough for the old positions and $`m=O(n\log^8 n)`$. Draw the full measurements including every helper, with a common physical layout and polarity change across the sign variants. Only signs on the old incidences vary with $`\beta`$.

The following small constants simplify accounting. Use an integer $`K\ge8`$, and put

```math
     a=(2K)^{-64},\qquad \sigma=a^{14K^2},\qquad
     b_*=(2K)^{-24},\qquad \epsilon=(2K)^{-48}.
```

Assume $`n\ge \sigma^{-40}`$. Use the [two scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) including zero on repeated hits. Let $`\Delta_\beta`$ be the difference of their expectations for this old variant. The same tape, printed formula and returned cut are used in the two evaluations. The conclusion for any fixed correction size $`h`$ and sufficiently large $`n`$ is

```math
               \mathbb E_\beta|\Delta_\beta|\le 2^{-\sigma^{16}n}.
                                                               \qquad (1)
```

Here are sufficient restrictions, imposed on every call including failed draws. Fix the tape and the data other than $`\beta`$. Allow arbitrary transitions independent of $`\beta`$ except through the following two channels.

* The program makes at most $`\lfloor(K-1)n/2\rfloor`$ adaptive reads of individual bits of $`\beta`$. Its state, including control position at a read, uses at most $`\sigma^{10}n/8`$ bits. Equivalently use a layered binary branching program with the corresponding log width. It can write its mask and correction description once on a sequential output, with no readback. Each bit of the ordinary mask can also be sent by index as a list of XOR updates.
* Allow exchange of at most $`\sigma^{16}n`$ bits with a second party, counting questions, answers and any other signals. For each proposed correction support, reserve one private measurement per address bit avoiding that support as in the two scores. Write $`U`$ for the coefficients on $`V`$ in these chains. The second party may know $`\beta`$ and all data **except** $`U`$ from the outset, meaning all inputs to that party are fixed as the selected coefficients vary. It can have unbounded memory and unbounded preprocessing. Any dependence on $`U`$ on that side must come from the exchange. Use a binary protocol tree, with scheduling determined by the transcript and common information. The first party can see $`U`$ throughout and can use the preceding transcript freely. In particular, advice computed from the old formula before any measurements can be probed adaptively, counting both addresses and replies.

The two bounds apply jointly. They allow full recompilation provided the dependence on the sign bits meets these restrictions. It suffices to be able to test the exact proposed support and table and compute the one changed mask parity in this model for each fixed candidate and code. The program can be different at every candidate. The program bound for a single streaming output implies this latter version with logarithmic additional state, absorbed below. Separate reruns for many independent outputs require their combined read charge if used to justify the hypothesis.

Taking $`K`$ fixed gives the linear-space conclusion. For any $`0\lt\delta\lt1`$, take $`K`$ a sufficiently small fixed multiple, depending on $`\delta`$, of $`\sqrt{\log n/\log\log n}`$, rounded down. Then $`n\ge\sigma^{-40}`$, state and communication budgets each allow $`n^{1-\delta}`$ bits and the right side of (1) is at most $`2^{-n^{1-\delta}}`$. The read count here is relative to the number of independent old signs. The entire print is larger. The [transfer](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) would force $`|\Delta_\beta|\ge m^{-1}`$ at **every** variant for the sufficient larger constant. It includes the losses on bad draws and the public checks. Thus (1) rules out that guarantee for these readers.

## Why a sample enters the proof

[Beame, Saks, Sun and Vee, JACM 2003](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=16) give the embedded-rectangle method for adaptive reads. Grant the private-coordinate comparison in Lemma 4.10 and the random Hankel estimate in Lemma 6.4. Theorem 6.3 uses disagreement at most $`1/(80K)`$ in its notation, and amplification in Corollary 6.7 starts with constant advantage. Here we need to **keep exponentially small signed bias**, with adaptive disclosure of arbitrary old information. A cover can count positive and negative contributions with different multiplicities.

Add an analysis transcript of sampled read histories. Each resulting state and sampling transcript gets one partition selected from the transcript alone. We pay the space cost of revealing this extra information. We never restrict a rectangle to just the points whose samples happened to be accurate. The following gives the details. It makes no priority assertion about general branching program lower bounds.

## A sign hidden from a short adaptive scan

For independent fair $`u_j`$ write

```math
             D_u(Y)=(-1)^{u\cdot V(Y)} .
```

Except with probability at most $`2^{-\sigma n/50}`$ over $`u`$, for **every** branching program of length at most $`(K-1)n`$ and log width at most $`\sigma^{10}n`$ returning a real number $`B(Y)`$ in $`[-1,1]`$ at the last state,

```math
             \left|\mathbb E_Y D_u(Y)B(Y)\right|\le 2^{-\sigma^{14}n}.
                                                              \qquad (2)
```

Here $`Y`$ is uniform. The program may know $`u`$. Fixed bit flips on input queries are free.

For the rank premise, take the Hankel matrix with entries $`u_{i+i'}`$. Every pair of disjoint sets of indices of sizes at least $`\sigma n/2`$ has cross rank at least $`b_*`$ times the smaller size, with the indicated probability. To see the tail, for square size $`s\ge \sigma n/2`$ take

```math
    t=\lceil 1024+64\log_2(n/s)\rceil,\qquad Q=\lfloor s/t^2\rfloor .
```

Use Lemma 6.4 with rank threshold $`\lfloor Q/2\rfloor`$. As in [the proof of Corollary 6.5](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=29), the failure probability at that size, including selection of the submatrix, is at most

```math
         (4nt/s)^{2s/t}2^{-s/8}\le 2^{-s/16}.
```

Indeed $`4nt/s\le 2^{t/32}`$. Here $`Q`$ is large, $`t\le (2K)^8`$ and $`\lfloor Q/2\rfloor\ge b_*s`$. Sum the tail over $`s`$ and use a square submatrix on the smaller size. If a rectangle has free index sets $`I,J`$, fixed other bits and leg densities $`d_I,d_J`$ on the two free cubes, its mean sign is bounded in magnitude by

```math
                   2^{-\mathrm{rank}(H_{I,J})/2}/\sqrt{d_Id_J},
                                                              \qquad (3)
```

where $`H_{I,J}`$ here denotes the Hankel cross matrix. The within-leg and fixed terms become signs on the separate legs. The cross term occurs **once** because $`V`$ counts unordered pairs. The cross sign matrix times its transpose has entry $`2^{|J|}`$ exactly when the two row indices have equal image under the transposed cross matrix, zero otherwise. Each block has size $`2^{|I|-\mathrm{rank}(H_{I,J})}`$. The operator norm bound gives (3).

### A choice for every possible run

Append a scan of all $`n`$ bits, retaining the output, and pad the program to length $`Kn`$. Divide this into $`R=\lceil\sigma^{-4}\rceil`$ consecutive epochs of nearly equal length. For a fixed run let $`p_j`$ be the fraction of sites read in exactly $`j`$ different epochs. The index starts at one and the mean is at most $`K`$.

Some $`q=a^i`$ with $`2\le i\lt6K`$ and $`1\le l\le 2K`$ satisfy

```math
     \mu=p_lq^l\ge\sigma,\qquad
     p_j q^j\le a^{|j-l|}\mu \quad(j\ne l).
```

In fact some $`p_j`$ for $`j\le2K`$ is at least $`1/(4K)`$. At the successive scales $`a^i`$ for $`1\le i\le6K`$, the least maximizing index of $`p_j(a^i)^j`$ is nonincreasing and at most $`2K`$. Thus three consecutive maxima have the same index. Take the middle scale and use the inequalities at the two neighboring scales.

Mark each epoch independently red or blue with probability $`q`$ each, leaving it gray otherwise. A foot consists of sites whose reads occur entirely in its color. Call a red exception any site in the red foot with a count different from $`l`$, or a site seen in exactly $`l`$ red epochs and at least one blue epoch, without gray. Use the analogous rule for blue.

Each foot has expected size between $`\mu n`$ and $`(1+3a)\mu n`$. Each exception count has expectation at most

```math
       \mu n\left(3a+\sum_{j\ge1}{l+j\choose j}a^j\right)
             \le \epsilon\mu n/2 .
```

For the mixed term choose which $`l`$ of the $`l+j`$ epochs were red. The binomial coefficient is at most $`(l+1)^j`$. Changing one epoch color affects each count by at most $`2Kn/R`$. Thus the variance of each count is at most $`4K^2 n^2/R`$ by revealing the independent colors one at a time and summing the squared martingale differences. Chebyshev and a union bound show that some coloring gives all four counts within $`\epsilon\mu n/2`$ of their means since $`64K^2/(R\epsilon^2\mu^2)\lt1`$.

### Select without seeing the whole run

Sample $`w=\lfloor \sigma^{10}n\rfloor`$ sites independently with replacement. The same sample indices are used on every input. In each epoch record which of the sampled positions were read, including absences. For any fixed run the sample frequencies simultaneously estimate the four counts as fractions of $`n`$, for **all** $`3^R`$ colorings and $`2K`$ choices of $`l`$, to within $`\epsilon\sigma`$, except with probability at most

```math
       16K\,3^R\exp(-2w\epsilon^2\sigma^2)\le 2^{-\sigma^{13}n}
```

by the bounded independent sample inequality and a union bound. There is no union over input strings.

Choose the first coloring and count with smaller estimated foot fraction at least $`0.7\sigma`$, larger at most twice the smaller, and each estimated exception fraction at most $`5\epsilon`$ times the smaller. Fix any default on failure. On an accurately sampled run the preceding choice proves existence. The selected actual feet then have sizes

```math
       m'=\min(|I|,|J|)\ge \sigma n/2,\qquad
       \max(|I|,|J|)\le 3m',
```

and at most $`8\epsilon m'`$ exceptions in either color.

### Pay for the whole rectangle

Fix the sample indices. Announce the states at all epoch boundaries, including the last output state, and all the recorded incidence bits. There are at most $`2^{6\sigma^6 n}`$ such transcripts since the log width and sample size are each at most $`\sigma^{10}n`$. The choice of coloring and $`l`$ is fixed in each. Within a transcript partition runs by their two exact feet $`I,J`$ and the values outside both feet.

Each nonempty cell is a rectangle on the feet. Take any two runs in it, using the first one's red values and the second one's blue values. Starting at the recorded states, each red epoch repeats the first run, each blue epoch repeats the second, and each gray epoch repeats both on their common exterior. This follows query by query, since each epoch in the reference run avoids the opposite foot. The final state of each epoch is the recorded next state. Every sampled presence and absence therefore agrees, so the same coloring is used. The two feet remain exact since the union of the reads of each color on its own foot still visits every one of its members. Merely recording sampled visits without the states would be wrong. A red epoch could retain a bit, and a blue epoch could read a distinguished position precisely when its own bit disagrees with that retained bit. The absence alone could impose equality across the two feet.

Call a cell touched when it contains **some** accurately sampled run. In each transcript we bound the total mass of touched cells where the red leg has density less than $`2^{-b_*|I|/16}`$. Simulate the blue and gray epochs from their announced starting states. Even ignoring whether these states are consistent, the values read by this simulation fix its queried set and leave a uniform cube on its complement. These cubes partition the entire input space. On actual runs in the transcript this complement is exactly $`I`$. This step does not condition the uniform cube on matching the transcript.

For any one such cube consider the touched cells in it. Each is determined by the opposite foot $`J`$, since all exterior values are fixed. Choose just one accurate run per touched cell. Between any two representatives the blue and gray epoch reads are fixed. A site in one blue foot and outside the other must be a blue exception in at least one representative. Indeed if its blue count equals $`l`$, then its gray count is zero and it is also read in red on the other run. Thus possible $`J`$ differ from one reference on at most $`16\epsilon |I|`$ sites. This is the [private-set argument](https://homes.cs.washington.edu/~beame/papers/randomts.pdf#page=18) with the color roles exchanged. Consequently their number is at most

```math
        \sum_{j\le 16\epsilon |I|}{n\choose j}
        \le 2^{16\epsilon |I|\log_2(en/(16\epsilon |I|))}
        \le 2^{b_* |I|/32}.
```

The last comparison uses $`|I|\ge\sigma n/2`$ and $`\log_2(1/\sigma)=896K^2\log_2(2K)`$. In this cube the relative mass of the **entire** cell is at most its red leg density. The claimed sparse cells thus have mass at most $`2^{-b_*\sigma n/64}`$ per transcript after averaging over the cubes. Repeat for the blue leg. With the transcript count, the total sparse charge is at most $`2^{1+6\sigma^6n-b_*\sigma n/64}`$.

On every remaining touched cell apply (3) to the entire cell. Its output is constant and its mean signed contribution per unit mass is bounded by $`2^{-3b_*m'/8}`$. Sum over the actual partition. Untouched cells consist only of inaccurate runs so their mass averaged over the sample indices is at most $`2^{-\sigma^{13}n}`$. The original signed sum is independent of the sample. These three charges give (2).

[Lean](../lean/ChoosingAScanFromSampledReads.lean) verifies the symmetric-difference estimate from fixed opposite-epoch counts in `diameter`. It verifies the summation with fees for sparse cells in `wholeCells`. Take the fee of each touched sparse cell to be its whole size, use the remaining touched-cell upper bound as the common rate, and divide by the numbers of samples and inputs. The sample concentration, state simulation, rank bound and asymptotic parameters are written arguments.

## A previously computed table is allowed

Fix an exact correction code, a candidate address $`z`$ and a tape. Use the [reserved comparison](charging-real-thresholds-in-the-bits-of-a-signed-cut.md#return-to-the-two-solutions). Freeze all data except $`Y`$ and $`U`$, which are independent uniform. The true address has form $`Z_0(Y)+UV(Y)`$. The proposed correction readings at $`z`$ are independent of $`U`$ at fixed $`Y`$. The array difference vector used by the ordinary parity at that address is fixed independently of both. Repeated hits, fixed output polarity, proposed correction sign and even the sign of $`\Delta_\beta`$ may all be absorbed into a factor depending on $`Y`$ but independent of $`U`$. The exact correction match and changed-mask parity can be tracked with $`O_h(\log m)`$ extra bits during the one output stream.

Expand the centered address indicator over its nonzero characters $`v`$. For each character sum over the possible communication transcripts $`w'`$. Every transcript gives a term of the form

```math
  \mathbb E_{Y,U}
       A_{w'}(Y)(-1)^{v^\top UV(Y)} B_{U,w'}(Y),
       \qquad |A_{w'}|,|B_{U,w'}|\le1 .
```

The first factor includes testing all the second party's prescribed replies to the specified questions. The second program runs with those replies and tests that it asked the prescribed questions. It checks the code and changed parity as well. Keep all indicators inside the expectation. Inconsistent transcripts may be cut off at the resource bounds. This is why arbitrary processing **on both sides** is allowed even when the choice of table entries depends on the row and on previously read signs.

Move the expectation over $`U`$ inside. By Cauchy–Schwarz the squared absolute value is at most

```math
  \mathbb E_{U,U'}\mathbb E_Y
       (-1)^{v^\top (U+U')V(Y)}
       B_{U,w'}(Y)B_{U',w'}(Y).
```

The coefficient vector $`v^\top(U+U')`$ is uniform. For each fixed pair the product is a single branching program of at most $`(K-1)n`$ reads by running the two programs consecutively. One can keep the first output using a constant number of bits for this comparison. For general real outputs keep the first final state. Even storing the two transcripts, output trackers and two states fits the log width in (2) for sufficiently large $`n`$. There is no independence requirement between the coefficient vector and these programs.

Use (2), paying one on the exceptional Hankel draws. After taking the square root the contribution is at most $`2^{-\sigma^{14}n/3}`$. There are at most $`2^{\sigma^{16}n+1}`$ transcripts. All codes, proposed addresses and nonzero characters together cost at most $`2^{O_h(k)}`$. This proves (1) after restoring the frozen data. The same calculation on a bounded proposed-address score works whenever its factors have the stated transcript form.

An arbitrarily expensive precomputed table with $`n^A`$ individual bits and no other contact is therefore allowed for $`\lfloor \sigma^{16} n/(2+A\log_2 n)\rfloor`$ adaptive probes, along with the direct sign scans. This assumes the table was prepared without the reserved coefficients. A table prepared from **both** sides could already have stored the answer.

For a control, take $`H`$ to consist of padded pins. The [literal propagation and verification scan](how-the-real-pair-changes-on-twelve-signed-copies.md#control) works unchanged on these products. After recovering the pins it determines all old gates, guesses the guard, propagates through the equal readings, tries a differing coordinate and verifies the two full words. Its ordinary polynomial storage is unrestricted. Even the model with arbitrary transitions above can store all sign bits in one pass with $`n`$ bits of state, given the other data. So the exclusion concerns the charged state and communication, and cannot by itself exclude unrestricted verification on the actual pair.
