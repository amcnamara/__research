# The protected phase on uniform reached syndromes

A polynomial-time reader on the [regular three-check SAT construction](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md) is wrong on at most a $`2^{-0.033N}`$ fraction of the **distinct** reached syndromes. The associated private phase switch tolerates a loss of $0.03N$ bits of min-entropy in the syndrome register, with exponentially small trace error including an entangled reference. It can be wrong on the SAT reduction's chosen syndrome. On systematic layouts the critical loss for **this reader** is about $0.03395880210N$ bits. A polynomial circuit making legal oracle calls attains the limiting rate and reveals an error with certainty after disclosure.

The generator order, its public parameters and the binary field description are available. One can regenerate the public matrix and compare its entries. No solution, random corruption, kernel direction or nearest representative is supplied. The claim concerns the generated family and the indicated architecture. The [general disclosure problem](what-it-costs-to-switch-an-affine-prism-file-in-private.md) still requires a guarantee for every caller. Simulating a [specified reversible caller](simulating-a-written-caller-of-interleaved-affine-prism-files.md) has different access requirements.

## The public system and the reader

All logs use base two. The printed matrix $M$ has $N$ rows and columns, with three ones in each. Write $p$ for the marked coordinate, $t=N/8$ and

```math
\mathcal R=\{Me:|e|\le t\},\qquad f(Me)=e_p .
```

Here weight means Hamming weight. The protected distance exceeds $2t$ on the promised instances, so $f$ is well defined even when different short words have the same syndrome. The construction uses $L$ labels, the least power of four $`Q\ge64L`$, a scalar binary encoder $E$ of length $Q^2$, and $B=Q^6$ dense positions. The homogeneous dense system $H$ has kernel $K$ contained in the ambient code $`E^{\otimes3}`$. This notation for the code means its binary linear image. The true tensors also obey the source constraints, including zero total. The ambient code has distance at least $`(63/128)^3 B>0.119B`$, by scalar distance and the product bound.

Use the original notation $D$ for the cost outside the triple chains before final padding, $G$ for the number of five-variable groups, and

```math
 k=\lceil128D/B\rceil\ge4096,\quad
 N=kB+8D,\quad G\le D/5,\quad kB/N\ge16/17 .
```

Indeed there are two cores with at least $16B$ coordinates each. In a kernel word, each included dense bit is repeated in a chain of length $k$. These chains are disjoint. The omitted $B/Q$ first-mode zero forms have value zero for every word of the ambient code. In each five-variable group three taps vanish and the last two bits coincide. A final circulant has kernel dimension at most two.

For a received $s$, solve $Mz=s$. Choose a representative $z$ minimizing weight independently on each free pair and the circulant. This can be done by elimination followed by testing the pair toggles separately and at most four pad choices. Use [the existing representative routine](../experiments/decode_a_received_marked_regular_syndrome.py) in the finite check. Take the majority of $z$ on each chain, breaking ties to zero and filling omitted sites by zero. Decode this $B$-bit vector in the ambient product. Require a codeword at distance **strictly less** than $B/18$. Verify its zero-auxiliary lift is a kernel word of $M$. Add that lift to $z$, require final weight at most $t$ and return its marked bit. Every failed test returns zero. In particular every verified result is correct. The computation can be made total by validating inputs and using polynomial loop bounds.

Fix *any* short $e$ for $s$. Let $x$ be the dense part of $z+e$ in $K$. A majority disagreement with $x$ needs at least $k/2$ ones of $e$ on that chain. If fewer than $`r=\lceil B/18\rceil`$ chains are this heavily corrupted, decoding must return $x$. Both cores are then correct after translation, since all running parities are forced and the two dense copies agree by the endpoint ties. The only differences from $e$ can be pair and pad choices, already minimized independently. The final test succeeds.

This step uses the [earlier ambient and constrained comparison](reading-inner-product-from-one-protected-regular-syndrome-bit.md). The stronger all-syndrome decoder there uses rank bounds on the restricted tensor slices. Those bounds fail for [ordinary SAT label systems](when-local-syndrome-projections-agree-on-the-wrong-sat-tensor.md). Here no such rank bound enters. Decoding every layer separately and voting would also require a separate proof, as [the earlier example with 14,128 wrong votes](filtering-transposed-syndrome-lists-when-most-layers-are-wrong.md) shows.

### Decoder cost

Use [Forney's generalized minimum distance algorithm](https://www.cambridge.org/core/books/abs/introduction-to-coding-theory/concatenated-codes/3FB061515D84EE99CA6AE0290BF34161). The following implementation detail gives the needed errors-and-erasures guarantee at each step. Count an erased symbol once and an incorrect unerased symbol twice. Given inner distance $d$, decode each row to cost strictly below $d$, giving confidence $`1-\mathrm{cost}/d`$, or confidence zero on failure. Erase all rows with confidence at most a common threshold in $`[0,1)`$. At uniform threshold, the expected outer cost for a row is at most its true inner cost divided by $d$. For an incorrect inner answer this follows because the two costs sum to at least $2d$. In a product, the same row status dominates the cost in every outer column. Thus if total cost is below the product of the distances, one threshold makes every column decodable. Try zero and all distinct confidence breakpoints below one. Verify both row and column conditions and total cost. This also proves the guarantee recursively when the inner code is itself a product.

For $E$, evaluate the degree-below-$`L`$ binary-coefficient polynomial over the field at all $Q$ points and take all $Q$ binary linear forms on each symbol. Inner distance is $Q/2$ and one can enumerate the $Q$ symbols. Outer distance is at least $Q-L+1$. Use [Berlekamp–Welch](https://www.cs.cmu.edu/~15853-f19/scribes/lec5.pdf#page=3) on the $m$ surviving symbols. If $`m\ge L`$, set $`j=\lfloor(m-L)/2\rfloor`$ and solve for a monic locator $W$ of degree $j$ and numerator $U$ of degree below $L+j$ with $`U(a)=W(a)b_a`$ at each surviving point. For at most $j$ errors a padded locator exists. Every solution has $U=WP$ for the true polynomial $P$ by agreement at $`m-j\ge L+j`$ points. Check divisibility, binary coefficients and the re-encoded distance. The threshold argument applies first to $E$, then twice to its product. All costs are exact. At most the row count plus one thresholds per node and polynomially many row and column solves at fixed depth give a polynomial clock, including the physical reads and the initial linear solve. Reversible evaluation, a controlled sign, and uncomputation suffice.

## Count distinct syndromes

Delete one column of each free pair and store its parity in the other. This preserves the syndrome since the columns are identical. It weakly decreases weight, and every reduced error lifts by zero insertion. Hence the same reached set is the image of the ball of radius $t$ in length $n=N-G$. The restricted kernel has dimension at most $L^3+2$. Once the dense word is given, the kernel equations fix both cores, all chains, and all tapped bits. Each reduced pair bit vanishes and there are at most four circulant choices. In particular for binary entropy $h$ and $q=t/n$,

```math
 \frac{2^{nh(q)}}{(n+1)2^{L^3+2}}
 \le |\mathcal R|\le 2^{nh(q)} .
```

These inequalities follow from the binomial mode at parameter $q$ and the binomial tail bound. Collapsing the pairs before counting matters for the limiting rate.

Put $`\rho=kr/n`$. For a bad syndrome every short reduced representative has at least $r$ heavy chains. There are at most $2^B$ ways to choose $r$ of them. Even allowing every string at their $kr$ positions, at most $t-kr/2$ ones remain outside. Thus the bad fraction satisfies

```math
 \frac{|\mathcal B|}{|\mathcal R|}\le
 2^{-n F(q,\rho)+B+L^3+2+\log(n+1)},\qquad
 F(q,\rho)=h(q)-\rho-(1-\rho)
 h\!\left(\frac{q-\rho/2}{1-\rho}\right).
```

The inner entropy argument $z$ is positive and below $`q<1/2`$. Thus $F$ decreases in $q$ by concavity of entropy. Its derivative in $`\rho`$ is $`-1-\tfrac12\log(z(1-z))>0`$. We have

```math
 n/N\ge679/680,\qquad q\le85/679,\qquad
 \rho\ge(16/17)/18 .
```

At these endpoints $`(679/680) F>0.03389`$. Also $`(B+L^3+2+\log(n+1))/N<1/2048`$ from $`B\ge64^6`$, $`L^3\le\sqrt B/64^3`$ and $`N\ge4096B`$ (use $`\log(N+1)\le N/8192`$). This proves the stated finite exponent. The checker encloses logarithms by scaling to $`[1,2]`$, summing the first 24 odd powers in the series for the inverse hyperbolic tangent with argument $(x-1)/(x+1)$, and bounding the remainder by a geometric series.

For comparison, uniform physical errors of weight at most $t$ or exactly $t$ satisfy the same finite upper bound on failure, directly counting in dimension $N$ with no quotient loss. The shell has the same mode lower bound. Uniform sampling of short errors does not give a uniform law on $`\mathcal R`$.

## Private phase and coherent inputs

Run the usual common prefix on a uniform superposition of file seeds with class zero. In the Walsh basis each queried minus response translates the seed label by the corresponding column of $M$. An arbitrary prefix of at most $t$ queries, with all its work purified, therefore has the form

```math
 \sum_{s\in\mathcal R}|s\rangle|\psi_s\rangle .
```

The ideal change to class one applies $`(-1)^{f(s)}`$ on this register, by protection of the marked bit. All subsequent answers use the chosen file. Let $`p_s=\lVert\psi_s\rVert^2`$ and suppose $`-\log\max_s p_s\ge\log|\mathcal R|-\Delta`$. This is a **syndrome basis** condition. No restriction is placed on the overlap of the reference vectors, which need not be accessible to the switch. The change in state norm is at most

```math
 2\sqrt{\sum_{s\in\mathcal B}p_s}
 \le 2\cdot 2^{(\Delta-0.033N)/2}.
```

The same bound holds for trace distance after every continuation by purification and contractivity. Class zero costs no error. In particular $`\Delta\le0.03N`$ gives at most $`2\cdot2^{-0.0015N}`$. Apply the hypothesis to the actual input at each switch for which this guarantee is invoked. No statement about the entropy of the classical disclosed file alone would suffice.

A legal prefix can reach this regime. Prepare a uniform register over a power-of-two number of distinct weight-$`t`$ reduced words, at least half of all such words, and keep the register. Use the corresponding minus queries. Each syndrome probability is at most $`2^{L^3+3}(n+1)2^{-nh(q)}`$ by the same fiber bound. The loss is below $0.03N$. Exact lexicographic unranking uses binomial counts of polynomial bit length and reversible integer arithmetic. This gives an efficient caller with a retained record.

## A matching exponent for this reader

Consider growing promised inputs with positive-dimensional $K$, printed with the independent checks of $H$ in systematic form. Public row operations also transform the dense right hand side before regularization. In a basis with $`m=\dim K\le L^3`$ free coordinates, every pivot is a sum of at most $m$ free bits. The total number of incidences is $O(B(m+1))=o(B^2)$ including the linear offset. At least one free column has degree $`\Omega(B)`$, since setting just that free bit gives a nonzero ambient word of linear weight. Consequently the core repetition $R$ of the parent is $`\Theta(B)`$ and the running parity overhead is $o(RB)$. Using the parent's actual counts, the unpadded core has $(1+o(1))RB$ positions. Before the triple endpoints the number of groups equals that core size plus twice the dense check count, minus the dense incidence count and offset weight, plus one. The endpoints add at most $B/3$. Therefore

```math
 G\sim RB,\quad D\sim7RB,\quad k\sim896R,\quad
 N\sim952RB,\quad n/N\longrightarrow951/952 .
```

Since $`B+L^3+\log N=o(N)`$, the uniform failure bound gives an exponent of at least

```math
 c=\frac{951}{952}F\!\left(\frac{119}{951},\frac{896}{951\cdot18}\right)
   =0.03395880210\ldots .
```

Thus every fixed loss rate strictly below $c$ is safe asymptotically.

To see the other direction, designate $r$ included chains, reserve the mark and one padding coordinate, and compress the free pairs as above. Use exactly $`\ell=\lfloor k/2\rfloor+1`$ ones in each designated chain. In the reduced coordinates other than these $kr+2$ positions put density

```math
 z'=\frac{t-r\ell-1}{n-kr-2}
```

rounded down separately in each remaining chain and in each block of at most $k$ other coordinates, using full blocks except possibly the last. At large sizes $`0\lt z'<1/2`$. Use a control qubit in the plus state to put either a single one at the mark or a single one at the reserved pad. Every word has weight at most $t$ and lifts by zero insertion. For each length-$`a`$ block of prescribed weight $b$ take the largest power of two at most $`\binom{a}{b}`$ and choose a uniform superposition on that many words by unranking. Do the same independently in the designated chains. Keep all rank registers. A fixed query schedule can fill unused calls with plus responses.

Given either control value and any ranks, let $x$ again be the true dense kernel word. Exactly the designated chains have changed majorities, regardless of the representative. Thus the vote vector has distance $r$ from $x$. Every different ambient codeword has distance at least $`0.119B-r\ge B/18`$ for these sizes. Both branches therefore return zero. For class one, request the entire disclosed file, and use its bits to cancel the scheduled file characters on the caller's records. In the ideal experiment the control returns to plus. With the approximate switch it is minus, since the error is exactly the value of the marked bit. The omitted sign is relative between the branches. This gives trace distance one without any private seed access.

The total number of rank bits is

```math
 kr+(n-kr)h\!\left(\frac{q-\rho/2}{1-\rho}\right)+o(N).
```

Indeed there are $O(N/k)$ blocks. The binomial mode estimate, rounding each weight and using powers of two lose $`O((N/k)\log(k+1))`$ bits, and the change between $z'$ and its limit is $o(1)$. The syndrome probabilities are counts divided by the number of schedules because all records are retained. Each syndrome has at most $`2^{L^3+2}`$ reduced preimages. The resulting min-entropy deficit is $cN+o(N)$. The half of the rank strings with marked bit one also give at least this many distinct bad syndromes on the exponential scale. Consequently the uniform bad fraction is $`2^{-cN+o(N)}`$. This is a threshold for the specified decision rule and radius test. A different decoder could recognize this placement of errors.

## The chosen SAT syndrome and finite evidence

On the original SAT syndrome a real selector has repeated chains equal to an encoded normalized tensor. For every representative $z$ the majority vector is that tensor plus a homogeneous tensor. It belongs to the ambient code but has total one. A homogeneous lift fails. Thus the default answer is wrong for a forced one. The [two orientations of the 121-clause family](what-rejected-cubic-projections-say-about-a-marked-sat-bit.md) ensure that this case is real. Their normalized false tensor and the true selector differ on the marked bit, giving a nonzero marked kernel direction. The growing extension there has the same property. The input bit is forced by SAT in each case. No distributional conclusion here answers that worst-case decision.

[Reader](../experiments/majority_on_uniform_reached_regular_syndromes.py) and [checker](../experiments/check_majority_on_uniform_reached_regular_syndromes.py), signed 3c68d361. Run the checker with Python 3 and NumPy. The clean signed archive also passed `check_a_majority_of_misleading_prism_syndrome_layers.py` and `check_inner_product_in_one_marked_regular_prism_coordinate.py`.

* There were 125 scalar error/erasure trials including $Q=256,L=4$, a case where seven wrong hard decisions at $Q=16$ require erasure, twelve products at $Q=4$ and 1,024 trials covering all 256 ambient words of the 64-coordinate example. The small fields test the decoding algorithm at their own distances.
* The miniature printed instance has 1,130,296 checks, $k=16,622$, $G=1,201$ and a four-choice pad. The independent residual rank is 2,353 out of 2,354 columns. Thus the physical kernel has dimension 1,204 and the pair-reduced kernel dimension three. It uses the two-bit linear forms as its base, with ambient distance eight in length 64. It exercises the amplifier and the reader on actual syndromes. The growing SAT layouts are handled by the argument above.
* Two seeded weight-141,287 inputs, one for each bit, were certified from 326,491 and 327,389 nonzero checks. Four full chains plus an optional marker cost 66,488 and 66,489, with 199,464 and 199,467 nonzero checks. Both failed the radius test. The two nonhomogeneous pure cubes of weights 133,264 and 133,266 failed the lift test, including the latter with marked bit one.
* The retained-rank example uses 569,948 independent rank bits at 141,286 active queries. Its exact count bounds the loss by $0.03912N$ bits. The checker used one rank string for literal syndrome readout in both orientations, then checked 32 file characters at the two classes. The universal rank argument is separate from those literal examples.

[Lean verification](../lean/ReachedSyndromeMass.lean), signed 7c74cbe8, checks majority after translation in `wrongVote` and `strictFlip`, exclusion of the whole ambient ball in `forcedDecline`, and the finite incidence charges in `charge` and `distortion`. Run Lean 4.19.0 in a fresh directory with `LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean` on `ShortParityBoundary`, `PrismSyndromeAnchorFilter` and `ReachedSyndromeMass` in order. The five new declarations use at most `propext` and `Quot.sound`. They take the ambient distance and incident-fiber conditions as hypotheses. The regular layout, decoding construction, entropy estimates and physical comparison are separate arguments.
