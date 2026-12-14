# Recovering a coded SAT witness from small joint marginals

A short joint query suffices on the **same coded input**, even when all the erroneous outputs are correlated. Append a binary Reed–Solomon and Hadamard encoding of the proposed assignment as uniquely constrained SAT variables. If an output law puts mass at least $p$ on one exact tag string, a classical randomized list algorithm recovers its message using joint probabilities of at most

```math
                 b=\lceil\log_2(1/p)\rceil+1
```

tag bits at a time. The tag string may have arbitrarily many measured preimages. The other outputs may violate every requirement of the encoding. The list can include **all** such heavy messages at once. Each candidate still needs verification.

A uniform proposal succeeding with inverse-polynomial probability on every satisfiable coded instance, with classical polynomial estimators for these joint probabilities, would put SAT in RP. In particular, replacing each old bit after a Walsh measurement by a product of two public label bits cannot evade this transfer if the guarantee applies on those inputs. The [oracle separation](listing-verified-words-after-a-quadratic-map-of-fourier-labels.md) for arbitrary instances of the label problem stands. No such SAT proposal is known here.

The [native verifier walk](verifier-walk-marginals.md) already uses logarithmic marginals for gap decision and for a short pin with low conditional loss. In particular a proposal working on every formula can also be tested on suitable gap images. Our question is direct recovery on a single exact code extension. We require no gap, no hypothesis on responses at other formula shapes, and no accuracy on NO inputs for the verified SAT application. Grant the [coded register](coded-tangent-readout.md) and [correlated batch interpolation](one-nonadaptive-batch-of-correlated-physical-gibbs-estimates.md) at `956d99050`. The step below finds the interpolation signal from the heavy-event guarantee.

## One coded input

Let $`n\ge2`$ bound the length of the input formula including its $`k\le n`$ assignment bits, with $`k\ge2`$. Trivial smaller messages can be enumerated. Use a binary field of order $q$, the least power of two at least $`16n^2`$. Choose a polynomial basis by the elementary enumeration in the coded-register construction. For $x$ in the field, $a$ a binary mask of its basis length and message $u$, the tag is

```math
             c_{x,a}(u)=a\cdot f_u(x),\qquad
             f_u(X)=\sum_{j=0}^{k-1}u_j X^j .
```

Compile all $`q^2`$ linear forms by bounded-fanin binary XORs, fresh output copies, deterministic internal wires and uniquely fixed constants. The old clauses remain. Direct compilation uses $`O(nq^2)`$ gates and clauses, including any needed fanout trees, and numbered length $`N=O(nq^2\log(nq))`$. The [proper-clause compiler](address-shift-reduction.md) can also keep occurrence bounded. Every old solution has exactly one completed assignment. We use $p$ on **this length**. Assume $`q\gt512(k-1)b^2`$, automatic eventually at any fixed inverse-polynomial success in $N$. When applying the theorem with such a success bound, brute force the finitely many smaller inputs that fail this check.

Let $Y$ be the vector on the tag sites, after forgetting the rest of the output. For a list of prescribed tag values we can estimate the unconditional probability that all hold to additive error at most $`p/(128b)`$. All estimates are for one law. A polynomial number of estimates must be simultaneously accurate with high confidence. Individual bounded-error estimates with fresh coins allow amplification and a union bound. No independence of the tag values, of errors on different tags, or of unrelated work registers is assumed.

## A short prefix with conditional agreement

Fix a message with $`\Pr[Y=c(u)]\ge p`$. For an ordered sequence $s$ of tag indices write $`E_s`$ for the event of matching its true values and $`w(s)`$ for its probability. Always $`w(s)\ge p`$, including on sequences with repetitions. For a new independent uniform tag $i$ put

```math
 h(s)=\frac{\mathbb E_i w(si)}{w(s)},\qquad r=\frac12+\frac1{8b}.
```

Thus $`h(s)`$ is the conditional expected fraction of binary tags reported correctly. Pick $b$ independent uniform indices in advance. Examine all prefixes of lengths zero through $`b-1`$. At a prefix still satisfying $`h(s)\le r`$, the expected next event mass is at most $`r w(s)`$. Discard a path as soon as a prefix exceeds this threshold. Iteration bounds the expected surviving mass after $b$ steps by $`r^b`$. Each surviving path has mass at least $p$, so

```math
 \Pr[\text{all tested prefixes weak}]
        \le r^b/p\le e^{1/4}/2\lt2/3 .
```

This uses true probabilities solely to analyze the schedule. The reader tries **every** assignment to each prefix, without deciding which is true or strong. At most $`2^b-1\lt4/p`$ assignments need testing. All joint requests can be sent in advance. Repeating $`\lceil3\log(2/(p\eta))\rceil`$ independent schedules suffices for failure at most $`\eta/2`$ simultaneously over at most $`1/p`$ heavy messages. Allocate the other $`\eta/2`$ to estimation error. The [Lean survival lemma](../lean/CodedWitnessPins.lean) proves the iteration for an arbitrary finite alphabet of indices. It counts paths before dividing by the cardinality to the power $b$. Extending a reversed list on the left implements the sequence convention above. The captured goal required an explicit nonnegativity hypothesis on $p$, supplied in the checked version.

## From a retained prefix to the list

Skip a prefix assignment $E$ whose estimated mass is less than $`p/2`$. On all others compute the conditional signs using just the estimated event and its intersections with each single tag set to one. Clip results to the interval from minus one to one. For a true prefix the ratio error is at most twice the probability tolerance divided by $`p/2`$, since the exact numerator is at most the denominator. Thus the signs

```math
          g_{x,a}=\mathbb E[(-1)^{Y_{x,a}}\mid E]
```

are recovered to within $`1/(16b)`$. On a strong true prefix the mean of the exact signs multiplied by the desired signs exceeds $`1/(4b)`$. Write the Walsh transform of the clipped estimates as

```math
 R_x(y)=q^{-1}\sum_a \widetilde g_{x,a}(-1)^{a\cdot y}.
```

The mean of $`R_x(f_u(x))`$ over $x$ exceeds $`1/(8b)`$. For every prefix and field point $`\sum_y R_x(y)^2\le1`$ by Parseval, even on arbitrary estimates after clipping.

For clarity use $`T=16bq`$ and integer multiplicities $`m_{x,y}=\lfloor T\max(0,R_x(y))\rfloor`$. At the true polynomial their sum exceeds $`q(2q-1)\gt q^2`$. The total interpolation cost satisfies

```math
 \sum_{x,y}\binom{m_{x,y}+1}{2}
 \le\frac q2(T^2+T\sqrt q)\le qT^2 .
```

At weighted degree $`q^2`$ for weights $`1,k-1`$, there are more than $`q^4/(2(k-1))\gt qT^2`$ monomials. Consequently a nonzero interpolant exists and substitution of the true polynomial makes it vanish identically. Use the [finite root procedure and its costs](one-nonadaptive-batch-of-correlated-physical-gibbs-estimates.md#list-decode-the-realized-answers) to list all roots of degree below $k$. Discard nonbinary coefficients. This is the usual soft interpolation step, with a signed score obtained from the measured binary probabilities. Rounding multiplicities costs at most one per true point and requires no stability of an exact integer threshold.

One schedule uses fewer than $`4(1+q^2)/p`$ probability requests, each of width at most $b$, and polynomially many field operations in $`n,b,1/p`$. All denominators queried can be rounded to polynomially many bits before forming ratios by allowing half the tolerance for this rounding. The algorithm never divides by an estimated value below $`p/2`$. Its list and time bounds hold on inaccurate batches as well. Check the old clauses and any isolation constraints and reconstruct the deterministic wires of each retained message before acceptance.

### An all-symbol alternative on the same register

If larger constant multiples of the logarithmic width are available, there is also a deterministic schedule. Read full field symbols using the basis tags. At a true prefix, if any symbol has conditional probability below $`1/n`$ of its true value, append that symbol and its correct value. Each such step reduces the event mass by a factor greater than $n$ while preserving at least $p$. Hence after at most $`t=\lfloor\log_n(1/p)\rfloor`$ steps every true symbol has conditional mass at least $`1/n`$. Try all $`\sum_{j=0}^t q^{2j}`$ prefixes of this form, asking for one further symbol at a time. This is polynomial for any fixed inverse-polynomial bound in $N$. The joint width is at most $`(t+1)\log_2 q`$. Estimate to additive error $`p/(32n)`$ and skip denominators below $`p/2`$ as before. At each position keep the $2n$ most likely estimated symbols. On the good prefix every true symbol is on its list because any competitor ranking at least as high has true probability at least $`3/(4n)`$. Unit multiplicities cost at most $2nq$ conditions, and degree $`q-1`$ suffices since $`(q-1)^2/(2(k-1))\gt2nq`$. This version has no random schedule. Isolation or randomized estimators may still use coins.

## What this transfers to SAT

Apply [Valiant–Vazirani isolation](https://ics.uci.edu/~vazirani/ValVaz.pdf) to the original formula. For example choose a random binary affine hash to $j$ bits and impose zero. With $s$ old solutions and $`2s\le2^j\lt4s`$, pairwise independence gives probability at least $`s2^{-j}(1-(s-1)2^{-j})\ge1/8`$ of exactly one survivor. Try each $j$ from one through the number of old variables plus one. The hash uses quadratically many bits and gates at most. Compile with unique extensions, then code **that isolated formula** at its own length. On success let the proposal be a law whose total verified probability on that new formula is at least $`p=N^{-c}`$ for some fixed positive integer $c$. The guarantee may be restricted to uniquely satisfiable coded instances. All its passing outputs have identical tags. Arbitrarily much garbage and multiplicity on this event is harmless.

The width is $`\lceil c\log_2 N\rceil+1`$ and the required tolerance is inverse polynomial in $N$. The assumed marginal procedure must handle this constant, accuracy and all selected positions on the same law. It need only be accurate on the promised positive instances. Cap every call and the bit lengths, reject malformed replies, and verify original solutions regardless of the isolation outcome. A constant number of complete rounds gives probability at least one half on YES and zero acceptance on NO. Thus classical polynomial estimation under these hypotheses gives SAT in RP. Under the external premise $`\mathrm P=\mathrm{BQP}`$ this implies $`\mathrm P=\mathrm{NP}`$. Neither the proposal nor this external premise has been established.

In the [disjoint-product example](listing-verified-words-after-a-quadratic-map-of-fourier-labels.md#products-on-separate-pairs), a requested bit pattern depends on at most $2b$ raw Fourier bits. Enumerate patterns of those raw bits and estimate their probabilities by the affine mask identity, paying a factor at most $`2^{2b}`$ in precision if summing the errors. This is polynomial even for inverse-polynomial $p$. It also works when these raw inputs are public affine forms with dependencies or a known translation is applied. The actual proposed SAT word must contain these readable tag coordinates. A separate expensive completion that computes them after finding the old word supplies no such marginal algorithm. The hidden equality test and [finite threshold circuit](testing-a-public-sign-circuit-for-the-hidden-fourier-word.md) have no condition tying a heavy output on a larger formula to the tags of its solution.

## Same-file comparison with correlated wrong outputs

Run `python3 -B experiments/recovering_coded_sat_witnesses_from_small_joint_marginals.py --physical`. The [finite checker](../experiments/recovering_coded_sat_witnesses_from_small_joint_marginals.py) compiles the earlier six-bit one-solution, two-solution and impossible cases with all 256 tags over the field of size 16. The old bits are polynomial coefficients in increasing degree. The three properly ternary formulas have 993 variables each, with respectively 3,963, 3,961 and 3,963 clauses. This small writer uses direct fanout.

The test generator knows the word 35. Add a uniformly random affine field polynomial to its polynomial before emitting the tags. There are 256 choices. Every old six-bit string occurs four times on the nontag register, where internal gates are completed from that string. All six original bits are fair. Exactly one full output passes on each positive file and none on the negative. For the target and the two first field points, the [coded-register score](coded-tangent-readout.md#an-explicit-decoding-threshold-for-an-imperfect-excitation) sums the square roots of the true conditional symbol probabilities divided by 16 **inside** each square root.

| Correct symbols fixed | Event probability | Mean agreement | Score |
| --- | --- | --- | --- |
| 0 | 1 | 1/16 | 1 |
| 1 | 1/16 | 31/256 | 19/16 |
| 2 | 1/256 | 1 | 4 |

Only the final score exceeds $`\sqrt5`$. Use the eight basis tags at those two points as a prefix, requesting one further bit at a time. The decoder knows only the tag addresses and estimates perturbed by signed errors of magnitude at most $`1/(256\cdot128\cdot9)`$. At the small interpolation scale $`T=2`$, no candidate passed the multiplicity check at shorter prefixes. Trying all guesses returned **four** binary words, integers 32 through 35, contrary to an initial single-candidate expectation. Changing either low coefficient also realizes an admissible affine error. Direct verification retained only 35 on each positive and no word on the negative. All 64 completions per source were also checked against the [mounted files](listing-heavy-words-across-many-controlled-pairs-of-sweeps.md) of 577,080 clauses each. This last comparison is on the original six bits.

Of eight further seeded random schedules, two recovered 35 on each input before verification. The nine schedules together used 772,855 marginal calls per input. This small field and multiplicity scale are outside the sufficient asymptotic bounds. The signed archive replay checks the completed words and the conditional calculation. Lean 4.19 at trust zero reports propext, Classical.choice and Quot.sound for `CodedWitness.survival`. The field, precision and SAT transfers are mathematical arguments.
