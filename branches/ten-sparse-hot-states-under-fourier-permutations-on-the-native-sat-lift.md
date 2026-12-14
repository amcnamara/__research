# Ten sparse hot states under Fourier permutations on the native SAT lift

[Charging the usual retained kernel](two-unsplit-fourier-preparations-on-the-signed-sat-socket-law.md#choosing-another-retained-preimage) permits replacing the measured site word by any preimage of its own profile on either of the two edit budgets. This uses the typical joint event for the registered sample and pruning.

**Even several copies leave too few frequencies to reach many passing words.** Take the [dispersed-error circuit](coherent-dispersed-error-preparation-on-the-sparse-signed-sat-lift.md) at either of its two proved activities. Allow the readout to process copies jointly, use the entire input, change syndrome values, keep garbage, select favorable classical outcomes, optimize pivots and complete the private bits. The following two budgets still give exponentially small **joint** probability of selection and actual passage on the original signed lift.

| Prepared copies at most | Arbitrary exterior edits at most | Natural log of reachable values per input at most |
|---:|---:|---:|
| 10 | $`N/30000`$ | $`10^{-9}N`$ |
| 2 | $`N/18000`$ | $`10^{-9}N`$ |

Here $N$ counts the named exterior sites. A finite control below changes actual passage after a coherent permutation and phase. Removing just one gate lets a dephased input tie the improvement.

## Which access is charged

Use the [balanced signed lift](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md) with $`P=59522N`$, exterior degree $`D=3571320`$, and sixty distinct exterior sites at each pivot. The bound below is deterministic for every such lift. Neither averaging over the production of the lift nor imposing a promise sign is needed. Use $m$ retained signed parity rows with $`N\le m\le1.05N`$, which includes the successful [near-square thinning](near-square-noisy-parity-subsystems-on-the-complete-signed-sat-lift.md) for large inputs.

Put $u$ equal to $`131071/8589803521`$ or $`2^{-15}`$, and set

```math
 w=(1-u)/(1+u),\quad a=(1-\sqrt w)/(1+\sqrt w),\quad p=a^2/(1+a^2).
```

One circuit prepares independent signed row amplitudes proportional to $`(1,(-1)^{h_j}a)`$ for received targets $h$, writes the syndrome $`B^\top e`$ of the error mask, and attempts to erase the mask by the public 56-site decoder. This last step preserves the syndrome. A Walsh transform on the $N$ sites yields the physical candidate register. Count the sampling of the rows, state rotations, reversible mask computation and cleanup, transforms and word checks. The known bounded decoder and full computation take polynomial time, also when erasure fails. Preparing rotations with exponentially small total error uses polynomial precision and adds that error to passage bounds.

Use the [syndrome rewrite convention](coherent-syndrome-rewrites-before-a-marked-sat-word.md#changing-the-syndrome-on-the-original-lift). View the copies in the frequency basis, which an algorithm can access from site registers by a Hadamard on every site. Allow a trace-nonincreasing instrument to produce one frequency register before a final Walsh transform, with arbitrary extra registers. On each recorded branch and from each input tuple of frequencies, at most $W$ output frequencies have nonzero amplitude, including all work vectors in that input fiber. One can refine classical histories into Kraus branches to check this condition. There is no charge per classical outcome. A coherent union of alternatives counts all its distinct values. Permutations, signs and arbitrary frequency-controlled ancillary gates alone cost $`W=1`$.

This grants the earlier support calculation. The new charges are the two sparse-state input rates, the fair **native** tail sharp enough for several copies, and a check that the chosen off-diagonal measurement can matter. The [older direct hot test](coherent-dispersed-error-preparation-on-the-sparse-signed-sat-lift.md) compares sites of separated stars at their given names. Its marginal comparison need not survive even an invertible linear change of Fourier coordinates.

## Entropy of the prepared inputs

One can truncate **before** mask erasure. Use $`c=1/(4\cdot10^9)`$. The discarded squared norm for a copy is the chance of more than $`cm`$ successes at rate $`p\lt1/65534^2`$. The binomial divergence at $c$ exceeds $`(c-p)^2/(2c)\gt5\cdot10^{-13}`$, since its second derivative in the first argument is $`1/(x(1-x))\ge1/c`$ between $p$ and $c$. Thus the squared tail is at most $`\exp(-5\cdot10^{-13}N)`$. The retained support per copy has log size at most

```math
 m c(1+\log(1/c))\le1.05N c(1+32\log 2)\lt6.1\cdot10^{-9}N.
```

This uses the binomial volume bound from weighting each retained string by its probability at parameter $c$. Neither injectivity nor successful decoding is needed. The bound is on the actual circuit, including its garbage.

With the parent expansion event one may also start from the **ideal** site amplitudes proportional to $`w^{|Bx+h|/2}`$. The [signed collision and erasure estimate](coherent-dispersed-error-preparation-on-the-sparse-signed-sat-lift.md) adds $`e^{-\Omega_D(P^{4/5})}`$ in trace distance per copy. The ideal pure profile can be lifted with uniform free coordinates by the same binary elimination. The bound then concerns readouts satisfying the stated condition after this lift. Computational site **dephasing** gives the same bound by a different argument. It is a mixture over all phase characters on those sites. Each character just translates the input Fourier support, so apply the bound separately to each translation. Recording and using the individual measured sites as additional input would have to satisfy the instrument condition anew.

## Native tail by the signed count

Let $`F_i`$ be the minimum of the two vulnerable row counts at pivot $i$, and $`K_i`$ its total number of false exterior literals. Each row has two exterior literals and is vulnerable when both are false. For every site word the sign balance gives $`\sum_i(K_i-30)=0`$. At independent fair site bits use the two variables from the [signed socket estimate](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md#condition-the-independent-law-at-its-mode). The exact moment of one star is

```math
 M(z,v)=\mathbb E\,z^{F_i}v^{K_i-30}
 =4^{-30}\sum_{j,l=0}^{15}\binom{15}j\binom{15}l z^{\min(j,l)}
 v^{2(j+l)-30}(1+2v)^{30-j-l}.
```

Apply the [generalized Hölder inequality](fair-pivots-from-shared-random-and-quantum-sources-on-the-compact-sat-image.md) for independent inputs read by at most $D$ functions. This is the product-moment version of the [read-bounded concentration method](https://arxiv.org/abs/1205.1478). Integrate one site at a time using ordinary Hölder with $D$ factors, inserting ones if necessary. Each participating function is replaced by its conditional power mean of order $D$. Subsequent integrations take means at the same power, so each function ends with its full power mean. Applied to the $D$-th roots of the star factors this gives

```math
 \mathbb E\, z^{\sum_i F_i/D} \le M(z,v)^{P/D}.
```

One informed edit of an exterior value can save at most $D$ failures. The [two numbered printers](lean-pointwise-loss-for-both-five-row-printers.md) have minimum private loss equal to the original loss and require fewer than $`45P/16`$ failures. Thus for $`N/d`$ edits, before edits we need $`\sum_i F_i\le bP`$, with $`b=45/16+60/d`$. By Markov at $`0\lt z\lt1`$ the probability at fair bits is at most $`\exp(-gN)`$ where $`g=(b\log z-\log M)/60`$.

| $d$ | $z$ | $v$ | Upper bound on $M$ | Strict lower bound on $g$ |
|---:|---:|---:|---:|---:|
| 30000 | 0.99714 | 1.00065 | 0.991967685 | $`6.24\cdot10^{-8}`$ |
| 18000 | 0.99860 | 1.00032 | 0.996061943 | $`1.50\cdot10^{-8}`$ |

[Lean](../lean/SparseWalshStarTilt.lean) at `dc9d88087` checks the integer numerators and the rational comparisons in `small_edits` and `large_edits` by kernel reduction. For $`A=1-z`$, and $`B_0`$ equal to one minus the displayed moment upper bound, use $`B_0+B_0^2/2+B_0^3/3\le-\log M`$ and $`-\log z\le A+A^2/2+A^3/[3(1-A)]`$ by the positive logarithm series. With $`U=10^5,\ Z=Uz,\ V=Uv`$ the common denominator in the file is $`4^{30}U^{45}V^{30}`$. The inequalities for independent inputs, the circuit and the logarithm series are mathematical arguments outside these integer checks.

## Joint bound and limitations

Take $j$ product copies, optionally with different retained rows or activities. Keep all tuples of typical inputs. In each branch the output of this truncated vector is supported on at most $`W\exp(6.1\cdot10^{-9}jN)`$ frequencies. For support size $s$ and unnormalized vector $`\psi`$, Cauchy–Schwarz in the work space bounds the mass on any particular word after the final Walsh transform by $`s\lVert\psi\rVert^2/2^N`$. Sum squared norms over the selected branches. They total at most one. For either orientation and optional choice among translations in a fixed set of size $Q$, the joint probability is bounded by

```math
 \left(\sqrt{2QW\exp((6.1\cdot10^{-9}j-g)N)}
   +\sqrt{j\exp(-5\cdot10^{-13}N)}\right)^2.
```

The second term uses the norm of the discarded vector, so selection on a rare branch cannot remove the charge. Both budgets in the first table give exponential decay at $`\log Q=o(N)`$, including translation by any vector in the [full profile kernel](reliability-of-long-row-bases-on-the-signed-sat-lift.md). This allows a best preimage of the **full** parity profile, chosen after the draw. The retained kernel can be much larger. A general free solver over that kernel is outside the conclusion.

The statement concerns computational terminal measurement, edits and completion. Inverting the last transform on other registers and using the resulting site answers coherently could exceed the stated $W$. For polynomially many fresh attempts a union bound still works even for adaptively selected instruments meeting the budgets. At the ideal state add the preparation comparison above. The [cold law at weight one over 256](coherent-dispersed-error-preparation-on-the-sparse-signed-sat-lift.md#a-cold-distribution-that-does-transfer) would give a passing profile with high probability on the good YES event. Its row-label parameter is far too large for this truncation. A synthesis of that law remains open.

## An off-diagonal measurement on actual numbered words

An exact small comparison uses 60 sites, 64 pivots and two banks of fifteen disjoint pairs. All stars have the same pairs and banks. Half use positive exterior literals and half use their complements. Retain 63 rows. This has the thinning size and degree cap but repeated scopes violate expansion and the full degree is 64. Its behavior tests the readout, outside the asymptotic hypothesis. The [checker](../experiments/check_sparse_coherent_walsh_outputs_on_native_sat_stars.py) at `0a47d3b09` inverts independently scrambled printers. Occurrence counts 30 and 64 distinguish pivots and exterior sites. Use the signs of one pivot as the site frame. Verify the same pairs at every pivot, allowing a bank exchange and simultaneous sign reversal. This recovers the experiment from the received clauses.

Every retained Fourier row is the all-sites mask $A$ with target one. The first-row 56-site decoder subtracts the first row precisely on an odd error set. For any choice of the last 62 error bits the two first-bit choices now have identical garbage. Reversing their roles if the other bits have odd parity leaves the off-diagonal entry $`-a/(1+a^2)=-u/2`$ unchanged in the frequency register on $`\{0,A\}`$. Consequently the measured word has law

```math
 2^{-60}(1-u(-1)^{A\cdot x}).
```

The ideal amplitude gives this same form with $u$ replaced by $`(1-w^{63})/(1+w^{63})`$. These differ substantially because of collisions.

Let $S$ select the first pair. In Fourier coordinates use controlled bit flips from bit one to bits three through sixty. They take $A$ to $S$. Next apply a controlled phase of minus one when bits one and three are both one, then transform back to sites. This phase acts trivially on the two occupied frequencies. It matters on the **same site-dephased input**. That input in the Fourier basis has a scalar diagonal and a multiple of the translation by $A$. After the bit flips the translation is by $S$. Conjugating by the controlled phase adds a sign alternating with bit three, so the off-diagonal contribution to each terminal site probability is zero. Dephased output is uniform. Omitting that phase gives the rotated law on the dephased input too. The corresponding linear permutation of sampled site bits is an equally effective classical implementation.

For the exact pass predicate $f$, let $`x,y`$ be the numbers of double zeros and double ones in a bank. Evaluate whether the two bank minima for zeros and ones sum to at most five. This is the literal test because each unit costs 32 failures and the strict cutoff is 180. A character containing $c$ full pairs and $s$ single ends in one bank has signed count polynomial

```math
  (X+Y-2)^c (X-Y)^s (X+Y+2)^{15-c-s},
```

where powers track $`x,y`$. Pairing the 136 possibilities per bank gives all 18,496 orbits. The fair numerator over $`2^{60}`$ is 537021690644709370, the all-sites coefficient numerator is 278906258497594 and the largest nonconstant absolute numerator is 64666024464809222. The last coefficient is negative, attained exactly by one complete pair in either bank.

Thus the bit flips attain the **best** joint pass probability among all branchwise single-frequency instruments on this input. For a branch, diagonal entries after the transform yield fair words. Cross terms of the two frequencies in the same output frequency contribute uniformly as well, as part of the total trace. For distinct output frequencies their contribution to pass probability is bounded by the largest nonconstant absolute coefficient times twice the incoming absolute off-diagonal entry times the two column norms of the branch. Sum these products of norms by Cauchy–Schwarz, at most one by trace nonincrease. This proof allows garbage by purifying each branch with the environment. The same bound holds for the site-dephased input by summing over its disjoint translated pairs, whose absolute off-diagonals have the same sum.

| Activity | Decoder direct | Decoder after rotation | Site-dephased with controlled phase | Ideal after rotation |
|---|---:|---:|---:|---:|
| $`131071/8589803521`$ | 0.465792063 | 0.465792923 | 0.465792067 | 0.465845986 |
| $`2^{-15}`$ | 0.465792060 | 0.465793779 | 0.465792067 | 0.465899904 |

On both sets of 36,480 and 48,000 clauses the same deliberately selected conditional quantile yields direct, rotated and site-dephased losses **192, 160, 192**. For each activity five additional random tapes tie across these three outputs in the corresponding layout. Probabilities in the table use the exact coefficients. Assigning every pair opposite bits already costs zero. The control supplies neither a quantum advantage nor a hard YES family.

Replay `python3 experiments/check_sparse_coherent_walsh_outputs_on_native_sat_stars.py` and the [parent checker](../experiments/check_dispersed_gibbs_preparation_and_row_tree_cost.py). Besides both printed layouts, the new test compares a full eight-site density matrix, nine erasure sums and both exact moments by independent convolution. Omitting the controlled phase ties the reduced coherent score $`1079/1600`$. With the phase the site-dephased score is $`81/128`$. The parent replay passes the 56-fault correction, 54 fidelity tests, 36 entropy comparisons and the 92,340 and 121,500 clause controls. Under Lean 4.19 with mathlib on the search path, `lean --trust=0 lean/SparseWalshStarTilt.lean` reports no axioms for either theorem.
