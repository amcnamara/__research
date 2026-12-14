# How many empty fork masks an exact prism draw visits

Grant the serial image, the fixed-core pool counts and the [advance](paying-for-unknown-blue-forks-from-one-viable-prism-core.md) at 6d36b135. The decision-only draw at b470c90d has the claimed law. Even across all attempts of the registered thermal correction, the expected numbers of mask starts and core visits obey the parent's single-floor bounds. But for the implemented order with $b$ forks the **worst $`p`$th moment of mask starts is of order $`2^{(p-1)b}`$** for every fixed real $`p\ge1`$. This includes exponential variance on explicit signed inputs. The result is about this enumeration and the two measured addresses. It gives no lower bound on sampling by other methods or on producing an entire word.

## Independent signed counts

The [checker](../experiments/check_a_late_prism_fork_from_raw_signed_clauses.py) at 74cd8025 permutes the variables, clause order and literal order of each compiled instance. It keeps just the signed rows. The public inverse designates the projection coordinates. The following count uses no routing witnesses, canonical pool pins, maximum-word test, or pool recurrence.

Check that both constant words are legal by reading the signs. Exclude them by two clauses. With an ordinary SAT solver, find a projected word, fix its coordinates and query both possible signs of every other variable by testing the opposite of its current value. Substitute all forced bits. Count the residual exactly with the two literal restrictions of a shortest-clause variable, forcing a singleton when available. A residual with no constraints contributes two to the power of the number of unassigned names. Block the projected word, then repeat. This small independent calculation uses Z3 to check feasibility and forced bits. Counting is exponential in general.

| Source clauses | Declared names | Shuffle seed | Signed names | Cores | Nonconstant words |
|---|---:|---:|---:|---:|---:|
| Opposite units on the same bit | 1 | 37 | 73 | 0 | 0 |
| Alternating unit signs starting positive | 5 | 0 | 280 | 1 | 89,411,558,400 |
| First unit positive | 3 | 2 | 164 | 9 | 16,139,520 |
| $`\neg x_1\lor x_2`$ | 2 | 41 | 121 | 7 | 335,664 |

On the nine-core example the zero-based mask indices are $4,4,4,4,5,5,6,6,7$. Four cores have no double-zero fork, four have one and one has two. Each appears exactly once. The seven-core example has indices $0,0,1,1,1,1,3$, including an empty scan between live groups. Every individual mass agreed.

Here is why counting path choices could change the answer. A fork with both starts zero admits the two continuations at that branch. Its mask nevertheless has the one prescribed private bit set to zero. Fixing that private bit at each fork eliminates all remaining pairs of negative literals. In the resulting dual-Horn system a zero inferred because all positive alternatives vanished holds in every solution. Once no more are inferred, all remaining bits can simultaneously be one unless a clause has failed. The first difference of any other solution from this greatest word is at a one that must be changed to zero. The search partitions by that first difference and repeats on a shorter suffix. Unconstrained bits are included. The depth is polynomial and the explicit stack contains at most a polynomial number of pending children. Finishing a mask and reaching the next word within one mask cost polynomial work. An arbitrary sequence of empty masks costs separately.

## Total work including thermal retries

Let $J$ be the number of cores, $`M_i`$ their masses in search order, $`D=2^{b+1+\lfloor L/5\rfloor}`$ the certified advance from the $L$ common occurrence sites, and $`W=2+\sum_i M_i`$. A correct negative decision sets the credit to zero and never runs the search. Otherwise start with $C=D$ or the actual mass of a verified core. All masses are at least $D$. The probability of continuing at any tested total $T$ is exactly $1/T$ by induction from $3+C$. Adding a nonnegative weight $m$ multiplies the continuation probability by $T/(T+m)$. The decision mode deducts $D$ from the first mass, including the possibility of a zero residual. With a witness, skip that group's contribution exactly once. Either way the last total is $W+1$. Before visiting group $j+1$ the total is at least $3+jD$, and for the first group it is at least $3+D$.

For the 280-name input, all 31 initial masks are empty. The mean number of mask starts per floor call is exactly $32/131$ on the decision alone and $32/89411558403$ on a supplied core. Both give the same unmarked probability $1/89411558403$. The checker supplies a representative tape for each possible stopping interval and records the actual mask starts and yielded cores. It also checks the negative path and the supplied last core on each positive example.

Use $F=2^f$ compatible logical words on $N$ spins and $c2^t$ ground choices per primary word or default, with $c$ odd. Put $R=2N+31$, $`q=(524643/2^{27})^R`$, $e=7R+t-f$. Before restarting, each ground group receives mass $c/((1+c)(1+W))$. A specific logical word of gap $`g>0`$ receives

```math
\frac{2^{-e}}{(1+c)(1+W)F}
\left(\frac{524643}{2^{20}}\right)^R q^{g-1}
=\frac{q^g}{(1+c)(1+W)2^t}.
```

Gap zero is rejected on the second proposal. Thus the trial normalizes to the correct gap weights including the multiplicity of the ground groups, and uses the actual signed probe on the positive-gap proposal. At the floor the probe offset cancels the front inversion on the accepted status. A fair first name gives the pair with that XOR under the parent lift law.

Write $s$ for the trial success probability. Any nonnegative cost incurred solely within the floor subroutine, with mean $B$ for one call, has total expected cost

```math
B\frac{c+2^{-e}}{(1+c)s}\le B(1+2^{-e}/c).
```

Indeed each trial reaches one fresh call with probability $`(c+2^{-e})/(1+c)`$. The trial itself is reached independently of its future coins. Summing the geometric series uses $`s\ge c/(1+c)`$. No independence between the cost of a call and the success of that trial is needed.

For a positive input, $`D\le JD\le\sum_i M_i\le F`$ and $`e\ge13N+217`$. For $x=D$ or $x=jD$ with $`1\le j\le J`$, it follows that $`(1+2^{-e}/c)/(3+x)\le1/x`$. Thus **over the whole draw**, the expected number of begun masks is at most $2^b/D$, and the expected number of group visits is at most $`(1+H_J)/D`$ with $`H_J`$ the harmonic sum. This includes empty prefixes, empty suffixes, deductions and skips. The harmonic sum grows at most linearly in the bit length of the number of possible assignments. The number of trials has mean at most two. The resulting time is expected polynomial with a correct decision supplied.

The [thermal check](../experiments/check_the_full_thermal_retry_charge_for_a_serial_prism.py) at fbde2b19 ran 480 grouped paths for fourteen laws. These use the measured floor populations above and a controlled logical spectrum with $N=80$, $R=191$, twelve ground copies per group and two positive gaps in each probe sector. It groups equal gap and probe outcomes, includes rejected numerator blocks and restarts, then compares exact rational probabilities for both names and both probe offsets. This tests the rate and normalization arithmetic. The spectrum is synthetic. The [printed positive-gap tests](paying-for-unknown-blue-forks-from-one-viable-prism-core.md#positive-gap-at-the-registered-strength) are separate.

## Sharp moment boundary for this scan order

For $`p\ge1`$ let $`S_i`$ count mask starts during thermal trial $i$, zero if it is never reached. A trial is reached with probability at most $`2^{1-i}`$ and starts the enumeration with conditional probability at most $1/(3+D)$ on a viable instance. Since $`S_i\le2^b`$, the triangle inequality in $L^p$ gives

```math
\mathbb E\left(\sum_i S_i\right)^p
\le \frac{2^{bp}}{(3+D)(1-2^{-1/p})^p}.
```

For the lower bound use $b$ serial variables and the single unit $`x_1`$. This also equals the [compiler](../experiments/two_directed_choices_at_a_six_regular_mixed_prism_guard.py) on just that unit with $b-1$ extra names. The serial order assigns the smaller first-fork start to the positive occurrence. Red forces the occurrence to one. A zero at that private blue start would force it to zero, so every active assignment has first mask bit one. The other forks have empty arms and can realize any prescribed mask bits by the ordinary satisfying extension. Thus the first $`2^{b-1}`$ masks are empty and the next one is live. There is one occurrence, giving $`D=2^{b+1}`$.

The first trial already takes the direct floor route with probability at least $1/2$. On the decision alone the conditional probability of beginning this scan is $1/(3+D)$. Hence

```math
\mathbb E\left(\sum_i S_i\right)^p
\ge \frac{2^{p(b-1)}}{2(3+2^{b+1})}.
```

Together the bounds give $`\Theta_p(2^{(p-1)b})`$ for the worst $`p`$th moment. The lower example has $48b+20$ signed names. The [actual first replacement](../experiments/check_higher_moments_of_empty_prism_fork_scans.py) at 185bc977 passed through 1, 4, 32, 512 and 4,096 initial empty masks for $b=1,3,6,10,13$. The lower bound concerns the fixed decision-only implementation. Choosing a different order, acquiring a core or propagating the forced bit in advance changes this test.

A clean archive of the three checks passed with Python 3 and Z3 4.15.4. Run the thermal checker, which calls the full signed counter, then the higher-moment checker. The correct decision and serial-image promises remain essential to the proved scope. The exact pair law by itself does not recover a general satisfying core.
