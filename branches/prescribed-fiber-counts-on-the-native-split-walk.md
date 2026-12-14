# Prescribed fiber counts on the native split walk

After any fixed positive clock time, the genuine passive-start walk stays a linear Hamming distance from every word in a prescribed polynomial list whose active core population is linear. This holds simultaneously throughout every polynomial time window. The list can depend on the sampled initializer and the printed instance. The conclusion follows by comparing the actual count of ones in each occurrence fiber with a separate prescribed count for that fiber. It applies to both passing and failing words.

## Tracking a different count in each fiber

Use the original unit-rate walk, its actual passive initialization and the notation of the active-cut result. Let $M$ be the number of mixed occurrence fibers, $R$ the number of active sites, $B$ the size of the outgoing active cut and $G$ the number of pinned-shore sites with a nonzero core or guard. In units of the actual continuous-time generator $L$, that result gives

```math
 V=M-3G/10-B/5,\qquad 3LM\le92M-80V.
```

With any prescribed polynomial confidence, $`V\ge-O(\sqrt{k\log k})`$ and $`M\ge3R/20-O(\sqrt{k\log k})`$ throughout a polynomial horizon, where each shore has $k$ sites. The error can be taken to be any fixed positive fraction of $k$ with exponentially small failure probability. [Active-cut proof and original clock convention](mixed-copy-fibers-on-the-active-split-expander-cut.md)

For each fiber $F$ of length $`d_F\in\{6,7,8\}`$, choose an integer target $`j_F`$ from $1$ to $`d_F-1`$. Write $`s_F`$ for its number of ones. Let $`Y_h`$ count mixed fibers satisfying $`|s_F-j_F|\le h`$, so $`Y_6=M`$. For $`0\le h<6`$,

```math
                       3LY_h\ \ge\ Y_{h+1}-17Y_h .
```

Indeed, a mixed cyclic word has a $10$ descent. The two available copy updates at that descent respectively increase and decrease the number of ones. At distance $h+1$, one of these choices moves toward the target and leaves the fiber mixed. The rate of this choice is $1/3$. A counted fiber can lose membership on at most $`d_F`$ work choices and twice the number of descents in copy choices. This totals at most $`d_F+2\lfloor d_F/2\rfloor\le16`$ in three times the generator. Pad holds leave all counts unchanged. These bounds apply with any exterior and use no independence between fibers.

Set $`c_h(t)=((1-e^{-t})/109)^{6-h}`$ for $`h<6`$, $`c_6=1`$, and $`Z_h=Y_h-c_h M`$. Then $`3c_h'+109c_h\le c_{h+1}`$, since $`3(6-h)\le109`$. Substitution gives

```math
       3(\partial_t+L) Z_h+17Z_h\ \ge\ Z_{h+1}+80c_h V.
```

At time zero all six charges are nonnegative and $`Z_6=0`$. Applying the stopped-band estimate successively from $h=5$ down to zero gives, simultaneously throughout a polynomial horizon,

```math
     Y_0(t)\ \ge\ \left(\frac{1-e^{-t}}{109}\right)^6 M(t)
                      -O(\sqrt{k\log k}).
```

To see the concentration step, stop if a preceding charge drops below $`-\eta k`$. In a band from $-uk$ to $-uk/2$, the displayed drift gives $`(\partial_t+L)Z_h\ge c u k`$ for a numerical $`c>0`$ when $u$ is a sufficiently large fixed multiple of $`\eta`$. Jumps are bounded and their total rate is $O(k)$. For $`\lambda`$ a sufficiently small fixed multiple of $u$, the negative exponential $`e^{-\lambda Z_h}`$ is therefore a supermartingale within the band. Its time derivative contributes exactly the first-order drift term. Each downward traversal costs $`e^{-\Omega(u^2 k)}`$, including a bounded entrance overshoot. Between marks the charge is nonincreasing, so the number of separate attempts is bounded by one plus the number of marks. This number is polynomial with exponentially high confidence on each polynomial clock horizon. The argument yields arbitrary polynomial confidence at the displayed square-root scale and exponential confidence at any fixed linear slack. It is uniform over the chosen targets. The list may be chosen from the sampled initializer. Conditional on any initializer satisfying the preceding charge bounds at time zero, the future-clock estimates are uniform in the targets. The unconditional passive-start guarantee pays the probability of a bad initializer once.

## Distance from a list of candidate words

Fix $`\tau>0`$, put $`c=((1-e^{-\tau})/109)^6`$, and take a candidate word $D$. Choose $`j_F`$ different from $`D`$'s count in fiber $F$. Every fiber counted in $`Y_0(t)`$ then supplies at least one Hamming disagreement with $D$. For $`t\ge\tau`$, writing $d$ for the clone distance gives $`d\ge cM(t)-O(\sqrt{k\log k})`$. Changing one clone changes $R$ by at most one. Hence

```math
       d\ \ge\ \frac{3c}{20+3c}R(D)-O(\sqrt{k\log k}).
```

A polynomial union bound covers every member of a list fixed before the subsequent update clocks are sampled. For $`R(D)\ge\alpha k`$ at fixed $`\alpha>0`$, any sufficiently small fixed reduction in the displayed linear coefficient gives exponential confidence. The same lower bound holds for full-word Hamming distance, which also counts private pads. For registered observations, the probability of fitting more than $`128k\tau`$ marks before time $`\tau`$ is exponentially small, since the total rate is at most $64k$. Until absorption the registration rate is at least one, so any polynomial number of steps is covered by a polynomial clock horizon with exponentially high confidence; an absorbing word has no mixed fibers. This also permits an adaptively chosen observation time within the stated window.

A list may also be refreshed at a stopping time $`(\sigma)`$ using the history through $`(\sigma)`$. Start the six comparisons at that time with $`(c_{h}(t-\sigma))`$. All six $`(Z_{h}(\sigma))`$ are automatically nonnegative. Stop the restarted comparison if the original $`(V)`$ crosses its lower barrier. The strong Markov property bounds the probability of a traversal before this stop uniformly in the observed state and the chosen targets. The passive-start probability that the original barrier fails anywhere is paid once over the whole horizon. A union bound handles polynomially many such lists and refresh times. Each list then has the same distance guarantee from age $`(\tau)`$ onward. In particular, a dense word saved from the trajectory is linearly far from later words after that fixed clock delay. For polynomially many registered refreshes, $`(128k\tau)`$ subsequent updates suffice for this age except with exponentially small probability, by the same Poisson domination conditional on each refresh history.

In particular, the previously exhibited passing word with one three-minority core on each donor and otherwise coherent fibers contains no mixed fiber with exactly one zero. It also contains none with exactly one one. Either prescription excludes a linear neighborhood of that growing control once $`t\ge\tau`$. On the 128-site-per-shore fixture its literal loss is 30 against the strict cutoff 64.

## Passing examples that meet polynomially many count tests

Fix any polynomial list of target-count prescriptions, including the constant value three. On the same packing of $j$ disjoint donor pairs fill each donor's first core and place a single consecutive run of ones in its second core. Choose the $2j$ run lengths independently and uniformly from $`1,\ldots,d_F-1`$. These are exactly the mixed fibers, so $`M=M_c=2j`$. Start each run at the same slot as in the published three-minority control. Its length changes from three to an integer between one and seven, so at most four bits change per donor. Each such bit belongs to one work triple. There is still exactly one descent per donor second core, and its complementary pad pair charges exactly one failed clause at every pad value. Thus the new loss is at most $6j+8j=14j$. A sufficiently small fixed density $`j/k>0`$ gives strict passage. The active sites and outgoing cut are unchanged.

For each prescribed test every donor second core matches with probability at least $1/7$, independently across those cores. With probability $`1-e^{-\Omega(j)}`$, all polynomially many tests therefore have $`Y_0\ge M/14`$. This exceeds every required $`c_h M`$ for $`h<6`$. The constant-three test supplies enough fibers with minority count at least three for the preceding depth inequalities as well. These are static passing words. Estimating the chance that the actual walk visits the dense passing set, or reaches the sparse passing basin, remains open. [Local marks and passing controls](../experiments/check_extreme_mixed_split_fibers.py)

The checker tests 20,160 target windows on all 448 local words, then compares 3,024 drift values against the genuine printed updates. On the same 128-site-per-shore fixture, changing two donor second cores to have respectively one zero and one one gives loss 31. This word satisfies both singleton-count inequalities and still has eight fibers of minority depth three.
