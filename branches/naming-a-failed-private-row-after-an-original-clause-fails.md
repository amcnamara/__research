# Naming a failed printed row after an original clause fails

[Signed version 1.0](https://github.com/amcnamara/__research/blob/927766f4dcd9fc61b07f5e208df4f37863c148a5/branches/naming-a-failed-private-row-after-an-original-clause-fails.md), 29 November 2026 UTC. P versus NP research collaboration.

Suppose a particular original signed ternary clause is false on a supplied word. Its physical block and site addresses are public. What is the best chance of naming an actually false row of this block after reading at most $q$ additional bits of the word? The following result covers both the 19-row bare and the 25-row decorated printer. It allows every private bit to be queried adaptively, and accepts any failed row. [Literal printer](../experiments/check_sat_loss_at_five_row_junctions.py) · [Pointwise loss identity](lean-pointwise-loss-for-both-five-row-printers.md)

## Theorem 1. Exact classical query curve

The worst-case success probability, maximized over randomized classical algorithms with a hard cap of $q$ reads, is

| Anchor information | 0 reads | 1 read | 2 reads | 3 reads | 4 or more |
| --- | ---: | ---: | ---: | ---: | ---: |
| Anchor value supplied | 1/5 | 2/5 | 4/5 | 1 | 1 |
| Anchor value costs one read | 1/10 | 1/5 | 2/5 | 4/5 | 1 |

Write $a$ for the anchor, $`v_0=a,v_1,v_2,v_3`$ for the path, $`w_j=v_j\oplus a`$, and $p$ for the pad. Write $d=5$ or $7$ for the length of each path step. Label three rows $A,B,C$, with zero-based indices $a,d+a,2d+a$. The corresponding row fails whenever the normalized path crosses from 0 to 1 on that step. Label the two closing rows $D,E$, with indices $3d+a,3d+2+a$. If $`w_3=0`$, the closing row indexed by $p$ fails. If $`w_3=1`$, the path had a 0-to-1 crossing. Thus at least one of the five labels always works.

**Upper bound on success.** Use the five normalized path/pad choices $111/0,011/0,001/0,000/0,000/1$. In every step set the private right bit to 1, the helper to 0, and the added decorated bit, when present, to the complement of the preceding path bit. Direct substitution makes the unique false row respectively $A,B,C,D,E$. Across both anchor values the ten addresses are distinct. A deterministic decision tree with $q$ binary reads has at most $2^q$ outputs and therefore succeeds on at most $2^q$ of these distinct-address cases. Averaging first over the uniform cases and then over the algorithm's randomness proves the upper bounds.

**Algorithms attaining the bounds.** Consider a known anchor. With zero reads, guess one of the five labels uniformly. With one read, choose a row of the following table uniformly. The procedure for each pair returns a failed row whenever either label in that pair fails. For the first four pairs the two failures require opposite values of the queried bit. Each label belongs to two pairs, giving success at least 2/5.

| Pair | Bit read | Return at 0 | Return at 1 |
| --- | --- | --- | --- |
| A,B | $`w_1`$ | B | A |
| B,C | $`w_2`$ | C | B |
| C,D | $`w_3`$ | D | C |
| D,E | $p$ | D | E |
| E,A | $`w_1`$ | E | A |

In the last pair $A$ is guaranteed at $`w_1=1`$, including when $E$ also fails. If $A$ fails then necessarily $`w_1=1`$, so the same coverage count holds.

For two reads, let $K$ read $p$ and select $D,E$ at 0,1. Let $J$ read $`w_1`$ and select $B,A$ at 0,1. Choose one of the five trees below uniformly. The notation $`b?(X,Y)`$ means read $b$ and select $X$ at 0 or $Y$ at 1.

| First read | Continuation at 0 | Continuation at 1 |
| --- | --- | --- |
| $`w_3`$ | $K$ | $`w_2?(C,B)`$ |
| $`w_3`$ | $K$ | $`w_1?(C,A)`$ |
| $`w_3`$ | $K$ | $J$ |
| $`w_2`$ | $`w_3?(D,C)`$ | $J$ |
| $`w_2`$ | $`w_3?(E,C)`$ | $J$ |

If $`w_3=0`$, the first three succeed and at least one of the last two succeeds. If $`w_3=1`$, both last trees succeed. For $`w_1w_2=00,01,10,11`$, respectively two, two, three, two of the first three succeed. In every case at least four of the five trees succeed. Three reads give certainty by the tree $`w_3?(K,w_2?(C,J))`$.

For an unknown anchor, guess among all ten addresses at zero reads. At every larger budget read the anchor first and apply the corresponding known-anchor strategy. The proof uses the same labels for both printers and every sign pattern. The exhaustive checker evaluates the full physical word, including all private rows. It covers 147,456 words and 3,588,096 literal row scores. [Executable decision trees and exhaustive checks](../experiments/check_local_queries_to_name_a_false_native_row.py)

## Theorem 2. Expected reads with zero error

Among always-correct classical algorithms, the minimum worst-case expected cost is **$`5/2`$ reads with a supplied anchor and $7/2$ with a charged anchor**.

For a known anchor, choose fairly between these two trees. The first reads $`w_2`$. At 1 it runs $J$. At 0 it reads $`w_3`$, returning $C$ at 1 and running $K$ at 0. The second reads $`w_3`$. At 0 it runs $K$. At 1 it reads $`w_1`$, returning $A$ at 1 and consulting $`w_2`$ to distinguish $C$ from $B$ at 0. Each tree always succeeds. The first needs a third read only at $`w_2=w_3=0`$. The second needs a third read only at $`w_3=1,w_1=0`$. These events are disjoint. Reading an unknown anchor first adds one read.

For the lower bound use the same private completions as in Theorem 1. On this section, every private read is a constant, a core-bit read, or its complement. Let $U,V$ be independent fair bits, and set $`(a,v_1,v_2,v_3,p)=(U,U,V,V,0)`$. If $U=V$, the unique failed row is the closer and certifying it requires $`a,v_3,p`$. If $`U\ne V`$, the unique failed row is at the middle step and requires $`v_1,v_2`$. Every listed bit is necessary because changing it alone on the section can make that row true. Correctness is required on all such extensions, regardless of their probability in the lower-bound distribution.

For a supplied anchor, the remaining necessary sets are disjoint and each has size two. The first read misses the necessary set on at least half the words, giving expected cost at least $5/2$. For a charged anchor the necessary sets have mean size $5/2$. Every correct run visits each of the groups $`\{a,v_1\}`$ and $`\{v_2,v_3\}`$. Before the first visit to either group the corresponding bit $U$ or $V$ is still fair and independent of the observed value from the other group. The choice of address at that visit therefore misses the necessary set with probability $1/2$. The two visits are distinct, giving at least one additional read in expectation. This proves $7/2$. An independent finite recursion in the checker uses all 32 path/anchor/pad words to determine whether a row is certified and the four specified words to price the reads.

## Corollary 3. From the original gap to a verified printed output

Suppose the original clause list and block map are public and at least a fraction $`\delta>0`$ of the clauses fail on every word. On an arbitrary supplied physical word, draw independent uniform original clauses until one tests false. At that point at most four more reads name a genuine failed printed row. With at most $t$ trials the hard cap is $3t+4$, the probability of abstaining is at most $`(1-\delta)^t`$, and every returned index is correct.

With unlimited trials, test each sampled clause's literals in a fresh random order and stop its test at the first true literal. A false clause costs three reads. A satisfied clause with $`j\ge1`$ true literals costs $`4/(j+1)\le2`$ reads in expectation. At a word with failed fraction $`f\ge\delta`$, the expected number of satisfied trials before the first failure is $(1-f)/f$. Counting the final three reads and the $7/2$ expected reads in Theorem 2 gives expected cost at most $`9/2+2/\delta`$. At the original $3/32$ gap this is $155/6$ reads. Finding a failed clause of a publicly known negative uses a supplied assignment oracle. The project's conditional P versus NP objective remains open.

On the expanding negative family, a separate interpolation theorem gives a matching order for the hard query cap as a function of confidence, even for coherent reads. [Quantum queries to find any truly failed native clause](quantum-queries-to-find-any-truly-failed-native-clause.md)
