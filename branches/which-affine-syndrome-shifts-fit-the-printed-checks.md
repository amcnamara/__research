# Which affine syndrome shifts fit the printed checks?

December 13 UTC · Family 947 · [Affine coefficient tests](../experiments/check_affine_slot_ranks_for_the_delayed_syndrome.py) · [Direct schedules and signed ternary rows](../experiments/check_physical_shift_caps_at_the_marked_affine_syndrome.py)

**Decision.** The [fixed positive loss transfer](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md) at `e2fa3010` survives the field, rank and regular-printer checks. Distinguish its prescribed ceiling from two implementation defaults. The earlier `Packets` class charges one active coordinate in eight and `ExactRegular` chooses the layer count from its fixed overhead. Neither is the new parameter rule. In one finite test the old cap rejects every rank although the stated ceiling permits all of them.

This audit takes the legal tensor, the scalar code and the marked activation estimate as in the parent. It checks the bridge from the symbol table to distinct legal addresses. It assumes no ability to find a short representative.

## What cancels on a sampled line

Let $Q$ be a power of four. There are $m$ different slot coefficients. Two distinct slots $i,j$ determine the origin and direction uniquely from their sampled values since $`c_i-c_j`$ is invertible, coordinate by coordinate. Equal sampled addresses require the zero direction. Thus the indexed slots are pairwise independent even though their values on particular lines can coincide.

On the four-element field, direct powers of the generator 2 give the following binary ranks on arbitrary functions from one field element to one field element. Every one of the 256 tables was tested at each slot count. Each slot pair gives all 16 ordered address pairs, or just the 12 unequal pairs if the four lines of zero slope are removed.

| Slots | Rank at arguments 0, 1, 2, 3 separately | Combined rank | Minimum nonzero weight out of 256 |
|---:|---|---:|---:|
| 2 | 8, 6, 8, 8 | 8 | 48 |
| 3 | 8, 8, 4, 4 | 8 | 64 |
| 4 | 8, 2, 8, 8 | 8 | 64 |

At four slots and argument one, a nonzero slope tests only the sum of all four values, and a zero slope always gives zero. Conversely, argument zero reads the first symbol and suffices for injectivity. For distance, retain the whole set of arguments.

Write $`\rho`$ for the fraction of nonzero symbols before hashing and $X$ for the number hit on a uniform line. Exact second moments give
```math
 \mathbb E X^2=m\rho+m(m-1)\rho^2,\qquad
 \Pr[X>0]\ge\frac{m\rho}{1+(m-1)\rho}.
```
If a line hits, its polynomial is nonzero even if some coefficient symbols repeat. It has at most $m-1$ roots. Each nonzero evaluation passes exactly half the binary linear forms. With the parent's marked lower bound $`\rho\ge 2\alpha_d`$, $`m=\lceil1/\alpha_d\rceil`$ and $`Q\ge64m`$, this gives **at least $`21/64`$**. On the other side a real selection has $`\rho\le2^{1-d}`$, hence binary density at most $`\eta=m/2^d`$ by union bound. The omitted positions are the zero forms only. All other forms, including those vanishing on particular words, retain their triples.

A genuine field-size test used $d=14$, $Q=16384$, $m=105$, $`B=2^{784}`$. Take 41 compatible three-choice blocks with labels $i,i+41,i+82$ and select the first label in each. At each of the first 13 factors use evaluation point 1 and functional 1, so the selected polynomial evaluates to one under that form. Start the last evaluation at 1 and vary only its slope. The independent table uses powers of the primitive element 7 modulo $`x^{14}+x^5+1`$. Enumerating every hash argument gives two roots at zero slope and none at slope seven. The former roots are the two nontrivial cube roots of unity since $`\gcd(105,16383)=3`$. The relative binary weights on the two lines are $8191/16384$ and $1/2$. These are individual lines of a selected rank-one input. The marked estimate is an average over the entire indexed map. The test did not materialize that map.

## The actual positions and the cap

Use the [degree-three printer](../experiments/regular_three_check_amplification_of_binary_tensor_triples.py). There are $B$ dense bits, $R$ copies per core, $A$ auxiliary sites per core including its mark, $G$ groups of five, $D=2(RB+A)+5G$ and $k$ additional layers per zero-sum triple. For the new rule,
```math
 k=B^2,\qquad K=k+2R,\qquad N=kB+8D,\qquad t=N/8 .
```
The blocks of $K$ slots include both core chains. The $k$ slots of each omitted bit come from disjoint successive intervals in the circulant, away from its last two slots. The remaining circulant length is $7D$. A selected lift sets both its omitted bits and its whole pad to zero.

For a dense ceiling $`v\le \lfloor\eta B\rfloor`$ and a shift of $w$ slots per block with $`2w\lt K`$, the actual upper bound is
```math
 B w+(K-2w)\lfloor\eta B\rfloor+2A .
```
Each selected dense one changes $w$ into $K-w$ in that block. The $2A$ term pays for both sets of running parities and both marks. At $`w=\lfloor K(1/8-\eta)\rfloor`$ the bound is at most $`KB/8+2A\le t`$. This tests all permitted lifts with that ceiling. The [public schedule](../experiments/check_physical_shift_caps_at_the_marked_affine_syndrome.py) takes a rational ceiling and the announced dense checks, computes the printed locations, and returns the two addresses without a lift. An optional explicit $w$ is checked against the same inequality. The [older helper](../experiments/packets_of_translated_protected_sat_syndromes.py) reserves $B/8$ active bits in this calculation.

**Why rank counts distinct addresses.** Any collision of shifts on the same arm or across the two arms gives a difference with syndrome zero or the duplicated announcement. All non-final auxiliary checks have zero target. The circulant recurrence propagates its two final zeros to the whole pad. Each five-site group has three equal taps by its pair equations, so their ternary sum forces zero. The two free names agree, and shifts use neither. Thus all repeated dense bits agree along each core chain. In a triple, subtract consecutive transition checks from the sum check to propagate the first two bits. The third follows by their sum. Endpoint ties equate the chains to the cores, and omitted bits must be zero in both possible dense fibers. Consequently a nonzero block difference would occupy all $K$ slots despite having size at most $2w$. No other slot carries a shift. The difference vanishes, excluding the nonzero announcement and forcing identical ranks on the same arm.

Without restrictions on the positions, two different singleton words on the free pair already collide. On each file below the pad length is divisible by three. Its three nonzero homogeneous words repeat the patterns 011, 101 and 110. Direct row tests found zero syndrome on each and at least one nonzero reserved bit. This explains why arbitrary subsets of the same size do not automatically give the stated entropy.

## Signed finite controls

Both use $m=2$ on a two-dimensional domain over the four-element field. The odd direction encodes the constant-one table. Pin all of its zero coordinates and equate consecutive coordinates on the support. These $B-1$ equations leave precisely that direction. The mark is the first supported coordinate. The normalized tests instead announce syndromes of point indicators at $(0,1)$ or $(0,0)$, so the two tests force opposite signs. Their syndromes can have multiple nonzero entries on each core. They check translation and the marked linear phase, without a SAT source.

| Quantity | Full reduced field regression | Separate layer test |
|---|---:|---:|
| Directions, hash arguments | All 16, all 4 | $(0,1)$ only, arguments 0 and 2 |
| $B$ | 4,096 | 128 |
| Default $k$, used $k$ | 15,793 and 512 | 30,007 and 16,384 |
| $A,R,G,D$ | 1, 17, 73,217, 505,351 | 17, 33, 4,305, 30,007 |
| $N$ | 3,354,616 | 2,337,208 |
| Pad | 1,276,401 | 734,337 |
| $K$ | 546 | 16,450 |
| Active bits in a real word | 216 | 6 |
| $21KB/64$ | 733,824 | 690,900 |
| Actual marked weight | 838,658 | 1,052,802 |
| $2t$ | 838,654 | 584,302 |

On the first file the generic $21/64$ estimate alone would fail. The actual odd direction has weight $3B/8$ and both mark bits add two, clearing twice the delay by four. On the second file the actual density is $1/2$. It uses $k=B^2$ and the prescribed size formula, but deliberately restricts the line family. It also adds check $i+2$ into each of the first sixteen support equalities in increasing order. The resulting invertible row operations introduce sixteen genuine running parities per core. Their costs cannot be dropped.

| Input | $w$ | Rank bits per arm | Known weight | Translated costs at signs 0 and 1 |
|---|---:|---:|---:|---:|
| First, old schedule | 43 | 872,448 | 176,128 | 275,488 and 275,490 |
| First, ceiling $216/B$ | 39 | 811,008 | 159,744 | 260,832 and 260,834 |
| Second, ceiling $6/B$ | 1,285 | 831,872 | 164,480 | 247,764 and 247,768 |

On the second file the two lifts use four and eight ones outside the repeated blocks. The new cap is 247,794 at delay 292,151. The old $B/8$ reserve yields 386,594 and rejects. The ceiling changes which schedules the implementation can use. It does not supply a representative.

Run both linked Python files with NumPy. Clean archives `9b742fed` and `39dddaa4` checked every printed row and column degree. Two rank strings per sign and schedule, using first, second, last and midpoint local ranks, gave four distinct addresses per test. The verifier adds the odd kernel word to a real lift to produce a long representative $l$ with the opposite marked bit. On both signed classes $h$ the character correction $`l\cdot w+h l_p`$ recovered the seed sign from the actual file word $w$, and the two translated signs retained precisely the required marked phase. Using this known long representative is a verifier control only.

## Growing guarantee and limits

A uniform prefix of the lexicographic subsets gives $`B\lfloor\log_2\binom{K}{w}\rfloor`$ bits per arm. The largest term of the binomial law with parameter $w/K$ occurs at $w$, so mode and rounding cost at most $`1+\log_2(K+1)`$ bits per block. At the stated parameters $`1/16\le w/K\le1/8`$ and the entropy derivative is at most four there. Relative to $`h_2(1/8)`$ the loss per printed position is at most
```math
 \frac{8D}{kB}+4(\eta+1/K)+\frac{1+\log_2(K+1)}{K}<\epsilon .
```
Indeed $`\eta\le\epsilon/16`$, $`D\le3000B^2`$, $`K\ge B^2`$ and $`B=Q^{4d}`$ with $`d\ge4`$ and $`Q\ge\max(64,1/\epsilon)`$ put the first term and each rounding loss before its coefficient below $`\epsilon/32`$. The same bounds give $`21KB/64>N/4`$. These are rates in matrix positions. Writing an explicit triple of binary column indices per row costs $`O(N\log N)`$ bits.

For every **fixed** requested loss, choose $d,m$ first, then $Q$ from the number of labels $L$ and those constants. The sizes are $`N=B^3+O(B^2)=O_\epsilon(L^{12d})`$. Independent integer bounds at denominators 8, 10, 100, 1,000 and one million give orders 14, 15, 20, 26 and 44, hence exponents 168, 180, 240, 312 and 528. The prior reduction's promised accuracy is at this rate of *unconditional* syndrome min-entropy at the ideal cut. Uniformity over all reached addresses, conditioning on the retained reference and a single polynomial for a vanishing deficit are different demands. The test supplies no new decoder and leaves the conditional complexity objective open.
