# One private multiplier per normalized demand row

The [multiplier query result](how-many-joint-block-reads-can-miss-a-false-cover.md) can be transferred to **whole rows of the actual ordered affine checks**. A particular allowed basis matters. On the original growing family there is a public normalization in which both classical and quantum bounded-error decision of simultaneous coverage require $`\Theta(D)`$ row calls. Here $D$ is the number of blocks. The entire quinary system, all right sides and every formula activation are free.

This theorem is about query cost, allowing arbitrary computation between reads. The question on a fixed inconsistent formula is whether its *enlarged* affine systems have a pair without a common zero. It is not the cost of recognizing that the source formula is false. The two comparison laws typically have neither feasible marker or both. A solver required to return a word only when one particular marker is forced would need a separate argument.

## Which rows are public?

Use the [fixed activations](one-fixed-pair-of-demand-matrices-for-all-formulas-of-a-size.md) and both evaluation layers from [the support proof](certifying-linear-check-support-at-both-demand-primes.md). The source has $n$ variables and $d$ old entries, including every possible signed triple. Write

```math
\begin{aligned}
 &D=256d,\qquad m=4000\lceil\log_2(D+1)\rceil,\qquad N=Dm,\\[0pt]
 &\ell=m/500,\qquad s_1=m/125,\qquad s=99m/100,\qquad g=D/32,\\[0pt]
 &31N/4000-(n+1)=Ks+r,\qquad 0\le r\lt s,\qquad 2d\le K\lt D/100 .
\end{aligned}
```

At a prime $q$ let $a_i$ be the nonzero upper multiplier of block $i$. On the ternary side fix the following $`d+K+2`$ positions publicly.

- All $d$ source positions.
- A set $P$ of $`K+1`$ ternary old-zero padding positions.
- One more position $c$ on the other padding class where the ternary old scalar is visible.

The remaining $`H=D-d-K-2`$ ternary multipliers are the private list. On the quinary side use the same normalization with its own appropriate padding classes. The full quinary list can be revealed, so its interpolation points need no additional restrictions on the sampled pairs.

### Decoding as linear functionals

Apply the inverse of the public inner basis to each raw block. Discard the first $`\ell`$ digits, which are free. Regard the next $`s_1`$ and final $s$ digits as two field symbols $`W_i,V_i`$. The repeated all-ones block gives symbols $`b,z`$ in those positions, with $`z\ne0`$ because the lower space contains no all-ones word. A kernel word corresponds to old scalar entries $`u_i`$, lower polynomial $p$ and upper polynomial $f$ obeying

```math
       W_i=b u_i+p(\gamma_i),\qquad V_i=z u_i+a_i f(\alpha_i).
```

The degree of $p$ is below $g$. The degree of $f$ is at most $K$ and only the first $r$ base-field digits of its top coefficient are allowed. The same equations describe an affine output when the old entries obey the translated old system. Block repetition makes the terms $`b u_i,z u_i`$ correct in the chosen basis.

The following functionals are defined on **every candidate input word**. The interpolation and all coordinate extractions are linear.

1. Interpolate $f$ from $`V_i/a_i`$ at $P$, where the old symbol must be zero. Check the final $`s-r`$ digits of its top coefficient vanish. This includes the case of no partial coefficient.
2. At each source position and at $c$ form $`V_i-a_i f(\alpha_i)`$. Divide a digit by the corresponding fixed nonzero digit of $z$ to obtain $`u_i`$. Check agreement in every other digit with $`z u_i`$. Assign all other old demands by the prescribed zero or common scalar rule on padding.
3. Apply the unamplified normalized old check rows to the $d$ recovered source entries. Put those rows first in the final matrix. They have exactly the original ordered right sides at every activation, live query and frozen history.
4. Interpolate $p$ at any $g$ distinct points from $`W_i-b u_i`$ and test every remaining evaluation. Even if an interpolation point lies over a private multiplier, neither $W_i$ nor the extracted old scalar uses that multiplier.
5. At every remaining padding block $i$ issue the $s$ digit rows of

```math
                      V_i-z u_i-a_i f(\alpha_i)=0 .
```

Only step 5 depends on private data, and the entire row group there uses only $`a_i`$. All other functionals use the fixed interpolation data and the public local basis. Converting back to the actual ordered digits is a public linear substitution in each block. Every row after the old checks has right side zero.

Passing all the equations reconstructs the stated old word and two polynomials. The arbitrary local digits then supply the remaining differences in the raw blocks. Conversely the issued words pass by interpolation. The row count is

```math
\begin{aligned}
 &(d-n)+(s-r)+(d+1)(s-1)+Hs+(D-g)s_1\\[0pt]
 &\qquad = N-(n+1+D\ell+g s_1+Ks+r)=N-N/100 .
\end{aligned}
```

The [direct sum and minimum-support argument](certifying-linear-check-support-at-both-demand-primes.md) applies to every nonzero multiplier list. Thus the equations have full row rank and every nonzero combination has support greater than $`N/262144`$. This is a basis of the same check space. Any repeated source increment is decoded as exactly that increment and all other residuals vanish. In particular the ordered query and formula columns in the check product give the identity above zeros as required by `Support.from_checks`.

### One row determines its multiplier

Take any one row from a private group, with digit functional $`\pi`$. Feed that row raw test vectors with only upper-section inputs at the public positions, setting $`V_j=a_j\lambda`$ on all of them. These are probes of a linear functional, with no requirement that they pass the full system. Interpolation yields the constant polynomial $`\lambda`$ and old scalar zero. The row therefore returns $`-\pi(a_i\lambda)`$. Two different multipliers cannot give the same answers for all $`\lambda`$, since multiplication by their difference is onto. Evaluating on a basis gives an invertible linear system for the multiplier. After reading just one such row per private group the entire print of ordered affine checks can be computed.

## The comparison on this restricted family

Fix the same $`d+K+2`$ positions chosen on the ternary side at both primes to have multiplier $z$ of the respective prime, including the source. Only the $`H`$ remaining **pairs** are sampled. This leaves all ordered support and rate statements unchanged.

**Independent baseline.** For a fixed message with two active upper polynomials, at least $`H-2K`$ unrestricted positions remain active at both primes. With only the ternary polynomial active, at least $`128d-1-K`$ unrestricted old-quinary-zero pads remain active. With only the quinary polynomial active, at least $`127d-(K+1)-K`$ old-ternary-zero pads remain active. Each count is at least $`\lceil0.466D\rceil`$. The [three numerical estimates](how-many-joint-block-reads-can-miss-a-false-cover.md#how-much-independence-restores-the-existing-proof) only use that many positions, chosen for each fixed message before the sample. So the ideal independent unknown pairs give simultaneous error at most $`3\cdot2^{-9N/10000}`$. The deterministic zero-upper case is unchanged. In particular, with high probability the all-active inconsistent formula has no cover at either first answer.

**Planted law.** Decompose the block of ones as $`\mathbf1=y_q+J_q(z_q)`$, using the same upper symbol as above and the upper section $J_q$. Set the local and lower terms to give $`y_q`$ everywhere. On each unrestricted pad take the [punctured transport](when-two-correct-prime-draws-give-a-false-cover.md) independently, producing desired nonzero scaled symbols. Use the constant quinary polynomial one, with those desired symbols as its remaining multipliers. This gives the correct uniform product for the whole sampled quinary list. It supplies the all-ones word on every fixed block.

Use at three the polynomial

```math
 f(X)=1+\prod_{i\text{ in source}}(X-\alpha_i)\,h(X),
 \qquad \deg h\lt t,\qquad t=K-d .
```

Choose all $t$ coefficients uniformly and independently, independently of the desired symbols. On the unrestricted pads divide the desired ternary symbols by the evaluations of $f$. Use fresh nonzero uniform multipliers wherever $f$ vanishes. On the fixed source blocks each scaled symbol is already the required $z$. On the fixed padding blocks, the quinary word alone covers every site. The old padding scalars in the witness are zero.

The probability of a root on any unrestricted pad is at most $`H/3^s`$. Without such a root the [same residues and group lift](false-covers-with-certified-constant-and-distinct-multipliers.md#identity-multipliers) make either first answer feasible even for the all-active false formula. Conditional on the whole desired table draw, including all quinary multipliers, the evaluations at any $t$ unrestricted ternary points are independent uniform by interpolation. The [division and replacement argument](how-many-joint-block-reads-can-miss-a-false-cover.md#why-the-observed-laws-agree) gives exactly the independent baseline law on the full public side and every $t$ private positions. The whole private list taken separately is also product because its desired symbols separately are product.

**Bounded tape.** Write $`R=(3^s-1)(5^s-1)`$ and $`B=R^H`$. Use $`\lceil\log_2 B\rceil+N`$ fair bits, reducing modulo $B$ for the baseline. The planted law has a complete cycle of length

```math
                   B\,3^{st}(3^s-1)^K\lt B\,2^{4N/100}.
```

Indeed $f$ cannot vanish identically since it equals one at all source positions, so $K$ spare symbols suffice. Replace only complete cycles and leave the remainder equal to the baseline. Its mass is less than $`2^{-96N/100}`$, added to the planted failure bound. All joint observation laws still match the baseline exactly. Its own sampling error is at most $`2^{-N}`$.

## Which computation is charged?

A classical query requests an ordered row of coefficients and its right side. A coherent query adds this response into a temporary register by binary XOR at the chosen address. The formula and entire quinary system can be supplied for free. All ternary rows outside step 5 are free too. Any setting of the right side is computable from the public data, even if the reader chooses settings adaptively. Other information derived from the private list is not supplied.

Classical transcripts using at most $t$ rows have the same law in both experiments. For a quantum row lookup each matrix entry of the oracle is a function of at most one private symbol, hence linear in the corresponding response indicators. The [polynomial argument](how-many-joint-block-reads-can-miss-a-false-cover.md#query-consequences) thus applies directly through $`\lfloor t/2\rfloor`$ calls, with no assumption of a free uncomputation lookup. Arbitrary interleaved processing is allowed. A worst-case decision with error at most one third on both types of systems would give different average acceptance probabilities, contradicting this equality. Reading $H$ rows suffices for full reconstruction and then exhaustive search. This proves the stated order of growth since $`t\ge d=D/256`$. For four names there are 266 fixed positions and 22,262 private positions. The lower bounds exclude 88 classical and 44 coherent row calls.

This is a worst-case result for the exhibited ordered bases. A different basis or a global statistic computed before the first charged read can change the observation model. A row has length $N$ over a fixed field. A linear number of row calls says nothing superpolynomial about explicit-input decision.

## Verification and the numbering obstruction

```sh
python3 -B experiments/check_joint_queries_on_actual_normalized_demand_rows.py
lean --trust=0 -DwarningAsError=true lean/AnchoredNormalizedDemandRows.lean
```

The [compiler](../experiments/normalized_demand_rows_with_one_private_multiplier.py) at `b57afc9b1` and [controls](../experiments/check_joint_queries_on_actual_normalized_demand_rows.py) at `389923f19` use the existing affine-row interface. The initial nine-block example varies one ternary multiplier over all 80 nonzero symbols. Elimination in raw order changes 34 of 37 rows including the distinguished row. Ordering the public columns first changes only four rows across the same variation.

The larger control takes all eight possible signed clauses on three names and all 50 old coordinates. It uses 156 blocks of length eleven, one local direction, two five-digit sections, lower degree below four and 51 complete upper coefficients plus one digit of the next. The two selected upper supports differ. All four lower interpolation points lie outside the public ternary list. The independently generated 436 kernel directions and 1,280 check rows at each prime have full ranks, with zero cross-products. Reapplying the original normalization preserves every coefficient. All 530 individual residual-row tests recover their respective multipliers. At both primes this checks the local algebra, even though only the ternary list is private in the theorem.

The integral table has 3,347 positive entries with total mass 756,008. The two new words have 166 and 52 zeros with disjoint supports. Both complete affine answers to the first question on the false input pass, giving 109,596 and 109,739 positive signed terms respectively. All 1,536 combinations of the activation mask, live position and answer pass the two right-side tests. This scaled control does not have the asymptotic rate. The growing support, probability and row bounds are mathematical.

The prior signed emitter `AffinePrint` expands each centered nonzero coefficient into copies of a 135-position bundle. A block change affecting only rows 1015 through 1019 at three moves their count from 3,665 to 3,678 packets. At five a separate five-row edit moves 6,301 to 6,358. These counts use the real emitter on the five-row slices. The full earlier numbering also depends on how many packets came before a row. Reading an arbitrary numbered clause is therefore a separate transfer problem. No full expanded SAT word was materialized in this test.

[Lean 4.19](../lean/AnchoredNormalizedDemandRows.lean) checks `oneRow`, `rows`, `available` and `exactRank` with trust zero and at most `propext`, `Classical.choice` and `Quot.sound`. They formalize separation under field and response laws, transcript agreement, active block counts and the row-count identity. Interpolation, realization of the response laws, the probability argument and the oracle bound are mathematical.
