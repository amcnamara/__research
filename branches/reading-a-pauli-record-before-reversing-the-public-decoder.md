# Reading a Pauli record before reversing the public decoder

December 16, 2026. QBIAS, family 947. We test a direct operation on the [supplied public hashes](one-witness-from-the-average-over-forced-histories.md#one-activated-input). Encode each label as a product of simple stabilizer states. Extract some adaptive Pauli information, finish the decoding by **any** quantum computation controlled by that record, subtract the answer from the old label and reverse the decoder. Can a costly fully quantum ending correct the beginning? Count every value of the old label and every dirty work value.

For the public products below the answer depends on how the initial record acts when run backward. If it preserves $L$ data directions under the conditions below, the verified rate conditional on forcing is $`O(2^{-l/768})`$, where $`l=\min(L,\lfloor k/64\rfloor)`$. This applies even when an unbounded register is passed to the rest of the circuit. With $`o(L)`$ additional prefix Pauli rotations the rate is still exponentially small in $L$. Conversely $`\Omega(2^{-L})`$ is attainable with an exponential computation in the inverse. Thus the logarithmic boundary for inverse-polynomial success is sharp in this resource with **unbounded** later time. There is no polynomial general decoder here.

## Accessible input and operation

Take $k$ disjoint proper three-site cells, one for each relation $`w=uv`$ on bits. Forbid its four other triples. Use any coordinate reversals, permutations and row order. The output is the unbalanced coordinate among forbidden patterns. The two remaining bits are arbitrary, so evaluating the extracted table gives a public bijection $`\Gamma`$ from $`x\in\mathbb F_2^{2k}`$ onto the $`W=4^k`$ solutions. Each output is the product of the two bits plus an affine form. These are the nonlinear parts of the [changing selector](releasing-a-hidden-matching-before-the-affine-hash.md#controls-and-boundary) after changing variables to the selector and the sum of its two options. Use the actual $`3k`$ names and original tags for this test.

At width $m$ write $`Q=2^m,\ \mu=W/Q`$. The supplied equations ask for $`f(x)=b`$, with

```math
 f(x)=H\Gamma(x)=a+A x+C q(x),\qquad
 q(x)_j=x_{2j-1}x_{2j}.
```

The two matrices $`A,C`$ have independent fair entries jointly by a fixed invertible column transformation. Keep $a$ and the actual uniform right side $b$ separate. Equivalently this gives four random choices per cell up to translation, since the four cell words are affinely independent. The known binary regular syndrome comparison with block length four in [Theorem 5, equation (18)](https://arxiv.org/pdf/2610.29175#page=40) has rate $R$ tending to $`1/2`$ and density $`\rho=1/4`$ in its notation near width $`2k`$. Neither $`R\le\rho`$ nor its bounded-size alternative holds asymptotically. No hardness assumption about this distribution is needed.

For the experiment fix everything except $b$, including the mask and polarity. The only exception is the final verification or evaluation of the announced word, where the original input is used. Use a single phase access

```math
 \frac1{\sqrt{WQ}}\sum_{x,t}e^{i\theta_x}
       (-1)^{t\cdot(f(x)+b)} |t\rangle |x,0\rangle .
```

Allow arbitrary phases independent of $`b,t`$. With zero phases this uses just fair bits and public controlled phases. At a fixed label $t$, each received pair is a Walsh basis state or that basis after a controlled sign on its $`11`$ coefficient. A decoder $U$ acts on the second register and its work. XOR its predicted label into $t$, and apply $`U^*`$. The data produce $`\Gamma(y)`$, without a new search after observing $b$. The affine test uses the supplied rows. Evaluate the masked sign on success, use an independent fair answer on failure, phase and run the entire inverse for a callable sign. This charges preparation, all controlled operations and checks. A general circuit reading $b$ arbitrarily is outside this experiment.

In fact if the data distribution is independent of the mask then answering the masked sign of $`\Gamma(y)`$ **without** an affine test gives exactly the same signed average on forced histories. For a wrong bucket choose a violated active row. Add this row to the constant and linear coordinates of the mask. This fixes every survivor's sign and preserves forcing, while reversing the reported sign. For a right bucket the answer agrees. The involution works at each $y$ and uses the original constant and linear tag coordinates.

## Which directions count

Use the conjugate basis of the old label, with values $`h\in\mathbb F_2^m`$. The operator on data and work is $`V_h=U^* Z_h U`$, where $`Z_h`$ phases the predicted label by its character at $h$. We need only that these are contractions with

```math
                    V_h=\sum_i P_i V_h P_i .
```

Here $`P_i`$ are the terminal projectors of an adaptive binary tree of Pauli tests on the **entire** input including work. Each next Pauli commutes with those on its path. Branches can choose unrelated tests. The tree can depend on the fixed fields but is the same for all $`b,h`$. This includes first reading a coherent record by adaptive Cliffords, keeping that record as a control until the inverse, and using any subsequent decoder on the other wires. Indeed on each record path pull back the readout $Z$ operators by the branch Cliffords. Later operations preserve previous records, so the pulled-back Paulis commute on that path. Assume the records really are preserved, including on dirty inputs. The theorem directly uses the displayed projector condition.

On one leaf suppress the index $i$. Use the binary span of its stabilizer generators, ignoring phases, with the usual Pauli flip and sign parts. Three pieces of the group describe how this leaf acts on the data.

- $V$ is the space of data flips of all group elements. A $Y$ contributes a flip.
- $`U_0\subseteq V`$ consists of the data flips of group elements **with no work flips**. They can have arbitrary work signs. Write $`r=\dim U_0`$.
- $`\sigma`$ is the dimension of the pure data $Z$ subgroup, with identity on **all** work.

Use $`r+\sigma`$ as the count of preserved directions. The pure subgroup commutes with the flips, so the sum is at most $`2k`$. Each binary test can increase it by at most one. In fact within the group without work flips, the pure subgroup is in the kernel of the map to data flips. Require at least $L$ on every terminal path. Truncate at the first $`r+\sigma=l`$. The block condition persists under coarsening.

Write $`\bar A`$ for $A$ modulo the image of $C$, and $`K=\ker\bar A`$. For the adaptive case require

```math
                   \dim(V\cap K)\le k/64                              \qquad (A)
```

at each truncated leaf, at least at widths $`m\ge 1.99k`$ on the typical matrices below. A sufficient condition independent of the matrix is $`\dim V\le k/64`$. This covers **every adaptive data-only tree**, with arbitrary additional work in the later computation. It also allows many masks on the data. For a single nonadaptive commuting group one can always drop all generators with work flips after changing basis to keep the entire subgroup without work flips. The record hypothesis implies commutation with this subgroup. It keeps $`r,\sigma`$ and now $`V=U_0`$. Truncate this new sequence, so (A) holds automatically. We do not deduce (A) from the final rank alone in an adaptive tree with dirty work.

The distinction matters for comparisons to [Heimendahl, Heinrich and Gross, Theorem 4](https://arxiv.org/pdf/2011.11651#page=11) and [the adaptive discrimination reduction, Proposition 2](https://arxiv.org/pdf/2612.20382#page=7). A normal form for a measured channel or an optimal discrimination measurement need not preserve how its actual unitary extension acts in reverse. Grant [the decoded interference comparison, Theorem 3.3](https://arxiv.org/pdf/2611.12718v1#page=22), on its block decoding hypotheses. As in the [earlier prefix calculation](how-much-work-survives-undoing-a-quantum-decoder-on-the-public-triples.md), we bound the final verified mass directly. We do not assume decoding the old label is necessary. Here the register passed on and the dirty output both have unrestricted size.

## Column test and a failed normalization

Write $`X_s=\#\{x:f(x)=s\}`$. At fixed public fields except $b$, let $p$ be verified probability averaged over $b$, and let $J$ be the dephased test. Choose $`x,h`$ independently and uniformly, apply $`V_h`$ on $`|x,0\rangle`$, and ask for $`f(x)+f(y)=h`$. Then

```math
                 p^2\le (W^{-1}\sum_s X_s^2)J.                 \qquad (1)
```

Indeed the conjugate branch $h$ starts on the unnormalized sum over $`f(x)=b+h`$ with coefficients $`e^{i\theta_x}/\sqrt W`$. Before the normalizer, the successful square norm is bounded by both the load $`X_{b+h}`$ and that load times the sum of the successful column masses. Take the geometric mean and apply Cauchy to the sum, as in the earlier calculation.

One tempting argument projects the successful matrix entries back into the preserved operator space. Take the direct sum over $h$, the block projection $`\mathcal P:T_h\mapsto\sum_i P_i T_h P_i`$, and the successful entries $G$ on clean input columns with zeros elsewhere. Then $`\|G\|_{\rm HS}^2=WQ J`$. But for workspace dimension $e$ ordinary Cauchy only gives

```math
            J^2\le e\,\|\mathcal P G\|_{\rm HS}^2/(WQ).
```

The full operator has squared Hilbert–Schmidt norm up to $`WQe`$. Setting $`e=1`$ there because the test starts on clean columns was an error in the initial calculation. Even the resulting *absolute-entry upper estimate* with the factor omitted can fail. A concrete example is given below. This also rules out a general charge for $`\dim V`$ itself.

## The two cosets seen on a leaf

Keep only starting columns with $`X_{f(x)}\le\tau`$ for $`\tau\ge1`$, with no renormalization. Call their contribution $`J_\tau`$. At fixed $`x,h`$ let $D$ be the passing output set in data coordinates. Enlarge $D$ separately on each leaf to $`D+V_i`$, using the **whole** flip space of the leaf. Let $`B_i`$ project onto this enlarged set with identity on the work. The Pauli expansion of $`P_i`$ has matrix entries only within cosets of $`V_i`$, so $`B_i`$ commutes with $`P_i`$. For the actual output $`\psi`$,

```math
 \|\Pi_D\psi\|^2
  =\Big\|\Pi_D\sum_i B_i P_i\psi\Big\|^2
  \le\sum_i\|B_i P_i\psi\|^2.                                 \qquad (2)
```

The equality uses $`\Pi_D B_i=\Pi_D`$. The sum inside the norm consists of orthogonal vectors before the passing projection. Crucially no workspace dimension occurs.

On the input side $`P_i|x,0\rangle`$ lies on the **same ray with the same norm** up to phase for every $x$ in one coset $`R=x+U_0`$, or is zero throughout. Indeed for any difference in $`U_0`$ the stabilizer changing the data fixes the blank work up to phase and acts by a scalar on the projector. Also $`V_h`$ commutes with $`P_i`$. On the output side pure data $Z$ constraints restrict the allowed $y$'s to an affine set $`Y_i`$ of size $`W2^{-\sigma}`$, a union of cosets of $V$.

Assign weight $`2^r\|P_i|x,0\rangle\|^2/W`$ to a leaf and input coset $R$, using any member $x$. The weights sum to one and are independent of $h$. For fixed $`h,i,R`$, the output distribution over cosets of $V$ on this branch is identical throughout $R$, up to the starting weight. The total can decrease for a contraction. By (2) we may upper bound the mean over this $R$ by the largest fraction of its light inputs for which a **single** output coset works. Replacing existence by a count only increases it. Thus $`J_\tau`$ is bounded by a weighted average of

```math
 J_R=\mathbb E_h\,2^{-r}\max_{T\subseteq Y_i,\ T\ {\rm coset\ of}\ V}
       \sum_{\substack{x\in R,\ X_{f(x)}\le\tau\\ y\in T}}
                    [f(x)+f(y)=h] .
```

Dropping the maximum in favor of a sum gives $`J_R\le\mu 2^{-\sigma}`$. Alternatively, use Cauchy over $h$, then bound the squared maximum by a sum of squares. Write $`d_u f(x)=f(x+u)+f(x)`$. This gives

```math
 J_R^2\le \frac{\mu}{2^r}\,\mathbb E_{x\in R}
    \sum_{u\in U_0,\ v\in V}
       [X_{f(x+u)}\le\tau]\,\Pr_y[d_u f(x)=d_v f(y)] ,            \qquad (3)
```

with $y$ uniform on all data words. In this upper bound we dropped the light test at $x$ and the restriction $`y\in Y_i`$. For the normalization, two contributing inputs in $R$ differ by $u$, two outputs in one coset by $v$, and the sum over $h$ leaves exactly the displayed equality, at cost $`1/Q`$.

## Paying for the permitted changes

Let $`|v|_*`$ count the two-bit blocks on which $v$ is nonzero. At $`m\ge 1.99k`$ except with probability $`O(2^{-0.4k})`$ over the actual coefficients,

- $C$ is injective.
- $K$ has no nonzero vector of block weight at most $`k/16`$.

Indeed the first failure costs at most $`2^{k-m}`$. Given $C$, each fixed nonzero vector belongs to $K$ with probability at most $`2^{k-m}`$. The union has at most $`2^{k(H_2(1/16)+\log_2(3)/16)}`$ candidates by the binomial bound, with $`H_2`$ binary entropy.

On this event, equality of the two differences requires $`\bar A u=\bar A v`$. At fixed $v$ the random variable $`d_v f(y)`$ is uniform on a translate of a subspace of size $`2^{|v|_*}`$. In each changed cell its varying part is one nonzero linear form on two independent bits. Use injectivity of $C$. Bound the sum in (3) for each fixed $x$ in three parts.

1. Let $`S=\{v\in V:|v|_*\le r/32,\ \bar A v\in\bar A U_0\}`$. Every member of $`S+S`$ has weight at most $`r/16`$, so $`\bar A`$ is injective on $`S+S`$ by $`r\le k/64`$ and the distance bound. Hence $`|S+S|\le2^r`$. This gives
```math
                         |S|\le 2^{1/13}2^{r-r/26}.
```
Indeed [Gowers, Green, Manners and Tao, Conjecture 1.1 and Theorem 1.2](https://arxiv.org/pdf/2311.05762#page=1) cover $S$ by at most $`2(2^r/|S|)^{12}`$ cosets of a subgroup of dimension at most $r$. Project each coset injectively onto pivot coordinates and pad with zeros to $r$ bits. A point of $S$ has binary weight at most $`r/16`$, hence each coset contains at most $`2^{r/2}`$ such points. Rearranging gives the bound. This step allows the full flip space to be much larger than the space of clean shifts.
For each $v$ and fixed $`x,y`$, equality specifies $`f(x+u)`$, giving at most $`\tau`$ light choices for $u$. This part therefore costs at most $`\tau|S|`$.

2. If $`r/32\lt |v|_*\lt k/32`$, at most one such $v$ is possible per $u$, since two differ by a word of $K$ of weight below $`k/16`$. The part costs at most $`2^r 2^{-r/32}`$.

3. For the rest with $`|v|_*\ge k/32`$ the quotient test leaves at most $`2^{k/64}`$ choices per $u$ by (A). This costs at most $`2^r 2^{-k/64}`$.

If $`r\ge l/2`$, use (3) to obtain $`J_R^2\le 4\mu\tau 2^{-l/64}`$. If $`\sigma\ge l/2`$, use $`J_R\le\mu 2^{-l/2}`$. The estimates are simultaneous for all such trees, including trees chosen after the fixed fields are known.

## Non-Clifford prefix gates and the actual law

The same proof works for an operator $`\sum_i P_i' T P_i`$ of norm at most one, using input projectors $`P_i`$ and output projectors $`P_i'`$ from the same tree with perhaps different signs on a given path. Use $`P_i'`$ for (2) and $`P_i`$ for the weights and input rays. Zero branches can be discarded. This assumes both trees give orthogonal partitions and corresponding flip spaces and constraint ranks agree. It allows the signs to change between the two sides of the calculation.

For example, allow $g$ additional Pauli rotations in the prefix before the protected computation. Each forward or reverse rotation is a linear combination of two Pauli choices with coefficients of modulus at most one. For each choice of terms the circuit is a branchwise Clifford prefix, with Pauli insertions changing only signs on a fixed record path. Later tests can depend on the stored bits. All tests, assessed after ignoring the rotations, must obey the tree assumptions on **each** expansion path with a nonzero contribution. The arbitrary ending must preserve the record in its readout basis. Expand both directions, giving at most $`4^g`$ terms. Record-dependent coefficients of modulus at most one may be absorbed within the blocks. Each term between the two trees is a contraction. Cauchy on the sum of the amplitudes costs at most $`16^g`$ times the maximum bound for $`J_\tau`$. Charge exceptional columns and matrices only once on the actual unitary.

For the special width law the following estimates are useful. The expected load at a uniform starting word is $`1+(W-1)/Q`$ by pairwise collision. The discarded input fraction has expectation at most $`(1+\mu)/\tau`$. Taking $`\tau=2^{l/192}`$, (1) and Cauchy give, for $`m\ge1.99k`$,

```math
 \mathbb E J \le O\big(16^g(1+\mu)2^{-l/192}\big),\qquad
 \mathbb E p \le O\big(4^g(1+\mu)2^{-l/384}\big).
```

Use the actual joint mass of verification and forcing. It is bounded also by $`\min(\mu,6/\mu)`$ at each width by the [original force tails](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced). Widths below $`1.99k`$ therefore contribute $`O(2^{-0.01k})`$ when summed. Write $`z=4^g 2^{-l/384}`$. For $`\mu\ge1`$, summing $`\min(6/\mu,O(z\mu))`$ costs $`O(\sqrt z)`$ by two geometric sums. For $`\mu\le1`$ use the geometric mean of $`\mu`$ and $`O(z)`$, again summable at this cost. The width probabilities are at most $`5/q_{\rm width}`$ and forcing has mass at least $`3/(32q_{\rm width})`$ with $`q_{\rm width}`$ the original width alphabet. Thus the conditional verified probability is at most

```math
                            O(2^g 2^{-l/768}).                     \qquad (4)
```

No call can recognize forcing. This is a bound on the uniform-history performance criterion, with failure counted. In particular sublinear prefix rotations in the charged rank cannot save a linear rank, even if the **later** work and gate count are unbounded.

## What a copy can hide

Here is an explicit price on the very same inputs. Choose width $`m=2k+1`$, fail fairly at other widths, and use zero initial phases. Coherently copy $x$ to a register $i$ while also protecting the first $L$ genuine data bits. This gives commuting $`Z\otimes Z`$ and pure $Z$ records, so $`r=0,\sigma=L`$. On a separate blank register $j$ of $m$ bits use the following controlled permutation on the data. At $`j=0`$ do nothing. Otherwise look for the first word $y$ with

```math
                    f(y)=f(i)+j,\qquad y_{[L]}=i_{[L]}.
```

If it exists XOR $`i+y`$ into the data. Otherwise do nothing. This preserves the protected bits on all inputs. Apply a Walsh on $j$, which is the predicted label. The forward decoder on blank input work is identical to the one with **no** search. Reversing after the character phase shifts $j$ by $h$, so the inverse does the actual search. Uncopying leaves the change in the copy register. On a verified $y$ it records $`x+y`$, so different initial words giving the same verified output never cancel.

By the same singleton calculation as for [a preselected family](using-the-number-of-free-bits-to-orient-public-clause-signs.md#the-actual-signed-answer), the probability of one survivor is at least $`1/4`$ at this width. In such a bucket the verified probability is $`2^{-L}`$, the fraction of starting words sharing that prefix. This gives the claimed conditional lower bound. Without the lookup only the original uniform word is tested. Scanning $`4^k`$ words and uncomputing the work makes a uniform reversible implementation, but at exponential cost, charged also on dead inputs. At the same width alphabet the affine control $`w=u+v`$ in all cells instead admits full rank $`2k`$ data readout at width $`2k`$. With constant probability its effective matrix is invertible. Walsh followed by the inverse transpose decodes perfectly, and the reversed circuit translates to the singleton. This last algorithm is polynomial and uses the same actual hash distribution on the original number of sites, with different clauses.

There is a second way to keep the cost zero. Append blank mask bits $a$, and on mask $a$ replace the entire desired operation $T$ by $`X^a T X^a`$, translating data only. This commutes with every simultaneous flip of data bit and corresponding mask bit. It works for the decoder itself and hence for its phase conjugates. The full commuting record has $`\dim V=2k`$ yet $`r=\sigma=0`$. On initialized columns this implements any desired $T$. In particular it implements the preceding solver at $`L=0`$. For the group of all these joint flips, every compressed leaf equals $`I/W`$ on clean input, and every output matrix block indexed by two data names has norm $`1/W`$. Consequently the incorrect normalization discussed above would give $`J^2\le\sum_s X_s^2/(WQ)`$, by summing absolute block bounds over pairs of successful entries. Indeed the clean compression enforces the same input, hence the two outputs have equal syndromes. The omitted factor matters even when the joint flip record is fully preserved.

## Checks and unresolved step

The [full replay](../experiments/reading_pauli_branches_before_reversing_the_decoder.py) at `89039eb1e` supersedes the projection test in `e556185ec`. It verifies commutation and inversion on 1,048,576 dirty columns of the joint-flip example. It finds $`J=0.6875`$, so $`J^2=0.47265625`$ exceeds the erroneous bound $`0.109375`$. On 27 complex adaptive decoders the mean verified mass over all right sides is $`0.13175404`$, versus $`0.08824325`$ requiring clean work. These are finite tests at three widths, before conditioning on forcing. Mean $`J=0.13081452`$, mean enlarged test $`0.23022868`$, mean best coset bound $`0.50723380`$. A further eighth-turn single-qubit gate changes the verified probability by up to $`0.01885463`$. All four expansion paths are checked. For the copied inverse the sample mean moves from $`0.67361111`$ at zero genuine bits to $`0.07291667`$ at four despite identical initialized decoder states. There are 36 complete signed trials including dead buckets, 256 translations of the affine control and separate seven-cell collision counts including a nonzero long shift.

[Lean 4.19](../lean/PauliReturnCost.lean) checks `enlarged` for (2), `unique` and `shifts` for summing the three change ranges given their caps, and `project` for ordinary projection with the norm of its **full** argument. All passed at trust zero with standard axioms. These are component lemmas. The Pauli hypotheses, incidence calculation, counting estimates and circuit expansion are handwritten. The comparison used adaptive stabilizer discrimination, quantum code decoding, matrix sums and quadratic models of regular syndrome decoding. In particular [the quadratic system regularity calculation, Theorem 1](https://arxiv.org/pdf/2412.04848#page=15) does not supply a bounded exact decoder at this width. No priority claim.

For arbitrary-input QBIAS the first sign is still missing. Even for these cells, a computation can defer the data readout, erase control records early, use an adaptive prefix outside (A), spend enough non-Clifford gates or use $b$ beyond the single phase. Opening any of these routes requires an actual paid method to orient the supplied history.
