# How few input parities and later negations already give all circuits?

The [ordered pair](one-ordered-pair-after-a-parity-sketch-and-adaptive-monotone-questions.md) survives rank $r$ and $j$ later NOTs when $`r2^j`$ is sufficiently small compared with the bit length $n$, with a second restriction on $j$. It would be useful to remove the joint restriction while keeping both $`r=o(n)`$ and $`j=o(\log n)`$. But **these two separate restrictions already permit every polynomial-size Boolean circuit**. In fact one fixed parity sketch and a shared inverter work for all of them at each length. This includes arbitrary reuse, cancellation and both signs of every raw input. The sketch does have to be charged.

The proof combines disjoint repair sets with a monotone computation on the original positive raw bits. The count of later NOTs is exact for inverting a complete affine space with its line sketch. We do not prove the same count necessary for a single-output decision.

## A monotone test from disjoint parity checks

Let $`x\in\{0,1\}^n`$ have weight $w$. Suppose the bank of independent parities, together with Boolean processing of their values alone, supplies checks for each $i$. There are $B$ pairwise disjoint sets $`S_a`$ of indices other than $i$, with known checks
```math
p_a=x_i+\sum_{j\in S_a} x_j\pmod 2 .
```
The sets may change with $i$. Use the same $B$ for each, discarding excess sets if necessary. The parity of two affine names can be computed in three binary gates and both polarities in six, with signed input rails. No other raw negative bit is available in the subsequent computation.

Given $`p_a`$ and a proposed **one** at $i$, round $`w_a=\sum_{j\in S_a}x_j`$ up to the least integer $c$ with $`c+1\equiv p_a\pmod 2`$. This is increasing in $`w_a`$. For example to test whether the result is at least $t$, take
```math
[w_a\ge t]\ \lor\ \bigl([w_a\ge t-1]\land [p_a\equiv t+1\pmod 2]\bigr).
```
The last bit comes directly from the bank. The rounded count can be one *larger* than the set size. Its unary representation needs that extra slot.

Sum these rounded counts, the raw weight outside the sets excluding $i$, and one. The resulting score is exactly $w$ if $`x_i=1`$ and $`w+B+1`$ if $`x_i=0`$. In the first case every count already has the right parity. In the second every count goes up by one. Hence with $`D=B+1`$ and $`u=D\lfloor w/D\rfloor`$,
```math
\neg x_i=[\mathrm{score}_i\ge u+D].
```
[UpwardParity.invert](../lean/RoundingParityCountsFromTheSamePositiveInputs.lean) checks this for total weight supplied as a sum. More generally with load at most $`\lambda`$ on every nonroot input, add the leftover copies of the raw positive bits up to that load and $`\lambda`$ copies of one. The same test works at threshold $`\lambda(u+D)`$ for $`\lambda D\le \lambda+B`$. The Lean file also checks monotonicity of rounding. It assumes the checks and weight accounting.

Unary thresholds, sums and comparisons are polynomial-size monotone circuits. Counts in this construction have length at most $`n+B`$. The sole remaining task is to locate the common weight interval. Take
```math
j=\left\lceil\log_2\left(1+\left\lfloor n/D\right\rfloor\right)\right\rceil.
```
Starting with the empty prefix, keep all flags for the current prefix of $`\lfloor w/D\rfloor`$. At the next bit test the midpoint weight threshold for each prefix and use the OR of these tests gated by their flags. Exactly one flag is true. Negate this **one** combined answer and use its two rails to split every flag by ANDs. After $j$ steps select the appropriate score threshold by the final flags. There are only $`O(n)`$ prefixes. This costs $j$ NOTs in total across *all* the outputs. For comparison, [Kardeş, Section 5 and Theorem 5.2](https://eccc.weizmann.ac.il/report/2026/354/download/#page=10) uses Fischer's inverter on weight boundaries and a monotone simulation of a monotone target within blocks of constant size. Here intermediate and final targets may be arbitrary because all complements are recovered.

## A small sketch for large intervals

Take $`q=2^b`$ and a full affine space of size $`N=q^d`$ in dimension $`d\ge2`$. Put the $n$ raw inputs at different points and fill unused positions with zero. Record independent rows of the binary line incidence matrix. All other line parities are obtained by additions in the bank. For point $i$, take all lines through it and remove $i$ to obtain the sets above, discarding padded positions but retaining every check. Every other point lies on exactly one such line, so
```math
B=\frac{N-1}{q-1},\qquad
j\le b.
```
Indeed $`q(B+1)>N`$, so there are at most $q$ interval flags needed even for all $N$ bits.

For the rank use the binary instance of [Guo and Sudan, version one, Lemma 3.7 and Claim 3.8](https://arxiv.org/pdf/1208.5413v1#page=9). Here is the count with $d$ also allowed to grow. Put $`t=\lceil\log_2 d\rceil`$. Over the larger field $`\mathbb F_q`$ the rank of a binary matrix is unchanged. Monomials with $d$ exponents in $`\{0,\ldots,q-1\}`$ form a basis for functions, by successive univariate interpolation. If a block of $t$ consecutive binary digits is all zero in every exponent, the line sums of that monomial vanish.

In detail, restrict the monomial to $`a+zu`$ on a line. Every exponent of $z$ in the expansion is the sum of submasks of the original exponents, one per variable, by Frobenius. The constant contributes zero on summing. A positive exponent would have to be divisible by $`q-1`$ to contribute. Rotate all submasks cyclically to move the common zero block to the top. This multiplies their sum modulo $`q-1`$ by a power of two, and a positive sum stays positive. Now the sum is at most $`d(2^{b-t}-1)\lt q-1`$, a contradiction when $`b\ge t`$. Testing disjoint blocks gives
```math
r\le N(1-2^{-dt})^{\lfloor b/t\rfloor}.
```
When $`b\lt t`$ the displayed bound is just $N$. This uses the established zero-block argument. It does not need a sharp estimate on the dimension of a lifted code. In the plane the bound is $`3^b`$.

For example take $`L=\log_2 n`$ and, at sufficiently large lengths,
```math
d=\left\lfloor\frac{\log_2 L}{3\log_2\log_2 L}\right\rfloor,\qquad
b=\lceil L/d\rceil .
```
Then $`dt=(1/3+o(1))\log_2 L`$, and $`\lfloor b/t\rfloor 2^{-dt}=L^{2/3+o(1)}`$. Padding costs less than a factor $`2^d`$. In particular the bound gives
```math
r\le n\exp(-\sqrt L),\qquad
j=O\left(\frac{L\log\log L}{\log L}\right).
```
All the line rows, the linear combinations, the local scores and the threshold computations have total polynomial size since $`N\le2^d n`$ and there are at most $`N^2`$ lines. In particular the initial bank is itself polynomial size. No lookup on exponentially many sketches is being used.

## Tight for this sketch

For the complete space partition its points by first coordinate into $q$ parallel hyperplanes. Pair the hyperplanes arbitrarily and take the increasing chain of indicator vectors formed by adding one whole pair at a time. A line either lies in a single hyperplane or meets each hyperplane once. Its parity on every chain member is zero. Thus the $`q/2+1`$ different chain members have identical bank information.

After fixing a transcript of all later NOT inputs, the remaining unsigned computation of each output is monotone. To recover every complement, two different chain members cannot have the same transcript. Hence at least $`\lceil\log_2(q/2+1)\rceil=b`$ later NOTs are required, even with no size bound. Here the output convention requires the complemented wires as *positive signals available for subsequent AND/OR processing*. A free output inversion on each of these wires would nullify the question.

This conclusion is for the specified line sketch. The same reasoning gives a weaker universal bound for arbitrary binary affine rank $r$. On any remaining $`r+1`$ positions the sketch columns have a nonempty dependence. Add that subset of fresh bits and repeat. A chain of length at least $`1+\lfloor n/(r+1)\rfloor`$ again has constant sketch. This test alone says little about deciding a monotone language.

## Meaning for the accepting proof

Attach any binary signed Boolean circuit to the recovered input rails. Convert its internal gates to AND/OR on both rails with constant-factor overhead. This requires no further NOTs. On the proper signed SAT catalogue with $`n=8\binom v3`$, this gives the following equivalence at polynomial size.

* If an exact polynomial family existed, the construction would give an exact family in the two simultaneous little-oh ranges above. Its output itself has no negative supporter.
* If unrestricted polynomial-size decision fails, the [pruning argument](which-shared-gates-meet-every-accepting-proof.md) gives a supported proof for every polynomial-size cover at the required arbitrarily large lengths, including the compiled family.

Consequently proving the desired support theorem throughout just these displayed upper bounds on rank and later NOTs already suffices for unrestricted [SIZE](../OBLIGATIONS.md). This reduction only compiles decisions. It need not transport an old error, selected gates or any particular proof to the new circuit. The lower bound for the [ordered pair](one-ordered-pair-after-a-parity-sketch-and-adaptive-monotone-questions.md) leaves a quantitative gap in $`r2^j`$. Neither argument settles that gap or the unrestricted claim.

The code ingredient is also describable by disjoint repair groups or availability in private information retrieval codes. Compare [Holzbaur and collaborators, Section V and Theorem 5](https://arxiv.org/pdf/2110.02008v2#page=12). The argument needs only disjoint binary checks through each information bit, with no requirement that different requested bits be recovered on disjoint wires. The previous code and negation results are inputs to this comparison. I did not verify priority for the rounding transfer.

## Replacing all opposite input rails in the shared eliminator

[The replay](../experiments/turning_disjoint_line_parities_into_an_actual_inverter.py) tests all 65,536 inputs on the order-four plane. The independent row counts at orders 4, 8, 16, 32 and 64 are 9, 27, 81, 243 and 729. The parallel pairs give the matching lower bound at each order.

For the [shared SAT control](two-unsatisfiable-inputs-supporting-every-gate-of-one-proof.md#shared-gates-on-the-full-permission-input) split the 1,496 active permissions between two order-32 planes. A bit uses the 33 lines through it in its own plane and counts every input of the other plane without rounding. This gives interval width 34. The combined rank is 464. The six common answers recover all 1,496 complemented inputs. Checks include 1,024 original masks, 16 edits and 1,463 sampled inputs on and immediately to either side of the interval boundaries. The verifier follows every binary gate on these columns using integer masks for parallel evaluation. On the 1,040 original columns every reached value in the shared eliminator agrees, including the cancellation checks at the 312 overlapping XORs. The 99,669-gate eliminator has 44,284 shared gates and uses all the negative rails.

| Operation | Binary gates in the displayed implementation |
|---|---:|
| Linear bank including both polarities | 991,992 |
| Sort total weight | 135,168 |
| Prefix flags and next tests | 252 |
| Sort inside lines | 18,863,360 |
| Round | 2,638,464 |
| Sort the scores | 202,211,328 |
| Select thresholds | 191,488 |

Each comparison in a sorting network charges one AND and one OR. Include the original elimination circuit, the conjunction $P$ on the inactive 211,118,344 bits, and the 4,491-gate comparison and outer shell. There are 436,254,555 binary gates and seven later NOTs including the inverter for $P$. Doubling even the already two-rail bank when bounding the cost of the new inverter gives a conservative 872,404,950 binary gates in fully signed form. The inactive chain is accounted for by length and common values.

At the previous witness $x$ the check takes a proof through 46,801 reached names in the original elimination subcircuit before descending into the new inverter. Requiring an entirely inactive triple in all signs gives a genuine negative agreeing on the whole inverter and eliminator. A second actual negative loses a single active permission but keeps every inactive one. It supports the proof of $P$. These two inputs still support the whole selected proof through the outer shell. Their status was rechecked from the clauses. This illustrates the power of the small sketch and the later NOTs on an existing shared circuit without producing an exact general SAT circuit.

## Reproduction

The archive uses Lean 4.19.0 at trust zero and Python with Z3. The rounding lemmas report only `propext` and `Quot.sound`.

```sh
set -eu -o pipefail
export PATH=$HOME/.elan/bin:$PATH ELAN_TOOLCHAIN=leanprover/lean4:v4.19.0
export LEAN_PATH=$(python3 - <<'PY'
from pathlib import Path
import subprocess
base=Path("../math").resolve()
deps=subprocess.check_output(["lake","env","printenv","LEAN_PATH"], cwd=base,text=True).strip().split(":")
print(":".join([str(base/p) for p in deps]))
PY
)
test "$(git -C ../math/.lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
lean --version
here=$(mktemp -d)
git archive 769e7fbe2bb0923f61127b2c4cf4cb62a43fcd57 lean experiments | tar xf - -C "$here"
cd "$here/lean"
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in RoundingParityCountsFromTheSamePositiveInputs
do
  lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
cd ../experiments
for program in turning_disjoint_line_parities_into_an_actual_inverter
do
  /opt/homebrew/bin/python3 -B "$program.py"
done
```
