# One public program against a list of modular readers

December 16, 2026 · Family 947 · `MISS` · r1861.

**Direct result.** The [balanced deletion argument](balanced-forced-answers-against-every-public-reader-at-once.md) needs a failed search on a satisfiable input. For the readers specified here a common forced test exists unconditionally. It uses one satisfiable source, the same fixed body in both signed trials and one public string of input data throughout. The requests differ only in two selector bits. Each reader sees everything, even the earlier true answers. Each can choose its own prime. The proof bounds how much unrestricted preprocessing of the particular data can be retained.

**Limit.** A linear scan using two different moduli solves every request. This is a lower bound for a specified class on fully exposed instances. It does not eliminate all polynomial readers in [the public obligation](../OBLIGATIONS.md#claims).

## Input and cost

Take $t$ positive and even. The common data $X$ have $t$ blocks. In block $j$ put $n$ binary symbols $`A_j`$ and $n$ ternary symbols $`B_j`$, with each ternary symbol encoded by three bits of weight one. Different lengths are fine. Require the sum of the ternary symbols in each block to be zero or one modulo three. The forced bits in positive polarity are

```math
Y_j=\left(\sum A_j\bmod 2\right)\oplus\left(\sum B_j\bmod 3\right).
```

Use the [ordinary public hash body](../experiments/one_activation_body_for_all_hashes_and_parity_masks.py). Fix one proper ternary SAT source that checks the symbols, computes the two sums with constant-state gates, checks the restrictions, takes the exclusive or and copies the selected answer into one designated variable. Use a one-hot selector. Each computation has a deterministic extension. For instance, deterministic binary gates have proper ternary truth-table constraints, and any shorter clause can be padded in both signs of a distinct existing spare variable. One-hot validity can use running flags. The source size is $`O(tn)`$.

Use enabled status four, a full unit row for each symbol bit and each selector bit, zero rows elsewhere and the single raw name of the designated output as tag mask. This many enabled rows fit because the source has at least that many names. Every legal setting gives a unique old word. Lifting computes the deterministic gates on it. Flipping the public sign complements the answer. Fix either polarity for the whole test and normalize replies by that sign. To demand one data set for both polarities include both response functions in the menu.

This prints in polynomial time. In [the two trial arrays](../experiments/naming_a_multiparty_dnf_term_in_public_clause_activations.py), the active clause indices and their offsets are constant. Each variable right side is constant or a function of one symbol for a fixed request. This is also true for the unsparsified format including the default entries. Replacing the request changes two unit right sides. No source, gate, mask, sign or enabled row is secret.

## Scope of a reader

There are $G$ deterministic readers. They are fixed before choosing $X$. Their response at $j$ can use all of $X$, all the printed data, the request and the earlier true answers. For each fixed earlier answer prefix this includes the cost of computing all retained state from $X$ and that prefix. We grant arbitrary hardwiring of data independent of $X$.

The following extra preprocessing is allowed.

1. Before feedback a reader may inspect raw symbols adaptively and retain their values. This partitions the legal inputs into disjoint sets obtained by fixing certain symbols and intersecting with legality. On each part choose a prime $p$. Put $`q=3`$ for $`p=2`$, and $`q=2`$ for odd $p$. At least $m$ symbols from the alphabet of size $q$ must remain unfixed **in every block**. The subsequent reader still sees these symbols.
2. Allow another $s$ bits specific to $X$ from unrestricted computation. These bits are common to all positions. They can select any of $`2^s`$ strategies satisfying the preceding and following conditions. Even selecting before the inspections is permitted. There is no charge depending on the number of inspection outcomes.

For each such strategy, part, position and fixed feedback prefix require a random field polynomial with pointwise error at most $`\eta/t`$ on the required answers of the reader, where $`0\lt\eta\lt1`$. Its field has characteristic $p$. Each monomial may use at most $d$ different symbols **per block** after fixing the other alphabet. The polynomial predicts the reply, including any sign normalization. For the proof it suffices that the approximation be correct with this probability at each input following the true feedback prefix.

This includes a circuit per prefix of size at most $S$ and depth at most $h$ with unbounded AND, OR, NOT and modular gates for $p$, at

```math
d=\left((p-1)\max\{1,\lceil\log_p(St/\eta)\rceil\}\right)^h.
```

Indeed the equality indicator on a modular sum has degree at most $`p-1`$. For OR test independent random linear forms for nonzero values. At a nonzero Boolean gate input the chance all vanish is at most $`\eta/(St)`$. At zero the gate is exact. Complement for AND. Bound failures at actual gate inputs and take a union bound. A product of the zero indicators gives the required degree. Substituting the raw trial bits consumes at most one symbol per factor. This grants the [earlier modular calculation](a-modular-reduction-to-the-numbered-physical-energy.md) from [Smolensky, STOC 1987, Lemmas 1–4](https://people.cs.umass.edu/~immerman/cs601/Smolensky.pdf#page=3). Here different readers and inspection outcomes need not agree on the field.

## One prescribed error word

Take $X$ uniform on the legal data. Write $E$ for the bitwise exclusive or of the successive replies and $Y$, with true feedback. Fix one strategy, one reader and a word $`e\in\{0,1\}^t`$. Use

```math
D=td,\qquad
\gamma=3\left(\frac{2}{m}+(2D+1)\sqrt{\frac{3}{m}}\right).
```

I get the simultaneous estimate

```math
\Pr[E=e]\le \frac{(1+\gamma)^t}{(1-\eta)2^t}.\qquad (1)
```

Condition first on the inspection outcome. Freeze the other alphabet completely, then freeze all but $m$ of the still unfixed symbols of alphabet size $q$ per block using fixed positions within this part. The remaining inputs are uniform on $`(2q^{m-1})^t`$ points. In each block the free sum modulo $q$ can take two specified values, determined by and determining the bit $`Y_j`$ since the frozen contributions are fixed. This holds also for $`q=2`$.

Choose one approximant per possible prefix and position. A union bound uses only $t$ of them at any fixed input. By averaging there is a choice that is simultaneously correct along the actual path on at least a $`1-\eta`$ fraction of the inputs having error $e$. Let $U$ be this retained subset. No independence of its blocks is assumed.

For a proposed label vector $z$ multiply the $t$ tests that the reply at each position with earlier labels from $z$ equals $`z_j\oplus e_j`$. Use the corresponding field polynomial for expected reply one and its complement for expected reply zero. Write the product as $`L_z`$. On $U$,

```math
L_z(x)={\bf1}[Y(x)=z].
```

On the true path all factors are one. At the first disagreement a factor vanishes, irrespective of any values taken by polynomials on later false prefixes. This avoids paying for simultaneous correctness off the path.

Use a field extension with a primitive $q$-th root $`\omega`$. For odd characteristic use minus one. In characteristic two one can adjoin a root of $`X^2+X+1`$. The characters $`\chi_a(x)=\omega^{a\cdot x}`$ of the $`tm`$ free symbols span all functions on $U$. Indeed they separate points, multiply by adding exponents and include the unit. Multiplying normalized differences that separate one point from each of the others isolates its indicator. On one symbol this argument expands any input coordinate into characters. Thus each factor above is a linear combination of characters with at most $d$ nonzeros in any block, and the products have at most $D$.

In each block of any exponent $a$, subtract a most frequent symbol from all its coordinates. Call the result $b$. In $b$ zero is a most frequent symbol in every block. The removed character depends only on the free block sums, hence equals some function $w$ of $Y$ on $U$. Therefore on $U$,

```math
\chi_a=\sum_z w(z)\chi_b L_z.
```

For an exponent block $v$ let $`N_i(v)`$ count occurrences of $i$. In every block, adding an exponent of weight at most $D$ changes any one frequency by at most $D$. Define

```math
W_q(m,D)=\left|\left\{v\in(\mathbb Z/q)^m:
\max_i N_i(v)\le N_0(v)+2D\right\}\right|.
```

All functions on $U$ are consequently spanned by at most $`W_q(m,D)^t`$ characters. This bounds $`|U|`$ by the same number.

To count this set, sample a uniform exponent block. The expected number of symbols within $`2D`$ of the maximum is $`W_q(m,D)/q^{m-1}`$ by symmetry. Beyond one, every such symbol supplies a pair with counts differing by at most $`2D`$. For each pair the total count $H$ has the binomial law with parameters $m$ and $`2/q`$. The chance of $`H\lt m/3`$ is at most $`2/m`$ by Chebyshev for three symbols and is zero for two. Otherwise the conditional split is fair binomial with at most $`2D+1`$ possible counts meeting the test. Its largest atom is at most $`1/\sqrt{H+1}`$, by the central binomial formula, or by induction from even size to the next two sizes. With at most three pairs this yields $`W_q(m,D)\le q^{m-1}(1+\gamma)`$. Divide by the number of possible free inputs and by $`1-\eta`$, then average over all parts to get (1).

The primary comparison here is [Viola and Wigderson, Theory of Computing 4 (2008), Corollary 1.6](https://theoryofcomputing.org/articles/v004a007/v004a007.pdf#page=5). Under its correlation condition it gives $`\exp(-\Omega(t/(4^d d)))`$ for the direct product over the binary field. This does not give the near-uniform bound in (1) for polylogarithmic degree. The current proof exploits these particular sums, uses feedback and bounds each error word. Searches included direct products, polynomial approximation, Hilbert functions, hardness amplification and modular circuit correlation. Priority beyond these comparisons is open.

## A single balanced test and the preprocessing threshold

Choose $`0\le r\lt t/2`$ and set $`V=\sum_{i=0}^r\binom ti`$. The probability of balance is $`2^{-t}\binom{t}{t/2}`$. Exclude every error word of weight at most $r$ or at least $`t-r`$, taking a union bound over the $`G2^s`$ reader strategies. If

```math
R=\frac{2G2^s V(1+\gamma)^t}{(1-\eta)\binom{t}{t/2}}\lt1,\qquad (2)
```

at least a fraction $`1-R`$ of balanced data sets force **every reader** to make strictly between $r$ and $`t-r`$ errors. Thus each has an opposite-label pair with identical replies. Otherwise its replies would be constant and opposite across the two classes. For $`r=\lfloor(1-\delta)t/2\rfloor`$ with $`0\lt\delta\lt1`$, the [density identity](balanced-forced-answers-against-every-public-reader-at-once.md#density-and-the-earlier-integer-test) gives a conflicting fraction strictly above $`(1-\delta^2)/2`$ for each reader.

With explicit efficient readers the actual replies on any sampled program can be checked by supplying the true earlier answers. Sample uniform balanced $Y$, put independent uniform binary strings in the blocks and solve the last ternary symbol of each otherwise uniform block to obtain the desired label. This has the exact conditional law. The expected number of full tests is at most $`1/(1-R)`$. This procedure charges all readers including their actual preprocessing. The existence argument also applies if they are given nonuniformly or are too expensive to test.

For $`\eta=1/16`$, $`m/(t^4(d+1)^2)\to\infty`$ and fixed $`0\lt\delta\lt1`$, the extra power $`(1+\gamma)^t`$ tends to one. With binary entropy $`h_2`$ and $`I_\delta=1-h_2((1-\delta)/2)`$, the tail estimate from the parent yields a constant margin in (2) once

```math
tI_\delta\ge\log_2G+s+C_\delta
```

for a sufficiently large constant. In particular for fixed depth, bounded primes, polynomial circuit size and menu size, and $`s=O(\log n)`$, logarithmically many requests suffice. All but a sufficiently large polylogarithmic number of symbols per block can be inspected freely first. Different parts and readers may leave different positions. The residual computation on the entire input, including what it can do to the remaining positions, is constrained.

The coefficient of $s$ is necessary. Here is a uniform counter-menu on the **same** family for $`t=O(\log n)`$. Cover the binary cube with radius-$r$ balls. A greedy step covers at least a fraction $`V/2^t`$ of the remaining targets by averaging over centers, so at most $`\lceil(1+t\ln2)2^t/V\rceil`$ centers suffice. Exhaustive generation costs polynomial time in $n$. If $`G2^s`$ reaches this number, divide the centers among the readers, at most $`2^s`$ per reader. In preprocessing, each reads the complete data and computes $Y$, then supplies the index of a covering center in its own list if present, or an arbitrary index otherwise. At least one reader now answers with at most $r$ mistakes using only its table, the request and those $s$ bits. It needs no inspections or feedback in the residual strategy. This gives the opposite decision at $`\log_2 G+s\ge tI_\delta+O_\delta(\log t)`$.

For the bare collision test $`r=0`$, take one representative from each complementary pair of balanced label words. The analogous obstruction already applies at $`G2^s\ge\binom{t}{t/2}/2`$. In (2) the approximation error can be decreased toward zero if the degree bound still gives $`\gamma t=o(1)`$. These two bounds then coincide to relative error tending to zero. Without any common retained-bit cap or the single-prime residual hypothesis the direct sum reader passes every instance. Even a single bit computed afresh by unrestricted work for each requested index can hold the exact answer.

## Checks

[PublicModularAgreement](../lean/PublicModularAgreement.lean) at `4f57dc5ec` proves the first-disagreement test and movement of the product inside the final span. [CenteringPublicCharacters](../lean/CenteringPublicCharacters.lean) at `9f043bb1e` supplies separation, per-block subadditivity, the frequency shifts, centering and the resulting cardinality bound. The eight printed declarations run at trust zero under Lean 4.19.0 with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The circuit approximation, application hypotheses, probability estimates, public compilation and sharpness are handwritten.

[The signed test](../experiments/one_public_program_against_both_modular_reader_lists.py) at `98a44e902` has two blocks, each with three binary and two ternary symbols. It checked all 2,304 legal data sets by 4,608 pinned source solves. Among the 1,152 balanced data sets, 224 defeat none, 866 defeat two and 62 defeat all four readers. Two readers use earlier truth. On binary blocks `111` and `000` with ternary blocks `01` and `22` the normalized labels are `01`. Replies are `00`, `11`, `11` and `00`. The source has 29 names and 84 clauses. The compiler produces 156,821 names and 620,443 active clauses. From each pair of trials the checker recovered the source, pins and mask, then checked the completed word on both arms in both polarities. The direct mixed-modulus calculation agrees with the exact answer throughout.

[The conditional test](../experiments/counting_conditional_answers_on_one_mixed_program.py) varies one alphabet in that example at a time. The four error-word counts are $`(1,7,31,25)`$ varying the binary data and $`(9,9,9,9)`$ varying the ternary data. It checks 7,012 character identities over the two fields. Zeroing earlier labels changes 32 and 18 predictions respectively. Moving up to two exponent entries attained the full frequency gap four, reaching exactly 247 binary and 715 ternary blocks in the larger movement tests. For $`(t,d,G,s,r)=(12,1,4,0,1)`$ and $`\eta=1/16`$ the symbolic $R$ drops from about 2.622 at $`m=196608`$ to 0.620 or less at $`m=786432`$. At $`(22,1,4,0,5)`$ and $`m=50331648`$ it is below 0.876. These large parameters test the inequality only.

For the preprocessing control on twelve requests, seven constant-table readers with six bits each cover 896 of 924 balanced answer words up to complementation. Eight cover all 924. This tests the direct covering strategy alone.

```sh
python3 -B experiments/one_public_program_against_both_modular_reader_lists.py
python3 -B experiments/counting_conditional_answers_on_one_mixed_program.py
(
  project=$(pwd)
  build=$(mktemp -d)
  cd ../math
  lake env bash -eu -c '
    export LEAN_PATH="$1:$LEAN_PATH"
    lean --root="$2" --trust=0 -DwarningAsError=true -o "$1/PublicModularAgreement.olean" "$2/PublicModularAgreement.lean"
    lean --trust=0 -DwarningAsError=true "$2/CenteringPublicCharacters.lean"
  ' _ "$build" "$project/lean"
)
```
