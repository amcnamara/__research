# What changes when all opposite collisions share one program?

December 16, 2026 · Family 947 · `MISS` · r1861.

In the [unrestricted deletion test](balanced-forced-answers-against-every-public-reader-at-once.md) one can have several different programs for the same satisfiable formula among the requested bits. In the [modular test](one-public-program-against-each-single-prime-reader.md) the readers see just **one common program** in the entire transcript, with two request pins changing at a time. This note keeps that restriction and removes **all** circuitry assumptions on the polynomial readers. The resulting question has a specific complexity cost.

Say that **parallel SAT vectors can be listed** if a deterministic polynomial algorithm on a batch of formulas produces a polynomial list of bit strings that includes their exact vector of satisfiabilities, with no requirement to recognize the correct entry. In the public problem a menu consists of $G$ deterministic polynomial algorithms generated in polynomial time from the common padded size, with a common polynomial clock. They see both signed trials, the source, all public hash data and even the earlier true labels of the transcript, with the current label withheld. The clock includes any preprocessing and applies on false transcripts too.

**Dichotomy.**

* If parallel SAT vectors can be listed, a polynomial menu has a correct reader on each common program for every requested position simultaneously. The reader index may differ from program to program.
* Otherwise, for **every** such menu there are arbitrarily large sizes with one printed source and one fixed batch and count as below, on which a large fraction of the polynomially many public seeds yield a simultaneous collision test. Each such seed is shared across all positions. All trials in each test are forced. No uniqueness of witnesses is needed.

For the second assertion take an even $`t=O(\log n)`$ at size $n$, an integer $`0\le r\lt t/2`$ and any positive inverse-polynomial $`\epsilon\le1`$, all computable from $n$ in polynomial time. Use balanced words of length $t$ starting at zero. Set

```math
M=\binom{t}{t/2}/2,\qquad
V=\sum_{i=0}^{r}\binom{t}{i},\qquad
GV\lt M.
```

For each public seed form the set $A$ of those $M$ words on which some reader is within $r$ mistakes of the word or its complement, giving it the proposed earlier labels. Use a fixed public polarity and undo it, or include both polarities as separate readers. Under the law $`\pi`$ defined below, write $`\pi(A)`$ for the chance of this set under a **separate** random word, holding the entire seed and reply procedure fixed. The proportion of simultaneous adverse seeds on the specified batch is at least

```math
1-\mathbb E_{\mathrm{seed}}\pi(A)-\epsilon
\ \ge\ 1-\frac{GV}{M}-\frac{M}{Q}-\epsilon .\qquad (1)
```

Here $Q$ is a freely chosen polynomial field order, a power of two at least $`8nM/\epsilon^2`$. For instance $`\epsilon=1/(4M)`$ suffices even at $`GV=M-1`$. For fixed $`0\lt\delta\lt1`$ and $`r=\lfloor(1-\delta)t/2\rfloor`$ one can instead keep a constant proportion by taking $t$ just a constant above the threshold of the parent. An adverse seed gives more than $r$ errors in **both** orientations for every reader. In particular some two opposite requests have identical replies for that reader. For positive fixed tolerance the same density conclusion as in the parent holds. This is a statement about these deliberately chosen tests, with no guarantee for the uniform distribution of the original histories.

To see the volume bound, the map from a proposed label word to a given reader's error word is injective by the first differing bit. Its first error bit is fixed. Each complementary pair of error words contains one with this first bit. Thus $`|A|\le GV`$ even with feedback. The entire table can be computed by enumeration since $t$ is logarithmic. For zero allowed mistakes, the $`G/M`$ term cannot in general be saved just by better volume counting. A menu of $G$ constant reply vectors can cover the $G$ largest bins of any given label distribution.

## One public header

Take any batch of $u$ formulas of total encoding length at most $n$, with $`2\le u\le n`$. Small or empty batches can be padded by known formulas. Denote their unknown truth vector by $v$. For any proposed count $k$, the old word includes an indicator string $x$ of weight $k$ and supplies satisfying witnesses for the formulas indicated by ones. There is no check on a zero. When $`k=|v|`$, exactly one indicator vector can pass, namely $v$, even if it has many extensions. Too large a count has no extension. At a smaller count several indicators may pass.

Regard the bits of $x$ as the coefficients of a polynomial $`P_x`$ of degree below $u$ over $`\mathbb F_Q`$. For a seed consisting of three independent uniform field elements $`(a,b,c)`$, form

```math
y=P_x(a),\qquad d=b y+c.
```

Use the binary field coordinates to view $d$ as an integer. Its remainder modulo $M$ indexes the balanced words above in a fixed order. Call this mapping $`L(d)`$. The law $`\pi`$ is its distribution on a uniform field element. Every bin has mass within $`1/Q`$ of $`1/M`$. This accounts for the rounding in (1).

In the [signed hash format](testing-the-public-access-transfer-against-exact-forced-decisions.md#which-promises-must-survive), use a fixed source at each padded size. Public unit rows specify the batch, $k$, field data, seed, $t$ and selector. The source tests the indicated witnesses, evaluates the polynomial, computes the balanced word and copies the selected bit into the marked variable. Take the mask on this raw variable and status four. A disabled check with a separate control bit can make the source itself satisfiable unconditionally. Force the check on for every request. Two positions of the one-hot selector change and no other pin does. All other fields including the two printed clause arrays away from the history stay fixed. The old word lifts by direct evaluation of the signed gates. On the right count there is exactly one legal answer per position.

Reserve up to $n$ selector positions, up to $n$ bits per field element and ordinary padded polynomial workspace **before** computing $G$. The input length is polynomial in $n$, independent of the menu exponent. All needed field elements eventually have $`O(\log n)`$ bits. A field modulus can be acquired by exhaustive polynomial search in $Q$. The circuit for unranking uses binomial counts, subtraction and comparisons on integers of polynomial bit length. It need not store $M$ words. Conversion to proper triples is by deterministic binary gates and two-sign padding. This matters for menus much larger than the number of names in the source. The reader may see enough of this encoding to solve the printed problem by any other method.

If there is a polynomial enumerator for parallel SAT answers, construct every selector input from the shared public header, express feasibility of trial one for each as a SAT test, and run the enumerator. Use one reader per possible list position, computing this **same** list and returning its indicated component. On forced requests the index of the real vector is correct throughout. Dead requests cause no clock problem. The list bound can use all $n$ selector slots regardless of $t$. One can thus choose $t$ satisfying the strict volume inequality after obtaining the bound.

## Why a gain over coverage can be decoded

Here $A$ may in fact be **any** polynomially computable table depending on the seed and the full public instance. At each $a$ compute the signed gain for every proposed field value $y$,

```math
s_{a,y}=\mathbb E_{b,c}\big[
{\bf1}\{L(by+c)\in A_{a,b,c}\}-\pi(A_{a,b,c})\big].
```

No unknown answer is used. The expectation of $`s_{a,P_v(a)}`$ over $a$ at the right count is exactly the success in covering the actual labels minus the measured baseline in (1).

For a fixed $a$, put uniform mass on $`h=(b,c)`$ and counting measure on labels $j$. Consider the vectors

```math
g_y(h,j)={\bf1}\{L(by+c)=j\}-\pi_j,\qquad
f(h,j)={\bf1}\{j\in A_{a,b,c}\}-|A_{a,b,c}|/M.
```

For distinct $y$ the affine map to the two field evaluations is a bijection on seed pairs. Thus the $`g_y`$ are mutually orthogonal with squared norm $`\nu=1-\sum_j\pi_j^2`$. Each sums to zero over $j$ at any fixed seed. Its inner product with $f$ is $`s_{a,y}`$. Bessel's inequality gives

```math
\sum_y s_{a,y}^2\le
\nu\mathbb E_{b,c}\left[|A_{a,b,c}|\left(1-\frac{|A_{a,b,c}|}{M}\right)\right]
\le M/4.\qquad (2)
```

Even a single omitted label per seed can matter. For uniform labels, pad each proper list to size $`M-1`$. A field value always covered has score $`1/M`$, so there are at most $`(M-1)^2`$ such values at each $a$. The weighted calculation handles both nonuniform bins and failures at some seeds.

Grant [Guruswami and Sudan, weighted reconstruction, Theorem 15](https://people.csail.mit.edu/madhu/papers/2000/concat-conf.pdf#page=9) and the [previous public interpolation](verifying-a-public-pair-without-a-supplied-lift.md). Here are sufficient integer costs. Take $`S=\lceil8/\epsilon\rceil`$ and multiplicities

```math
w_{a,y}=\max\{0,\lfloor S s_{a,y}\rfloor-1\},\qquad
D=\lfloor SQ\epsilon/2\rfloor.
```

By (2) the cost $`\sum_{a,y}w_{a,y}(w_{a,y}+1)/2`$ is at most $`S^2 QM/8`$. The number of bivariate monomials of weight at most $D$ for weights $`(1,u-1)`$ exceeds $`D^2/(2(u-1))`$. This is more than the cost by the field order and $`D\ge3SQ\epsilon/8`$. Interpolate a nonzero polynomial with the stated multiplicities. If the mean true gain is at least $`\epsilon`$, the sum of multiplicities on $`P_v`$ is at least $`Q(S\epsilon-2)\gt D`$. Substitution gives an identically zero polynomial in the first coordinate. List all such polynomial roots of degree below $u$, keeping binary coefficients with the proposed weight. The interpolation, root recovery and true-path cost here use no sampling or unique extension hypothesis.

There are $`u+1`$ guesses, $`Q^3`$ seeds per guess and at most $`M G t`$ reader calls per seed, including all the hypothetical prefixes. The score calculation needs at most another factor $Q$ times polynomial bit costs, and all interpolation parameters are polynomial. Run this on **all** counts. If the actual coverage exceeded its baseline by at least $`\epsilon`$ for every batch at the right count, the union of the lists would be a polynomial enumerator. Finitely many small exceptional sizes could be solved directly. This proves (1) by contraposition. All wrong counts and dead histories were included. The reduction does not have a test selecting the truth from the final list.

## What this locates

Use [Buhrman, Fortnow and Torenvliet, Lemma 2.9 and Theorem 5.1](https://lance.fortnow.com/papers/files/six.pdf#page=3). Listing parallel SAT vectors is equivalent to

```math
\mathrm{FP}^{\mathrm{NP}}_{\parallel}=\mathrm{FP}^{\mathrm{NP}[\log]} .
```

Their Theorems 3.5 and 3.6 respectively give the unique-SAT algorithm and logarithmic membership comparability from this equality. The census is the same device that allows many certificates with a common output. Their Theorem 5.1 also grants the corresponding observation for single-valued nondeterministic functions. In the present reduction even the single-valued promise need only hold at one unknown census. I do not infer deterministic general SAT search by selecting a returned candidate.

The closest code comparison is [Guruswami and Sudan, Theorems 12–13](https://people.csail.mit.edu/madhu/papers/2000/concat-conf.pdf#page=7), proving the [Sivakumar consequence](https://www.sciencedirect.com/science/article/pii/S0022000099916537) by recovering a unique assignment from one excluded symbol per code position. One may already use their method with a unique **projected** assignment by coding the projected bits alone. Here the receiver has a single shared header, replies with true feedback, rounded label probabilities and possibly errors on a large fraction of seeds. Equation (2) charges the actual post-seed table throughout. Searches included membership comparability, help bits, answer-vector enumerability, partial information, nondeterministic outputs and list recovery. Independent priority is open.

For clarity, the same calculation with all binary words of logarithmic length in place of the balanced representatives also works with a membership comparator for SAT. At the guessed census, each bit asks if a witness for that bit being one exists. At the correct census those SAT answers equal the code symbol. The comparator deletes one proposed symbol on every seed. The list of remaining symbols has actual coverage one and baseline at most $`1-1/(2M)`$ by taking $`Q\ge2M`$. The size bound on these SAT formulas is fixed in advance by padding and binary unranking as above. This gives the parallel list implication directly. The opposite direction follows by listing the vectors of a logarithmic number of inputs with a sufficiently large leading constant and choosing any unlisted pattern. This spelling out of the census plus the older exclusion argument is a comparator, not a priority claim.

**Main proof.** The unrestricted [several-program test](balanced-forced-answers-against-every-public-reader-at-once.md) is equivalent to $`P\ne NP`$. For one shared header the universal collision request is equivalent to failure of parallel enumeration. Under the **external premise** $`P=BQP`$, a polynomial enumerator gives $`P=NP`$ by UniqueSAT, [Valiant–Vazirani isolation](https://lance.fortnow.com/papers/files/six.pdf#page=7) and $`RP\subseteq BQP`$. Without this premise I have no deterministic step from the list to arbitrary SAT. I have neither eliminated all enumerators nor constructed one. This makes the fixed-header obstacle explicit while leaving `MISS` and both objectives open.

## Evidence on signed inputs

[ExposedProgramScores](../lean/ExposedProgramScores.lean) at `592eca992` proves the gain-square inequality from the same-bin moments and the uniform omitted-bin corollary. It uses [the earlier finite Bessel proof](../lean/ExposedFibreSquares.lean). At trust zero Lean 4.19.0 reports only `propext`, `Classical.choice` and `Quot.sound` on the three printed declarations. The affine seed map, count program, label table, interpolation and complexity reductions are handwritten.

[The finite checker](../experiments/scoring_public_census_lists_after_the_seed.py) at `9f7329c9d` uses three predicates. The first and last accept either witness bit. The middle requires both signs of the same bit. The count is enforced by one parity row and one majority name. The law uses the two low bits of the affine field value over sixteen elements, with four symbols folded to three balanced labels of masses $`(1/2,1/4,1/4)`$. This intentionally unbalanced small test uses its measured $`\pi`$ in (2). It checks all 240 off-diagonal joint tables and 32,768 projected values.

Two readers enumerate the small signed body and predict the two slots of a table built from the first available support and a fixed alternative, replacing duplicates. At the actual count two, the true support has integer mask 5 and two different old extensions. The table covers it on all 4,096 triples, split 2,624 and 1,472 between the two slots. The true baseline is $`359/512`$. On public masks with no variable dependence the perturbation drops the true class. Coverage is then $`117/128`$ against $`1425/2048`$, with 352 misses. With scale six and actual interpolation degrees ten and nine respectively, both runs recover 3 and 5 at count two. Mask 3 has a false positive in the middle. Across all counts the output is $`\{0,1,3,5\}`$. This is an exact finite test of the gain and the root criterion. It does not meet the conservative asymptotic field size requirement.

The checker also exhausts 256 possible pairs of linear rows, including ones outside the chosen hash family, with all four selectors and counts. On one projected pair it recovers the selector bits, source and masks in both polarities from the actual signed arrays. Here there are fifteen old names, thirty clauses, 19,197 lifted names and 73,797 active clauses. The low count has four flexible and four forced requests. The true count has eight forced ones, and the high count has eight dead ones. The 96 trials with a completed word include both passing and failing arms. All selector comparisons at the true count differ only on the specified two pins.

```sh
python3 -B experiments/scoring_public_census_lists_after_the_seed.py
(
  project=$(pwd)
  build=$(mktemp -d)
  cd ../math
  lake env bash -eu -c '
    export LEAN_PATH="$1:$LEAN_PATH"
    lean --root="$2" --trust=0 -DwarningAsError=true -o "$1/ExposedFibreSquares.olean" "$2/ExposedFibreSquares.lean"
    lean --trust=0 -DwarningAsError=true "$2/ExposedProgramScores.lean"
  ' _ "$build" "$project/lean"
)
```
