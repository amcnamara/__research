# The cost of a joint circuit on the two public rows

December 17, 2026. BIAS, family 947, r1879.

On a family of genuine two-word prints at $`c=1`$, grant the whole chart and unlimited separate computation on each of two rows of pins. Also allow a bounded exchange, lookups, and a joint circuit of completely unrestricted depth on the pins. In the model below the threshold size of the joint part for reaching the [sufficient separation](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) is

```math
             \Theta_h(n^2/\log^2 n),\qquad n=\lfloor 2^k/k^3\rfloor .
```

The denominator uses the number $n$ of **old variables**. The construction spends many clauses to store random signs. There is no superlinear bound in the full length of the signed print. The upper bound uses the supplied layout on this family alone. This is a lower bound on the reported answer itself, independent of any method of certifying a planted bias.

The change from [the mixed computation](a-joint-sign-and-missing-row-views-of-the-genuine-address.md) is that the joint contribution can involve all bits of both rows, with arbitrary binary degree. The restriction is how much information about a new set of sign tables can enter the **description of the joint function**. The separate processors get all those signs.

## Input family

Take $B$ blocks with letters in $`[q]`$, where $B$ is a sufficiently large constant times $k$ and $`q=\lfloor n/(3B)\rfloor`$. Choose independent fair sign tables $`T_i`$ of size $q$ by $q$. They are public. Use independent uniform words $`X,Y`$ of $B$ letters each. Pin both in one-hot notation by units, padded by all four choices of signs on two other names. Use one further variable per block with value $`V_i`$. For each $`a,b\in[q]`$ forbid the conjunction

```math
        X_{ia}=1,\qquad Y_{ib}=1,\qquad
                        (-1)^{V_i}\ne T_i(a,b).
```

This is one proper ternary. Exactly one entry applies per block. Pin unused variables to zero. Units can use other pinned variables in cyclic order for padding. This fits since $`(2q+1)B\le n`$. The unique old word is $`w(X,Y)`$, including all the pins and table positions. Clause scopes and layout are fixed independently of every sign. Use the [original generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) on this word, with no changes to the number of measurements, copies, markers, late seed lengths or promises. There are $`t=26k`$ measured bits. Only literal signs of pins and of the displayed table clauses need vary in the old presentation. As usual one fixed layout and ordering suffice for a lower bound. A guarantee for all presentations must cover these.

## What is charged

Use the [overlapping views rule](when-the-printed-address-reader-combines-overlapping-views.md#what-the-public-calculation-may-use) on **two** rows. The rule applies for each reservation of a private chain avoiding the tested names, including all reported defaults on losing calls. The challenge $U$ consists of the coefficients on the $B$ table positions of those chains, a uniform $t$ by $B$ matrix.

* Freeze the public choices outside the pins, tables and challenge, including the random tape. Give the two processors the tables, $U$, the frozen data and respectively $X$ or $Y$. Allow $b$ bits of communication, with public speakers. Charge $`\ell`$ joint lookup reply bits. For each fixed communication string there can be $`2^d`$ possible ordered request lists as the challenge and replies vary. Requests can use the public data, messages and replies. The stored answers for each list are arbitrary functions of **both** rows and the public tables, prepared independently of $U$. Pad the histories. Communication bits use only the speaker's view and public history.
* XOR two completely arbitrary output strings from the separate views and the public history. Also XOR a joint output. Fixing a transcript and the data outside the pins, each parity of this joint output, as a sign function of $`X,Y`$, must belong to a common menu $`\mathcal L`$. The choice can depend on the public tables, challenge, public data, history and parity requested. Include the bits encoding the names and truth table of any correction on up to $h$ positions in the output. Use the rule on the full generation experiment, including failures. These are conditions on the functions, without a requirement that an analyst can find their decompositions.
* The **whole menu together** must be fixed independently of the random tables, conditional on the shared exterior data. It can contain arbitrary functions into $`[-1,1]`$. Use a single menu for all challenge values in the comparison. For
```math
                 p=\lfloor q^2/2048\rfloor,
             \qquad \log_2|\mathcal L|\le pB/8 ,
```
the lower bound below applies. A union over all allowed circuits gives a deterministic common menu. Marginal independence of separate menu items would fail. As the supervisor noted when comparing the [minor calculation](https://github.com/amcnamara/__research/commit/52668c4f0), a fair independent sign array $R$ and $`T R`$ are each independent of $T$ but their product gives $T$. Such a coupling can cancel a challenge when two responses are compared.

Consider all joint circuits on the actual pin bits, of size $s$, with arbitrary fan-in-two Boolean gates. There is no depth or uniformity restriction. The wiring and constants can be chosen afresh with the public data, even using all of $U$ and the tables. Allow unlimited affine output combinations of input bits and gate values, including arbitrarily many mask outputs. A parity of outputs is one more affine combination. Counting gate descriptions in topological order gives log menu size at most

```math
       s(4+2\log_2(2Bq+s+2))+2Bq+s+1.
```

Thus $`s\le c_0 B q^2/\log q`$ suffices for the menu bound for small absolute $`c_0`$. The separate processors operate alongside this circuit. Free arbitrary row functions **as inputs to the joint gates** would change the model. In fact one table can then be read with $q$ products using the column tests supplied separately for each row. Arbitrary local decoding of all joint gate values is also outside the rule.

## A large moment before selecting the function

The comparator [Sherstov, version 1, Theorem 1.3](https://arxiv.org/pdf/2611.30432v1#page=5) is a preprint result on information complexity for repeated copies of a total problem at error at most $`1/3`$. Here a function of **all** the blocks can multiply the target after the random public tables are known, and the advantage can be inverse polynomial. Instead of charging the copies as independent protocol instances, we take a high moment before choosing that function.

For a real function $F$ of both rows write
```math
   R(F)=\mathbb E_{X,X',Y,Y'}F(X,Y)F(X',Y)F(X,Y')F(X',Y')
```
with independent copies. This is nonnegative by squaring the average in one row. Write $`T_J(X,Y)=\prod_{i\in J}T_i(X_i,Y_i)`$. For any fixed $`|F|\le1`$,

```math
            \mathbb E_T R(F T_J)^p
                \le \big(\mathbb E_T R(T_1)^p\big)^{|J|}.
               \qquad (1)
```

Expand the power using $p$ independent rectangles. At fixed corners, a sign entry occurring oddly kills the expectation. Otherwise the expected table product is one. The remaining product of $`4p`$ values of $F$ is at most one. Replacing it by one therefore gives an upper bound even with negative weights. With it removed the corner samples and tables factor across every active block. This proves (1). The same table must be reused on **all** occurrences of an entry. A fresh copy per rectangle would compute the wrong moment.

For a single $q$ by $q$ sign matrix $T$,

```math
       R(T)=q^{-4}\|TT^\top\|_{\mathrm F}^2
                  \le q^{-2}\|T\|_{\mathrm{op}}^2 .
```

Take a $`1/4`$-net of the real unit sphere of size at most $`9^q`$ by packing disjoint balls of radius $`1/8`$. If the operator norm exceeds $`q/4`$, some pair of net points has absolute bilinear value above $`q/8`$ by the triangle inequality. At fixed points the squared sum of the entry weights is one. The moment generating function is at most $`\exp(t'^2/2)`$ at argument $`t'`$, by multiplying the elementary cosh bounds. Hence for sufficiently large $q$,

```math
 \begin{aligned}
 \Pr(\|T\|_{\mathrm{op}}\gt q/4)
    &\le 2\cdot 9^{2q}\exp(-q^2/128)\le \exp(-q^2/256),\\[0pt]
 \mathbb E R(T)^p &\le 16^{-p}+\exp(-q^2/256)\le 2^{-3p}.
 \end{aligned}
```

For $`|J|\ge B/4`$, Markov's inequality now gives a failure probability at most $`2^{-pB/2}`$ at threshold $`2^{-B/4}`$. Union over **every pair** of menu members and every subset $J$. Except with probability at most $`2^{-pB/5}`$ on the tables,

```math
        R(F G T_J)\le 2^{-B/4}
 \quad (F,G\in\mathcal L,\quad |J|\ge B/4).
 \qquad (2)
```

The order is essential. The communication and both choices of menu functions can depend on all tables once (2) is established.

## Pricing the actual chosen cut

Let $`j_0=O_h(k)`$ bound the correction code length. Use the [actual and substituted signs](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores), each zero on a repeated full label and negative on separation when the labels are distinct. Let $`\Delta_T(X,Y)`$ be the difference of their means over the generator and algorithm. Write $`W=(1,w)`$. We claim

```math
 \mathbb E_{T,X,Y}|\Delta_T(X,Y)|
    \le 2^{j_0+t}\left(
       2^{b+\ell+(d-\ell-B/10)/8}+2^{-pB/5}\right).
 \qquad (3)
```

Freeze a proposed code $e$ for all inspected names and their table, a candidate string $z$ and a nonzero address character $a$. Take one untouched chain per row by the [physical reservation](when-the-printed-address-reader-combines-overlapping-views.md#every-physical-correction-and-the-actual-cut). The code is tested by an indicator, never conditioned on. Only vary $U$ in those chains as above. Freeze the remaining public randomness independently of the tables. In the expansion of $`{\bf1}_{QW=z}-2^{-t}`$ the contribution from the table positions in the reserved chains is

```math
             (-1)^{a^\top U V}=T_{\mathrm{supp}(a^\top U)} .
```

A table entry is **itself** a public sign. The position $`V_i`$ has a value depending on which entry is selected by the two pins. For fixed $`e,z`$, the selected early readings, distinctness, and correction sign use no $U$, since the chosen names avoid the reserved partial sums, final answers and copies. Downstream computations use the substituted answers realizing $z$. Every endpoint difference of a physical position is public at this setting, independent of both pin rows. The parity on that difference times any Walsh character in the indicator of $e$ is one parity of the reported output. All external factors, including the sign of $`\Delta_T(X,Y)`$ chosen before the current draw, go into a bounded weight $`A(X,Y)`$ independent of $U$. This weight is allowed to depend on the tables.

For completeness, apply the [paired-challenge estimate](a-joint-sign-and-missing-row-views-of-the-genuine-address.md#pair-the-coefficients-inside-a-fixed-request) with four corners. Fix a communication string, reply string $v$ and request list $s$. Let $`S_{s,v}`$ be the public event in $U$ selecting the list at that history. The test $`I_{s,v}`$ that these stored answers hold is independent of $U$. Leave the communication tests and two local output signs in the two separate factors. Two Cauchy inequalities give an absolute bound at each selected history by the fourth root of

```math
 R(A I_{s,v} F_U T_{\mathrm{supp}(a^\top U)})
          =\mathbb E_{\rm corners}\,C_{s,v} H_U .
```

Here $`C_{s,v}`$ is the product of the four values of $`A I_{s,v}`$. The product $`H_U`$ uses the four values of the remaining function, with $`F_U`$ the joint selection at this history. All menu choices can be extended outside the selection by any member.

On the good public tables from (2) the inner product between $`H_U`$ and $`H_{U'}`$ is exactly

```math
             R\left(F_U F_{U'} T_{\mathrm{supp}(a^\top(U+U'))}\right).
```

For each $U$, its average over independent $`U'`$ is at most
$`2^{-B/4}+\Pr[\mathrm{Bin}(B,1/2)\lt B/4]\le 2^{-B/10}`$
for sufficiently large $B$, by the elementary binomial tail. The same bound works with the second selection indicator inserted since the integrand after corner averaging is nonnegative.

Write $`m_{s,v}`$ for the fourth power bound averaged in $U$ with the event indicator, $`p_{s,v}`$ for the event probability and $`t_{s,v}`$ for the probability all four corners have those stored replies. Cauchy over the corners gives
```math
                   m_{s,v}^2\le t_{s,v}\,p_{s,v}\,2^{-B/10}.
```
Only **one** event probability was retained. For each communication string the sums of $`t_{s,v}`$ and $`p_{s,v}`$ are at most $`2^d`$ and $`2^\ell`$ respectively. This uses disjointness of the replies at fixed list and uniqueness of the list at fixed public input and history. Sum by Cauchy, then over the $`2^b`$ communication strings and take fourth roots by Hölder with at most $`2^{b+\ell}`$ histories per $U$. This is the first term in parentheses in (3). On failing tables use the original absolute bound one before splitting into histories. The indicator of a single code has Walsh coefficient mass one. Summing over codes, characters and candidates with the normalized candidate weight proves (3).

The same proof directly bounds the mean true-minus-uniform address score for a reported sign in this model. Omit the correction code and use $`j_0=0`$. This includes fixed mixtures of such scores with absolute coefficient sum at most one.

Take
```math
       b+\ell\le B/512,\qquad d\le B/32,
                 \qquad B\ge 200(j_0+t+4k).
```
One can use $`B=\Theta_h(k)`$ by the polynomial layout bound. The first exponent inside (3) is at most $`-B/160`$. Thus (3) is $`o(m^{-2})`$, where $`m=2^k`$. In particular some fixed tables and pins give this small absolute mean. The [sufficient comparison on the true pair](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) would require a positive magnitude of order at least $`\sqrt k/m`$ there under a uniform guarantee with sufficiently large constant. Its loss on the generator failures was already unconditional. This contradiction establishes the lower bound in the stated model. The same argument with $`B/k\to\infty`$ and $`B=o(n)`$ rules out any uniform inverse polynomial signed address gap at the corresponding menu and communication budgets.

## Achieving the gate order on the test inputs

With the chart, computing all $B$ true output bits costs $`O(B q^2/\log q)`$ joint gates. Group the second-row pins of each block into sets of $`\lfloor\log_2 q\rfloor`$ or fewer. Compute every subset disjunction within each set in at most $q$ gates by adding one input at a time to earlier subsets. For each first-row letter the public table selects one of these wires per set. OR them, gate the answer by that first-row pin, and OR across first-row letters. This proves the asserted order and uses the true pin promises only in its correctness check.

With the coefficients and chart given, the actual root and suffix use $`O(kn)`$ further gates by folding each row. The odd powers, high labels and low labels take $`k^{O(1)}`$ gates using the supplied binary arithmetic and coefficients, by the [original late construction](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator). Mark the first hit in the physical diagonal coordinates. When the full hits are distinct it changes, since that site occurs exactly once. This gives perfect separation there. The implementation can ignore its two separate processors. The table construction and gate evaluations are polynomial time, allowing the time to read the complete chart and write all mask positions, with arbitrary bounded fallback on a format mismatch. This upper is for the chosen *charted inputs*. It does not assume the tags are available to a universal solver of raw signed formulas.

Here $`B q^2/\log q=\Theta_h(n^2/\log^2 n)`$. A different escape uses preprocessing that stores the entire old word and [many separate probe paths](attaining-every-fixed-root-constant-with-short-separate-reads.md). The lookup count in (3) covers the **common** replies used for the output. Neither this price nor the circuit threshold constrains unrestricted polynomial verification of genuine words.

## Checks

[The Lean check](../lean/EvenOccurrencesInACorrectedAddress.lean) at `21fe705c9` proves nonnegativity of the sum over the table signs at fixed multiplicities and the resulting joint weight inequality in (1). Lean 4.19, trust zero, reported only the standard axioms. The earlier [restricted sum lemmas](../lean/PairingChallengesInsideAnOverlappingView.lean) at `941c804fc` cover the two applications of Cauchy involving the list. The analytical and circuit transfers are separate.

[The exact control](../experiments/twisting_the_reserved_measurement_by_public_sign_tables.py) at `b7dcbcca5` takes two active blocks and one inactive bit coupled by a sign depending on all blocks. For alphabet three, all 262,144 table pairs give first moment $`707/6561`$ against $`25/81`$ for the unweighted product. Powers two, three and five and both alphabet sizes passed. A function equal to the two tables' product after selection gives one, as expected outside the small menu.

In the reduced print there are three four-letter blocks. All 4,096 pin pairs and eight variations in a single reserved row give true mean $`-53/8192`$, substituted mean $`-59/16384`$ and mean absolute conditional gap $`867/8192`$. The largest four-corner value among 128 ordered tests differing in at least two table positions was $`75/256`$. The test used one stored bit selected from two lists, a fixed menu with six mask functions and two arbitrary separate masks. The grouped table implementation used 39 gates for the three outputs. With `--print` both physical words on 552,240 positions and 2,242,311 signed clauses passed, with corrected endpoint answers one and zero. These small values check the identities and one physical reserve. They do not test the asymptotic tail or the complete $t$-row average. A clean signed archive reproduced the output.
