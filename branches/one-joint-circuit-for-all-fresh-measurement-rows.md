# One joint circuit for all fresh measurement rows

December 17, 2026. BIAS, family 947, r1879.

How much can the joint calculation on [two public rows](the-cost-of-a-joint-circuit-on-the-two-public-rows.md) gain by wiring in all the table data before it knows the challenge? The earlier count still allows the entire circuit to be recompiled at every challenge. A different true pair and a simultaneous test price the part that must be reused.

Use the same number $`B=\Theta_h(k)`$ of blocks, alphabet size $`q=\lfloor n/(3B)\rfloor`$, old length $`n=\lfloor 2^k/k^3\rfloor`$ and $`c=1`$. The following orders suffice and are necessary on this family when the layout is supplied. The lower bounds still grant the separate computation and small common transcript below.

| Choice of the joint circuit of binary gates | Required size |
| --- | --- |
| Wiring chosen with the sign tables, reusable on the measurement coefficients | $`\Theta_h(B q^3/\log q)=\Theta_h(n^3/\log^3 n)`$ |
| Fixed wiring, table signs supplied as input bits | $`\Theta_h(Bq^3)=\Theta_h(n^3/\log^2 n)`$ |

Here $`Bq^3`$ table entries occur literally in the old clauses. The second order prices fixed gates in a reader of an explicit list. It does not charge random access by the same rule. In particular both sizes are polynomial. These results on the sufficient constant concern a restricted model.

## Independent directions inside a table

For every pair of letters in a block supply a **vector** of $q$ output bits, printed as $q$ clauses. In place of the original table use independent uniform bit vectors $`T_i(a,b)\in\mathbb F_2^q`$. The $j$-th clause forbids

```math
    X_{ia}=Y_{ib}=1,\qquad V_{ij}\ne T_i(a,b)_j .
```

With both rows pinned in one-hot notation, each output variable has exactly one applicable rule. Use exactly the [same pins, padding and physical compilation](the-cost-of-a-joint-circuit-on-the-two-public-rows.md#input-family), now with $`3Bq`$ names used by the blocks. The number and position of all pins and table clauses are fixed. Only literal signs change. The particular ordering with all table clauses in fixed slots suffices. Keeping both names and polarities in fixed-width slots gives the reader the signed ternaries directly.

Use $`t=26k`$, and write $U$ for the $t$ by $`Bq`$ coefficients on the table outputs from one reserve in each row. Keep the table signs separate from all pin signs, all reserve coefficients and the other generator choices. Fix a nonzero $`a\in\mathbb F_2^t`$. The term of the corresponding address character involving these coefficients is
```math
 H_U(X,Y)=
   \prod_{i=1}^{B}(-1)^{\langle (a^\top U)_i,T_i(X_i,Y_i)\rangle}.
```
Here the subscript on $`a^\top U`$ takes the $q$-bit block.

Use the [same communication and stored-reply convention](the-cost-of-a-joint-circuit-on-the-two-public-rows.md#what-is-charged), with $`b+\ell\le B/512`$ and $`d\le B/32`$. Each output parity on a fixed history can use a joint sign function $`F_{\lambda,j,U}(X,Y)`$. The whole family is fixed independently of the tables conditional on the other public data outside $U$. It need not have a decomposition into products over blocks. Take
```math
 \begin{aligned}
    p&=\lfloor q^2/2048\rfloor,\qquad r=\lfloor q/2\rfloor,\\[0pt]
    \log_2|\{\lambda\}|&\le pBr/4,
            \qquad \log_2|\{j\}|\le pB/4 .
 \end{aligned}
```
The choice of $`\lambda`$ may use all the tables. Keep it fixed across $U$ for a given history, correction code, candidate address and requested output parity. The choice of $j$ can also depend on $U$. Neither can read the pins beyond information in the fixed history. The function itself reads both rows. Both local factors and the communication may depend on the tables and $U$.

**Row estimate.** Except on tables of probability at most $`2^{-pBr/2}`$, for every pair of first choices $`\lambda,\mu`$, every $`a\ne0`$ and every $U$,
```math
 \mathbb E_{U'}\max_{j,j'}
   R(F_{\lambda,j,U}F_{\mu,j',U'} H_U H_{U'})
       \le 2^{-B/2}. \qquad (1)
```
As before $R$ averages the four corners of a rectangle. Use a fixed first choice on the second side, even though the row estimate itself holds separately for every first choice.

Call $`U'`$ bad when the maximand can exceed $`2^{-B}`$. Suppose its bad set has density greater than $`B 2^{r-1-q}`$. Pick $r$ partners $`U'_1,\ldots,U'_r`$ from it, ensuring that for each $i$ the $r$ vectors
```math
                       \big(a^\top(U+U'_v)\big)_i
                        \qquad(1\le v\le r)
```
are independent. Indeed after fewer than $r$ choices the span in any block has at most $`2^{r-1}`$ elements. Each value of this block has the same number of preimages in the original partner space. The union of all forbidden inverse images cannot exhaust the bad set. The proof selects from the **whole** partner space with the bad set imposed. No independence of blocks inside that set is assumed.

For a fixed such tuple each array entry yields $r$ independent fair signs, since the $r$ linear functionals are independent. The $r$ arrays of signs over all blocks and letter pairs are therefore independent. Fix both second choices for each partner, allowing even the first response at $U$ to vary its second choice between comparisons. By the [large moment estimate](the-cost-of-a-joint-circuit-on-the-two-public-rows.md#a-large-moment-before-selecting-the-function), the expectation of the $p$-th power of each rectangle statistic is at most $`2^{-3pB}`$. All $B$ blocks are active. Markov at $`2^{-B}`$, then independence, give probability at most $`2^{-2pBr}`$ for all partners to witness badness.

We have allowed the tuple, choices and bad set to depend on the tables. Take the union over all possibilities for the tuple and choices that witness the event. The description charges in bits are

```math
 \begin{array}{lr}
  \text{two first choices} &pBr/2\\[0pt]
  \text{two second choices per partner} &pBr/2\\[0pt]
  \text{character, original matrix and partners} &t+(r+1)tBq .
 \end{array}
```
The last line is $`o(pBr)`$. The resulting failure is at most $`2^{-pBr/2}`$. On the complement, the row mean is at most $`2^{-B}+B2^{r-1-q}\le 2^{-B/2}`$ for sufficiently large $k$. Reusing a single selector in even one block would not justify the independence step.

## Transferring to the genuine pair

Follow [the pricing of the actual chosen cut](the-cost-of-a-joint-circuit-on-the-two-public-rows.md#pricing-the-actual-chosen-cut) with exactly the new $`H_U`$. There are still only $t$ measured answer bits. The untouched reserve positions exclude intermediate readings and copies among the correction taps. At a candidate address, the endpoint differences used for the dense parity do not change with $U$. The early positions have zero change. The late positions refer to the candidate and the late data with no direct reuse of the reserve. The code indicator uses fixed Walsh characters. Thus the requested parity can be held fixed through (1).

For a specified communication string, request list and reply string the first choices are now fixed. Use (1) as the inner product bound in the paired sum before restoring the public list indicator. It gives
```math
        m_{s,v}^2\le t_{s,v} p_{s,v} 2^{-B/2}
```
in the notation there. Only the second choices can vary at will within the pair calculation. On failure bound the actual scalar response by one. Consequently the mean absolute genuine-minus-substituted difference is at most
```math
     2^{j_0+t}
      \left(2^{b+\ell+(d-\ell-B/2)/8}+2^{-pBr/2}\right).
```
The same bound with $`j_0=0`$ holds for a planted address score returned as a sign. For $`B\ge200(j_0+t+4k)`$ the cost is $`o(m^{-2})`$. By the [actual comparison](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) this precludes the sufficient constant uniformly over the prints. It includes adaptive supports and all the losing inputs in the original generation experiment.

## Circuit accounting

Allow arbitrary affine output combinations of gate wires and input bits. A requested parity remains one such combination. The joint input pins are the original two rows and the reserve coefficients. For the first size bound one may even supply a fixed polynomial-size list of arbitrary public functions of $U$, independent of the tables and pins. Constants and wiring can depend on the tables before $U$ is read. For $s$ binary gates, polynomial in $n$, the logarithm of the number of resulting parity functions is $`O((s+n k)\log n)`$, when the extra input list consists of $`O(nk)`$ coefficient and indicator bits. For a longer polynomial-size list of functions of $U$ alone, arbitrary direct output parities on these extra wires can instead be absorbed by a local factor. They do not enter the count. Thus for $`s\le c_* Bq^3/\log q`$ and small enough fixed $`c_*`$, the first-choice budget fits. This remains valid even if a further $`c_* Bq^2/\log q`$ gates are wired after $U$ using the earlier wires as inputs, provided the final output parity on the earlier wires is wired before $U$. This last qualification avoids a free new selection of an arbitrary subset of the large circuit at every query.

For fixed wiring before the tables, freeze all the random tape and other public choices. Use the presentation in which the old clauses come first and each table entry changes one sign in its own slot. The reserve coefficients can change gate clauses, independent of the tables. An XOR uses four clauses and a padded copy uses two implications with both paddings, also four clauses. Fix the other wires and occurrences in their original locations. All non-table input bits are constant or functions of the pins or of $U$ independent of the tables. A fixed $s$-gate joint circuit therefore reads at most $`2s`$ table bits into gates. Over the different tables these bits give at most $`2^{2s}`$ functions for the fixed output parity, up to a constant sign covering all direct table wires in that parity. Use at most $`2^{2s+1}`$ first choices for this parity. For $`s\le c_* Bq^3`$ that fits. A single circuit receiving the literal list, with no other access, is a special case. Both arguments require fixed joint wiring at the indicated time. Free adaptive table addressing is a separate operation.

For the upper bounds, apply [the subset construction](the-cost-of-a-joint-circuit-on-the-two-public-rows.md#achieving-the-gate-order-on-the-test-inputs) separately for every output slot when wiring after the tables. For a circuit wired even before the tables, form the two-letter tests, AND with each corresponding table bit and OR over all cells at each output. These cost respectively $`O(Bq^3/\log q)`$ and $`O(Bq^3)`$. On this supplied chart compute the address using the actual coefficients and choose a changing diagonal, at additional $`O(n k\log k)+k^{O(1)}`$ binary gates. On the distinct-hit inputs the resulting cut separates with certainty. This includes every valid charted print in the comparison. The fixed-wiring upper uses the prescribed chart input or the fixed layout with the coefficient slots identifiable. Neither upper assumes that one can recover the chart on arbitrary signed inputs.

## Checks

[Lean 4.19](../lean/SelectingIndependentAddressRows.lean) at `526156704` proves the fibre count and the simultaneous extension step with arbitrary bad set. Trust zero reported only the standard axioms. The independence and probabilistic conclusions are mathematical arguments above.

[The signed control](../experiments/reading_many_slices_of_one_cubic_table_in_a_signed_cut.py) at that revision tested all 256 two-by-two tables with two output bits. The third moments for the two selectors factored on all six independent ordered choices and failed on the three repetitions. In the two-block span check, all 49 pairs of binary planes blocked 192 of 256 choices despite their union of forbidden inverse images projecting onto each entire block.

On three ternary letters per row, 729 pin pairs gave 252 different terminal words on nine bits. The same reading worked for every one of 512 second-row variations, with 512 distinct-hit cases and 256 separations if the initial mask was frozen. With `--print` both complete words on 552,240 names and 2,242,320 clauses passed. The physical diagonal gave one and zero. A clean signed archive matched. This checks the circuit and one actual reserve on a reduced family. The asymptotic lower uses all $t$ rows and their uniform law.
