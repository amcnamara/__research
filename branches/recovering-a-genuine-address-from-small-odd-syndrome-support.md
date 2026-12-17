# Recovering a genuine address from small odd syndrome support

December 17, 2026. BIAS, family 947, r1878.

For this test I keep all old inputs except those failing **one actual reading**. I do not try to solve for a word after this restriction. Instead, group all remaining inputs by their vector of errors on the old constraints and cancel pairs within each group. The surviving error vectors can still be exponentially numerous. There is a polynomial procedure in a range of sizes that permits even full linear span of the surviving vectors. It does not need the groups, their sizes, or a basis in the input.

The restriction below concerns the **number of groups of odd size**, independent of the total number of nonempty groups. I do not know how to ensure it for an arbitrary isolated source.

## The trial and the signed signal

Use the [actual measured source](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), $c=1$, with unique old word $x$. Take the first aggregate affine row. Write the old constraints, possibly after a public reencoding with exactly one extension per solution, as the common zeros on $2r$ binary inputs $w$ of
```math
 F_i(w)=u_i(w)v_i(w)+a_i(w),\qquad i=1,\ldots,m.
```
Here $`u_i,v_i`$ are homogeneous linear forms and $`a_i`$ is affine. The symbol $m$ counts residual bits in this note. A proper old clause has such an encoding by naming the product of its first two false-literal indicators, then requiring that name times the third to vanish. Constants in the factors can be absorbed into $`a_i`$. One can append a fixed bit to make the input length even. Keep the old bits as coordinates so that the genuine row is an affine bit $`q(w)`$. In the opposite direction, a proof using generator data need not infer an arbitrary product representation from an unknown encoding.

Let $`S\subseteq\mathbb F_2^m`$ consist of those $y$ with an odd number of preimages satisfying $`F(w)=y`$ and $`q(w)=1`$. Thus $`0\in S`$ exactly when the genuine first answer is one. The algorithm below computes this membership with arbitrarily small inverse-polynomial error whenever
```math
                       |S|\lt 2^{r+1}.                          \qquad (1)
```
It has a fixed polynomial clock regardless of (1), with no oracle testing that premise.

For instance, suppose a public reencoding has (1) on a fraction at least $`1/2+\gamma`$ of full generator draws for every sufficiently long isolated input, for a fixed inverse polynomial $\gamma$. Run the algorithm to error at most $`\gamma/2`$, using a fair guess on a reported failure. The signed score at proposal $z$ is $`+1`$ if its first bit agrees with the output, and $`-1`$ otherwise. Even charging **all** unsuccessful draws as errors, the expected true score is at least $\gamma$ and the expected uniform-substitute score is zero. This would give [verified randomized search](../metrics/2026-12-17-rp-gap.md#the-exact-comparison) and $`\mathrm{NP}=\mathrm{RP}`$. The trials use independent measurements with all specified shares. The reduction-side score sees the generator data. The first-bit version can use the row challenge directly.

Alternatively one can recover a sufficient set of old bits on any inverse-polynomial fraction of independently sampled reencodings, check the resulting candidate and use a fair answer on failure. This does not require correlating the signs of the unsuccessful guesses. The signed example below uses this second option, as well as testing two actual first rows.

## Isolate one graph at a time

For a subset of output coordinates $I$ define the binary moment
```math
      M_I(S)=\sum_{y\in S}\prod_{i\in I}y_i
            =\sum_w q(w)\prod_{i\in I}F_i(w).
```
For $`|I|\lt r`$ it vanishes. The total degree is below $2r$ and summing any monomial missing an input bit gives zero. If a set is nonempty, let $d$ be its smallest nonzero moment degree. This exists by expanding a singleton indicator. For any nonzero moment of degree $d$, projection on its $d$ coordinates has odd size in **every** fiber. Expand the indicator of any prescribed pattern there, retaining just the full product. In particular the set has size at least $`2^d`$.

Hence under (1), either the set is empty or there is an $I$ of size $r$ with moment one. For each $r$-bit word $b$ on $I$, let $`A(b)`$ be the bitwise XOR of the syndrome vectors in its fiber. This vector restricts to $b$ on $I$. Furthermore, it is affine in $b$. For coordinate $j$ expand the indicator of $`y|_I=b`$ times $`y_j`$. Only terms using at least $`r-1`$ members of $I$ survive. Thus
```math
 A_j(b)=M_{I\cup\{j\}}(S)+
       \sum_{i\in I}(1+b_i) M_{(I\setminus\{i\})\cup\{j\}}(S).
                                                               \qquad (2)
```
Here $`y_j^2=y_j`$ accounts for repeated indices. Recover (2) from polynomially many moments of degrees at most $`r+1`$. Its image $G$ is an affine $r$-flat and every moment of $G$ below $r$ vanishes, by summing on the $r$ inputs.

Replace $S$ by $`S\triangle G`$ and toggle the requested answer if $G$ contains zero. On a singleton fiber this deletes its only element. On any other fiber of size $j$ the new size is at most $`j+1\le 2j-2`$ since $j$ is odd. Consequently
```math
       |S\triangle G|\le 2|S|-2^{r+1}.
```
The deficit below the strict cutoff at least doubles. After at most $`r+1`$ replacements the set is empty. This is a constructive use of the small-weight range of the Reed–Muller code, without an explicit received table. Indeed the indicator has degree at most $`m-r`$ by expanding in singleton indicators and using moment vanishing. The [Kasami–Tokura classification as stated in Theorem 9](https://www.cs.utexas.edu/~klivans/rm.pdf#page=6) describes the shapes below twice minimum weight up to affine change. That statement does not supply their unknown coordinates from an implicitly defined parity of preimages. The argument here needs only the counting inequality, including when $`m-r\lt 2`$. If $`m\lt r`$ every moment is zero from the outset.

## Getting the moments without listing the syndromes

An individual moment for (2) costs polynomial time. In the product on the original input expand each row into either its factor pair or its affine part. At most three chosen affine parts can contribute, since four of them would leave degree at most $`2(r+1)+1-4\lt 2r`$. For each choice, requiring every remaining affine factor and the bit $q$ to be one gives a linear system. Its number of solutions is odd exactly at a unique point. Previously subtracted affine graphs are handled by the same check on their parameters.

The first step is different. There may be exponentially many choices of $I$ just to find one with moment one. Define the polynomial over characteristic two
```math
                  P(z)=\sum_{|I|=r} M_I(S)\prod_{i\in I}z_i.
```
Here $z$ is an interpolation argument, independent of the address. We can evaluate $P$ in polynomial time, including the weight $q$ used for the real measurement.

Write $`N=2r`$, use columns for linear forms, and let $`\lambda`$ be the linear column of $q$. Put
```math
 B_J=\sum_{i\notin J} z_i (u_iv_i^\top+v_iu_i^\top),\qquad
 H(J,C)=\mathop{\mathrm{Pf}}\nolimits
     \begin{pmatrix}B_J&C\\[0pt]C^\top&0\end{pmatrix}.
```
The columns $C$ are mandatory. This evaluates the sum of the determinants containing those columns and enough whole pairs from outside $J$ to fill $N$ positions, with one factor $`z_i`$ for each included pair. This is [Ishikawa, FPSAC 1995, Theorem 2.1](https://fpsac-archive.github.io/FPSAC95/ARTICLES/38.ISHIKAWA.pdf#page=2), the Pfaffian minor summation identity with two-by-two alternating blocks. It also follows directly by expanding each matching. The border pairs each extra index with one ordinary index. Assign to each remaining edge a row and an orientation, which chooses its two column entries. A row used twice cancels by swapping the two targets of one type of entry of that row. With distinct rows this is exactly the determinant expansion with signs trivial. One can evaluate the Pfaffian by taking the unique square root of the determinant in the finite extension field.

Use $`a_i^*`$ for the linear column of $`a_i`$ plus the coordinatewise product of $`u_i,v_i`$. At coordinate $g$ put $`d_{ig}=u_{ig}v_i+v_{ig}u_i`$ and let $`e_g`$ be the unit column. For the original set, before any subtractions, the evaluator is
```math
 \begin{aligned}
 P(z)={}&q(\mathbf1)H(\varnothing,\varnothing)\\[0pt]
        &+\sum_i z_i H(\{i\},[\lambda,a_i^*])\\[0pt]
        &+\sum_g\sum_{i\lt j} z_i z_j
             H(\{i,j\},[\lambda,e_g,d_{ig},d_{jg}]).
 \end{aligned}                                                          \qquad (3)
```

To see this, summing an expanded monomial over the binary cube keeps exactly the terms covering every input. If all $N$ factor slots cover all inputs once, the extra factor $q$ evaluates at the all-one vector, giving the first line. Otherwise $q$ must supply one missing coordinate. Choosing a single affine part forces all other slots to be distinct together with the two linear columns, giving its contribution in the second line. If no affine part was used, one coordinate $g$ occurs twice among the factor slots. Both occurrences in one pair contribute its coordinatewise product in the second line. In two different pairs the residual columns are exactly $`d_{ig},d_{jg}`$, summing over which slot supplied $g$. Use $`e_g`$ to reserve that coordinate, giving the third line. This argument counts unordered pairs of **distinct rows**, including when two rows have equal forms.

For any removed graph with direction matrix $U$ of size $`m\times r`$, add $`\det(U^\top\mathrm{diag}(z)U)`$ to (3). Indeed the moment of degree $r$ is the determinant of the corresponding projection, independent of the offset. Cauchy–Binet gives the squared binary minors, equal to the same bits.

For the current residual, test if $P$ is nonzero by uniform field evaluation. To find a contributing set, start with all rows and delete each row when the polynomial with it and earlier deletions set to zero is still nonzero. With exact tests a monomial always remains, and every retained coordinate must occur in it. Thus precisely $r$ indices remain. Check the actual pivot coefficient before using (2). Every nonzero test polynomial has degree $r$, so an erroneous zero has probability at most $r$ divided by the field size, also after any proper history with fresh randomness. A field of size at least $`(m+1)(r+1)r/\epsilon`$ bounds the probability of any such error by $\epsilon$. One can find an irreducible polynomial of this logarithmic degree by exhaustive trial in polynomial time for inverse-polynomial $\epsilon$. Stop after $`r+1`$ pivots even on a bad instance. No test can require access to an expansion of the full set.

## Near the cutoff with no small linear span

Use $r$ cyclic pairs $`a_i,b_i`$ for $`r\ge4`$. Take the two rows
```math
          a_i b_i+a_{i-1},\qquad (1+a_{i-1})b_i+a_{i+1}.
```
Translate all inputs by any word. In untranslated coordinates every solution has all $`a_i=0`$ or all $`a_i=1`$, since a one followed by zero is impossible in the first equations. All ones fail the second equations. All zero forces zero on the $b$ bits too. These implications give a cheaper direct reader for this example.

For each **nonconstant** $a$, some one followed by zero leaves the corresponding $`b_i`$ unused in both rows, so every syndrome gets even multiplicity from this $a$. This remains true for any affine challenge using just the $a$ bits. At constant $a$, one bank of residuals is fixed and the other ranges bijectively over all $r$-bit strings. Thus the support is empty, one affine flat, or the symmetric difference of two flats meeting in one point, according to the values of the challenge on the two constant patterns. The last case has $`2^{r+1}-2`$ members and full affine span $2r$. This is why requiring a linear chart on just $`r+O(1)`$ syndrome bits would have missed the example.

Encode each row as four proper signed clauses on its three variables. Each support is different, and its truth table identifies the product pair by the quadratic term. The remaining site of each triple identifies a member of the first bank, even after unknown translations. Thus one can try each identified first-bank site as the affine challenge, then solve the remaining affine equations and verify the old word. This is useful for testing the reduction because an arbitrary measured row on **both** banks can destroy the parity cancellation.

**Failure at equality.** On eight bits take outputs $`1+x_1x_2`$, $`1+x_3x_4`$, $`1+x_5x_6`$, $`x_7`$, $`x_8`$ and use $`q=x_1`$. The unique zero has its first six bits one. Each of the 32 output strings has an odd number of preimages with first bit one. Hence all degree-four moments vanish despite the true answer one. The first pivot test returns zero. A higher moment distinguishes this example immediately. This failure concerns only the given stopping rule.

## Replay

- [Evaluator and reconstruction](../experiments/isolating_the_odd_syndromes_of_a_genuine_address.py) at `262b444a4` use a field of order $`2^{16}`$ for the finite tests. Increase the field size or repeat for other clock and error targets.
- [Signed checker](../experiments/check_odd_syndrome_isolation_on_translated_cycles.py) at the same commit compares (3) with enumerated preimages in 256 systems, including degenerate factors, constants and overlaps. All 189 cases satisfying (1) pass a comparison of every intermediate set with the claimed decrease. The two short cycles give sizes $`30,16,0`$ and $`62,32,0`$. The parser and recovery return the correct translated word through 24 input bits. At four pairs, allowing the first $b$ bit as well as the entire $a$ bank gives twelve tested linear masks of support size 36 and four of size 34, exceeding the cutoff 32.
- In `--full` mode the translated eight-bit source has word 43. The two first measurements read respectively the XOR of the first and second or of the second and third old bits. The algorithm predicts the genuine first bit directly from the weighted moments. Separately it recovers the four first-bank readings, extends, verifies and reads the full five-bit address. Addresses 4 and 5 give diagonal parity one and zero respectively after transporting [the mask](../experiments/charging_an_affine_bucket_on_the_genuine_signed_pair.py) to the signed names. Each pair passes all 4,614,867 clauses on 1,110,940 names. This is a reduced-size test of the generator-side operation.
- [Lean 4.19](../lean/PeelingTheOddAddressFibers.lean), trust zero with standard axioms, checks the expansion with vanishing lower moments, the fiber counting inequality and the iteration budget. The algebraic evaluator, randomized selection and signed reduction are handwritten.

The unresolved operation is to obtain small odd support or another way of finding the zero-syndrome contribution on every isolated formula. The cancellation step does not make the estimate automatically valid on arbitrary formulas just by taking random affine readings.
