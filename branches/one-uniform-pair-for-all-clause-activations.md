# One uniform pair for all clause activations

**A deterministic polynomial-time algorithm fixes two public check matrices before learning the formula.** For all proper ternary SAT instances on the same $n$ names, any partial history and either trial of a new bit, simultaneous coverage is equivalent to extension of that history and trial. Each clause activation changes just one prescribed ternary right side. Each nullity is $`N/100`$. For any fixed positive integer $c$, every nonzero check in either row space has weight greater than $`N^{c/(4c+2)}/64`$. A shorter deterministic version gives a logarithmic guarantee. Both have polynomial support tests.

The [previous fixed pair](one-fixed-pair-of-demand-matrices-for-all-formulas-of-a-size.md) has **linear** support. It selects matrices by a draw whose soundness is simultaneous with high probability. Here soundness holds for the selected matrices without a draw or advice. No deterministic linear-support selection follows. The [fixed prime-thirteen alternative](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md) has short constraints and asks for a first public pair. Here only one answer on a forced bit is needed, and the matrices have long linear combinations of checks at two distinct primes.

## The public positions

Use [the same outer affine systems](one-fixed-pair-of-demand-matrices-for-all-formulas-of-a-size.md#the-only-formula-change-is-at-three). For $`n\ge3`$ order the $`M=8\binom n3`$ signed triples on distinct variables and set $`d=14n+M`$. At the two primes take coordinates reduced from these expressions over $`\mathbb Z/15`$.

* At each variable $i$ take $`x_i-u`$ for $`2\le u\le14`$.
* At triple $C$ take its sum of true literals plus $`10(1-a_C)`$, where $`a_C`$ is the activation bit and a negative literal contributes $`1-x_i`$.
* At each variable $i$ take $`x_i-6`$ for an unused query slot, or $`x_i+b-1`$ to enforce answer $b$ there.

Combine the two field assignments by the Chinese remainder theorem. The first coordinates require each variable to be Boolean. The unused positions are then nonzero, and the active positions are nonzero exactly for a satisfying assignment agreeing with the specified answers. This applies to dead histories as well. Both individual affine systems are always consistent, for instance by evaluating all variables at zero.

Let $L$ denote the homogeneous outer map at either prime. Its rank is $n$ from the exclusion entries. Let $E$ consist of unit vectors at the $n$ query slots followed by the $M$ clause slots. A nonzero combination of these columns cannot belong to the image of $L$, since its vanishing exclusions would force zero variable increments. Consequently we may choose a full-rank annihilator $H$ of that image with $`HE`$ the identity over zero rows. This is the [old elimination](../experiments/one_pair_of_signed_demand_matrices_for_every_formula_size.py), applied **before** expansion.

## A quotient that preserves the public positions

Repeat each outer coordinate in its own block. At each block let $`A_3,A_5`$ be local linear spaces, possibly different between blocks. Require every pair of local words to vanish together somewhere. This implies neither space contains a nonzero constant, by pairing it with the other space's zero word.

Write $R$ for repetition, $A$ for the product of the local spaces at the prime under consideration and $P$ for the following blockwise linear map. In each block extend a basis of its local space by the constant one, pivot the resulting independent rows and read the coefficient of the constant on those pivots. This gives $`PR=I`$ and $`PA=0`$. Use local checks $J$ for membership of each block in its local space plus all constants. Print

```math
 \widehat H=\begin{pmatrix}HP\\[0pt]J\end{pmatrix},
 \qquad
 \widehat HRE=\begin{pmatrix}HE\\[0pt]0\end{pmatrix}.
```

The kernel of $J$ is the direct sum of the repeated outer coordinate space and $A$. The transported rows have full rank modulo $J$ by testing on repetitions. On each input print the former right sides and append zeros for all local rows. Every solution now has a unique decomposition into repetition of a genuine outer solution and a local vector. The projection $P$ therefore covers every activation and history without specialization. An outer cover extends by repetition. If two projected solutions vanish at the same block, the two local words there leave a simultaneous zero. This proves the converse.

One activation subtracts ten at its outer position, so the corresponding ternary target changes by two modulo three and every other target is unchanged. Inserting a query answer $b$ adds $`5+b`$. The two changes in field order are $`(2,0)`$ for zero and $`(0,1)`$ for one at the indicated slot.

## Two choices of local spaces

For the [short spaces](a-common-zero-after-reindexing-the-two-demand-systems.md#large-check-supports-with-a-deterministic-test) take $`m=2000+200\lceil\log_2(d+1)\rceil`$, $`k=m/100`$, $`N=md`$. That construction gives two spaces of dimension $k$ with the required joint property. The first half of the basis in each has an annihilator of minimum support greater than $`m/262144`$. Remove the last generator in the first $n$ blocks of each prime. Full spaces elsewhere give total dimension $`n+dk-n=N/100`$. Every check still annihilates the first half of the basis blockwise, so the earlier support guarantee and public sufficient test apply. The search takes $`2^{O(m)}`$ operations, polynomial in $d$.

For $`m\lt2\cdot262144`$ the [compiler](../experiments/fixed_demand_activations_without_a_random_draw.py) can bypass the search. On the first 24 positions use the two linear functions of the prime's direction on the product of both projective lines. Use the first direction on the remaining positions and add $`k-2`$ unit generators at distinct positions after the first 24. The first two rows see every column, so weight one is impossible. Each prime's initial direction pair vanishes on at least one direction for any linear combination, giving a common position on the product. The extra generators vanish on that product. Outside the shortcut range use the earlier conditional expectation algorithm, with the probabilities for pairs, ranks and sparse annihilators recomputed after each column.

For the [power bound](deterministic-common-zeros-with-polynomial-check-support.md#exact-rate-and-projection), use the quadratic norm table and prefix differences there, with old dimension $n$. At a simultaneous zero the table leaves more than one thirtieth of the block zero before any prefix change. This verifies the required local property. The rate and public support test follow unchanged. For fixed $c$ the output length is $`O(d^{2c+1})`$. In both constructions writing the matrices, receiving the activation vector and decoding are polynomial in the input length. The heavy deterministic searches are asymptotic algorithms.

## Numbered clauses and the computational obligation

Grant the [base printer and balanced control](one-fixed-pair-of-demand-matrices-for-all-formulas-of-a-size.md#fixed-positions-in-the-signed-print). Its inputs are the neutral checks and the ordered unit changes just proved. A cover gives the nonzero combined digits $w$ from one through fourteen, hence $`59+w`$ positives per 133-site pool. The two banks of sixty tokens fit. Summing the shift packets cancels the opposite link terms. This both tests the intended right sides and gives a constructive lift using the [signed packet algorithm](choosing-a-protected-marker-in-two-affine-demand-kernels.md#actual-clauses-and-the-two-separate-field-trials). Either field in isolation may choose an allowed representative of every individual residue. This separate feasibility gives no joint answer.

Names and scopes can stay fixed across all activations and histories. Each toggle changes one sign, or four if the signed singleton and pair counts are preserved. Four is sharp for a semantic change by the [multiset argument](one-fixed-pair-of-demand-matrices-for-all-formulas-of-a-size.md#why-four-is-sharp). A parameter triple per variable starts at $`(0,0,1)`$, uses $`(1,0,1)`$ when live and $`(0,1-b,1-b)`$ when frozen. Thus a first live question costs one parameter change, recording the reply costs two, and moving to the next question costs one more. Multiply by four in balanced mode. These counts refer to the signed base clauses. The original direct-control variant costs six signs per activation. The base printer costs $`O(N^2)`$ variables and clauses. No fixed edit count after regularization is asserted.

A uniform polynomial-time procedure returning the forced bit, with an arbitrary bit allowed when both trials work or neither does, yields SAT decision and search. Query the next position after retaining the answers so far. Any response at a flexible position is safe. Check the resulting assignment directly, including on false inputs. For success at least $`2/3`$ on each forced input use fresh repetitions and majority to make the error below $`1/(10n)`$ per position. A conditional union bound suffices, with no preprocessing failure. A polynomial clock on unpromised inputs is required. Conversely a SAT decider can test the existence of either bit by the corresponding NP verification, also on the signed base body. Standard padding of short clauses to all signed proper triples on fresh names and removal of duplicate literals preserve the problem.

Thus a deterministic procedure on this family is equivalent to $`P=NP`$. With bounded-error quantum calls the equivalence is to SAT in BQP. Under the **external** premise $`P=\mathrm{BQP}`$, that quantum algorithm would imply $`P=NP`$. A polynomial advice string that implements forced answers only for each prepared size gives only the corresponding nonuniform implication. An algorithm for the forced bit is still missing.

## Tests and a rejected replacement

```sh
python3 -B experiments/check_deterministic_fixed_demand_activations.py
lean --trust=0 -DwarningAsError=true lean/FixedActivationProjection.lean
```

The [checker](../experiments/check_deterministic_fixed_demand_activations.py) uses three variables, eight proper activations and fifty old entries. For each prime and both lengths it tests the local pivots and every transported check on repeated constants. All eleven public columns give an exact identity above zeros. The two smallest fixed outputs tested have the following dimensions and positions. Locations count from one.

| Local width | Total length | Rank per prime | First new parameter | First affected header row |
| ---: | ---: | ---: | ---: | ---: |
| 3,200 | 160,000 | 158,400 | 28,917,351 | 7,637,355 |
| 32,600 | 1,630,000 | 1,613,700 | 949,753,196 | 732,963,201 |

The second case uses the [scaled table](deterministic-common-zeros-with-polynomial-check-support.md#reproducible-comparisons), with minimum support three, as a finite control. The short case has minimum support two by the repeated directions outside the extra units. The code counts all packet lengths with multiplicity to determine names and generates the actual variable header suffix. It checks one and four sign changes, all signed pair counts in balanced mode, and equality with the existing full writer on the unexpanded small header. The full amplified clause streams and dense matrices were not allocated.

Over all 256 activation masks and all earlier prefix replies, the outer equations and truth tests agree on 734 forced, 769 flexible and 289 dead requests. The same trial classifications apply after both expansions by projection. On masks 251 and 223 the test decodes all coordinates of repeated covers and also of altered words after adding independent local terms. Arbitrary local alterations are tested for projection only.

Replace just the final local generator in block 39, counted from zero, by a constant one at one prime of the short case. The other 49 blocks stay unchanged. This preserves local dimension and the support-two guarantee. The exclusion blocks still detect every variable increment, so global rank survives. But the public direction at the all-positive clause now lies in the kernel at that prime. With all 256 masks available, mask 255 is false. The all-zero assignment with first reply zero fails only at block 39. Add the new constant there on the changed arm. This produces a genuine covering pair for the false mask. At three the activation itself disappears. At five the two-prime hole test fails even though activations cost no quinary edits in the good construction.

[Lean](../lean/FixedActivationProjection.lean) checks the implication from a common zero to exclusion of constants, independence of the public positions given the exclusion identities and the pointwise equivalence of cover existence. All three use no axioms. The activation residue check uses at most propositional extensionality, classical choice and quotient soundness. The [prior activation and pin lemmas](../lean/FixedFormulaOffsets.lean) also replay at trust zero. Matrix realization, asymptotic support and the complexity transfer use the arguments above.
