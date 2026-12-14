# Removing the rank register from a balanced demand word

**On the augmented numbered formula there is a reversible correspondence between complete satisfying words and marked field covers with a free rank.** It takes polynomial time on all inputs. On a coherent uniform input the rank factors out. A finite gate implementation erases it within any requested inverse-exponential error at polynomial cost. This converts between two supplied representations of a state.

Grant the [physical count and forward rank map](how-many-signed-words-lift-one-demand-cover.md) of `1c9e52fb6`. There are $N$ site pools, $`P_q`$ packets and $`L_q`$ internal links for $`q\in\{3,5\}`$. Let $C$ consist of an allowed marker and a valid vector of combined digits in $`\{1,\ldots,14\}^{N}`$ at that marker. Restrict to one marker if prescribed. The number of physical words per element of $C$ is

```math
 K=\left(25740\,\frac{133!}{13!}\right)^N
 6^{L_3}10^{L_5}3^{101P_3}5^{101P_5}.
```

The [original printer](../experiments/one_pair_of_signed_demand_matrices_for_every_formula_size.py) before the added clauses has unequal fibers.

## Read the actual input

The [inverse](../experiments/inverse_rank_on_balanced_demand_words.py) accepts the indexed input of the forward theorem. For both fixed-header modes of `Printed`, `acquire` takes the flat ordered literal triples and a public blank layout. The layout is independent of the formula, prefix, query, trial, site permutation, site signs and bank swaps. It fixes the underlying check systems, their ordering and the header convention. Generate it with an empty mask and history. Any placeholder site permutation, signs and swaps work. For a polynomial clock use identity order, positive masks and zero swaps directly in the layout loop. The finite test deliberately uses a different seeded permutation. No seed search is needed.

1. Read the control pins at their first occurrences. A triple per variable gives a live flag and the two field constants. Equal constants give the complementary earlier answer. An unset pair is $`(0,1)`$. Require a prefix and at most one live position outside it. The remaining pins are clause activations. They never specify the unknown marker.
2. The template sizes give the start of the appended counters. Visit order and cut positions are independent of signs and choices. Each site addition at width eight writes fifteen gates of four clauses. The first literal of the first clause at stride sixty is its signed incoming site. Read 133 of these per pool and check a permutation of the site names. Skip 9,282 clauses per site module plus 120 or 274 per assigned link module. The second literal at zero-based row 526 of each original bank block gives the first signed site if the first token wants a one, its negative otherwise.
3. Rename every site reference by the resulting signed permutation. The absolute new mask comes from the printed site literal directly. The relative renaming also accounts for the placeholder mask. Compare the whole rebuilt signed stream including the suffix. This rejects malformed signs and inconsistent repeated references even when all probes agree.

For the unamplified family `read_small` takes only the literal array. The absolute first name of row ten is $`6+133(14n+8\binom n3)`$, strictly increasing in $`n\ge3`$. Reject values above the number of clauses. The second clause of the first pin starts with $`(3,-4)`$ in balanced mode and $`(3,4)`$ in single mode. For a fixed growing compiler the public size and prescribed matrix construction suffice. Charge generating the checks, basis changes, complete numbered template and scan of every literal. For arbitrary systems charge the supplied blank too. No identification under a permutation of all clauses is used.

## Invert every choice

The first wire gives the marker. Count signed sites in each pool and subtract 59 to recover its digit. Verify both field equations. All intervals and link residues now follow from the site sequence and the printed lists.

At a site let $z$ be the number of completions through its zero branch, at the old prefix. On the selected branch with bit $b$, pack the local link digits, least significant first, into $`0\le r\lt d`$ with $d$ their product radix. A link digit is the index of its actual bit string in lexicographic residue order plus the list length times the local cutoff index. Read this index after the population gates, before the comparisons. At length $h$ skip $`h(2\lfloor\log_2 h\rfloor+1)`$ gates. An empty list of links gives radix one and digit zero. For suffix rank $s$ the parent rank is $`bz+r+ds`$.

If $b=0$ this is strictly below $z$. Otherwise it is at least $z$. Subtract the offset, take remainder and quotient, and obtain the digit and suffix. Work backwards from zero at the end of each pool. Outside this rank, pack the site cutoff index and then the injection rank. For each token the selected leaf is an index among increasing available destinations of its polarity. Delete it before reading the next choice. Both bank orders matter.

In each packet read the one-hot color of each of the 101 off-tree edges in the forward forest order. These are successive digits in radix $q$. All remaining colors and local auxiliaries are forced. Pack all pools followed by all packet ranks, least significant first. Re-emit and compare every wire. Every legitimate word returns by the forward proof. Check the fixed wire length before indexing and reject out-of-range digits. Each integer has bit length linear in the number of wires. The 134-level recurrences, forest traversals and arithmetic have polynomial total cost.

Pad physical and code registers to a common width. Tag the two sides and exchange a pair exactly if each direction accepts and returns the other. All other strings, including incorrect padding, are fixed. This gives an involution even on a false formula. Reversible evaluation computes the result by XOR into a fresh register, uncomputes the work, swaps the registers and uses the same XOR evaluation to clear the old input. [Lean](../lean/BalancedDemandRank.lean) proves both local interval identities and the involution for arbitrary partial readers at trust zero. It uses at most propositional extensionality and quotient soundness. The printer correspondence and quantum argument are mathematical.

## Remove only an independent register

Let $S$ be the complete satisfying words in the chosen trial domain. When it is nonempty the exchange acts, suppressing padding and tags, by

```math
 \frac1{\sqrt{|S|}}\sum_{w\in S}|w\rangle
 \longmapsto
 \left(\frac1{\sqrt{|C|}}\sum_{c\in C}|c\rangle\right)
 \otimes |U_K\rangle,\qquad
 |U_K\rangle=\frac1{\sqrt K}\sum_{i=0}^{K-1}|i\rangle .
```

More generally any amplitudes on $C$ transfer when the conditional rank state is the same uniform vector. Equal measured weights alone do not suffice. Negate the amplitudes on the last half of the even rank range for just one of two covers. Their two conditional rank vectors are now orthogonal. Tracing out the rank destroys the off-diagonal term. No operation on rank alone sends both vectors to one clean vector.

On the [unique affine expansion](one-affine-cover-or-four-homogeneous-covers.md#matrices-and-optimality) use the public pivots to recover the old field coordinates, then recover each old bit from the first of its thirteen translates by adding two modulo fifteen. Check the [original formula and earlier answers](one-uniform-pair-for-all-clause-activations.md). Forward substitution regenerates the entire cover uniquely for this assignment and marker. Another reversible exchange therefore leaves just the assignment and any necessary marker. A live query makes the marker a known function of that assignment. With no query the two free values give a separate Hadamard bit if both are included equally. This applies to every legal history and both possible trials. No unique projection is assumed for arbitrary supplied fields.

## Finite coherent clock

Set $`w=\lceil\log_2 K\rceil`$. For a prefix containing $n$ legal completions, of which $a$ use next bit zero, rotate the next zero qubit to amplitudes $`(\sqrt{a/n},\sqrt{1-a/n})`$. Compute the two lengths by intersection with the interval of ranks. Take identity on empty prefixes. The ideal operations give equal positive amplitudes by telescoping the conditional probabilities. Singletons need no preparation.

Use the [oblivious amplitude amplification identity of Berry et al., equations 12–14](https://arxiv.org/pdf/1412.4687#page=3). Here is a finite implementation retaining the work qubits. Write $J=XZ$ for the real quarter turn. Put $`D=2^\ell`$ with $`\ell\ge3`$. Round the two ideal amplitudes multiplied by $`D/2`$ down to even integers $u,v$ by integer square roots. Assign $u$ addresses to $I$ and $v$ to $J$. Split the remaining even number equally between $I$ and $-I$. This fits since the ideal sum of the two probabilities' square roots is at most $`\sqrt2`$. Apply Hadamards on the address bits, the controlled signed gates and the same Hadamards. Comparisons and address bounds are computed and uncomputed reversibly. For this unitary $W$, its zero-address block is $`M=(uI+vJ)/D`$.

Let $R$ negate precisely the zero addresses. Expanding $`-WRW^\dagger RW`$ gives zero-address block $`3M-4MM^\dagger M`$. Write $`\rho=\sqrt{u^2+v^2}/D`$. Then $`M^\dagger M=\rho^2 I`$. Rounding moves $M$ from half the intended rotation by at most $`3/D`$ in operator norm. Thus $`\rho\le1/2`$ and $`0\le1-4\rho^2\le12/D`$. The block error is at most $`12/D`$ by comparison with $2M$. The squared leakage is exactly

```math
 1-\rho^2(3-4\rho^2)^2=(1-\rho^2)(1-4\rho^2)^2.
```

This bounds the full vector error by $`24/D`$, including nonzero work. Because each prefix controls a separate block this bound persists on superpositions. Uncompute the length data using only the preceding bits. Summing errors along the ideal path gives at most $`24w/D`$. Choose $`D\ge24w/\epsilon`$. The reverse circuit clears an incoming uniform rank to the same accuracy by unitarity. The clock is polynomial in the print size and $`\log(1/\epsilon)`$, using Hadamard and reversible Boolean gates with signs. There is no postselection. Exact cleanup to blank workspace with just this finite gate set would imply exact preparation from zero by reversal. Every basis probability from zero with a fixed number of Hadamards and real signed permutations is dyadic, while $`1/K`$ has an odd denominator factor.

The input state still costs whatever prepares it. On a false instance the permutation remains defined but there is no uniform satisfying vector. On any instance measuring an arbitrary candidate and running the original clauses checks it directly. Preparation error adds to the conversion error. This gives neither an unconditional witness generator nor a decision under $P=BQP$.

## Checks

```sh
python3 -B experiments/check_rank_cleanup_on_balanced_demand_words.py
lean --trust=0 -DwarningAsError=true lean/BalancedDemandRank.lean
```

The [signed replay](../experiments/check_rank_cleanup_on_balanced_demand_words.py) inverted all fourteen equal-digit cases at both markers on 95,669 physical bits, with twelve malformed controls. Raw streams of 41,213,028 and 41,213,078 clauses gave mask 251 at query zero and mask 223 at query two after answers one and zero. Both 3,214,074-bit witnesses returned their original 190,589-bit rank and the opposite markers zero and one respectively. The first failed after one activation change to 255. Truncated, packet-corrupted and suffix-corrupted prints failed. These finite streams use the unamplified check pair. All 7,260 paths through interval sizes one through 120 passed by rational products. The test explicitly applies the reflected gates in 135 six-bit address examples and checks selected large branch rounding at both physical sizes. No exponentially large state was enumerated.
