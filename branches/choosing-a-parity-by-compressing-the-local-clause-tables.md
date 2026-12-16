# Choosing a parity by compressing the local clause tables

December 16, 2026. Family 947, BIAS. This is an actual proposal for the [two-word operation](two-public-words-with-a-local-correction-to-the-cut.md#the-operation-that-would-suffice). It reads a proper ternary formula alone. It is always defined, and the prediction on a pair is strictly better than half. Its **excess can be exponentially small**, which defeats the proposal for the uniform search application.

## A total rule

Use the original positions of the proper formula, including all auxiliary gates. Number them from zero in this description. Build a table of admissible patterns for each triple of names from all clauses on that triple. The first $`a=\min(4,N)`$ names of the $N$-bit input get a joint table $T$ from just the clauses within them. With an empty local table the promise has already failed and the program can use an ordinary uniform parity on the raw names.

On $T$, try the identity followed by the possible single changes of coordinates

```math
 x_t\longleftarrow x_t+x_i x_j
```

over the binary field on three distinct addressed sites. Try all binary linear maps following these changes. Take a shortest list of output bits injective on $T$, using fixed enumeration order. All this has constant cost apart from getting the clauses.

Call these bits the start of the key. All first $a$ positions are determined by the key on satisfying inputs. From each triple table, if agreement on the positions already determined forces agreement on another position, add that position to the determined set. Close under this rule. When a position remains, append the first such raw bit to the key, add it to the determined set and repeat. At most $N$ positions can become determined. One need only revisit tables incident to a new position. This argument proves injectivity of the key on **every** pair of distinct satisfying inputs by induction. No satisfying input has to be computed to build it.

For a key of width $b$ draw a uniform $b$-bit string. On a nonzero draw return its linear combination of key bits. The resulting function on arbitrary assignments is a parity with at most one extra AND of two specified positions. On the zero draw return a fresh uniform parity of the original $N$ names. Every pair of distinct satisfying inputs is separated with probability exactly

```math
 \frac12+2^{-b-1}.
```

Indeed the key difference is nonzero and exactly half the strings pair to one with it. The all-zero string does not, and the replacement separates with probability one half. All tables, coins, coefficients and arbitrary dummy evaluations have polynomial cost. The [program](../experiments/choosing_a_corrected_cut_from_small_clause_tables.py) returns the explicit rule. A caller with only evaluation access can also reconstruct it with [finite differences](../experiments/adding_a_local_correction_to_a_public_parity.py).

A sufficient width for this rule is $`O(\log N)`$. The induction above would then itself permit search by enumerating the keys. In the terminology of model counting this is functional determination by a small key, closely related to **independent support**. [Soos and Meel, Arjun, ICCAD 2022, Lemma 3.1 and the following paragraphs](https://www.cs.toronto.edu/~meel/Papers/iccad22.pdf#page=2) compare two copies to certify determination. They use SAT queries and explain the cost of imposing a conflict budget. Here the public construction uses a weaker polynomial test with a possibly nonlinear key. An exact SAT oracle would remove the intended difficulty.

## One bit saved by the permitted correction

Take the first four bits as a little-endian integer. The table

```math
 T=\{0,1,2,3,4,5,8,14\}
```

is specified by its projections to triples. The $28$ differences taken with multiplicity cover every nonzero four-bit vector. No three-bit linear map is injective. More generally any **common** mixture of parities on these four bits has minimum separation at most $`8/15`$. Average over the fifteen distinct directions, on which each nonzero parity separates eight. Uniform nonzero coefficients attain that value.

Change bit three by the product of bits one and two. The resulting set has no difference fifteen. The three masks $`3,5,9`$ have common kernel $`\{0,15\}`$. This saves one key bit. The bounded draw gives $`9/16\gt8/15`$. This comparison uses the same first table for all pairs. A distinct computation reading the later clauses can use a different parity for each formula.

The tests copy the four sites, restrict the copies by their projections to a prescribed pair, and append a uniquely determined parity chain. Every pair of binary words is determined as a set by its singleton and pair projections. Indeed a coordinate where they differ identifies which word supplies every other coordinate. Thus these formulas have exactly the desired two extensions. For every choice, the same initial triple tables pass. At $8$, $71$ and $`1\,025`$ sites the shuffled clauses gave this same three-bit key and all $168$ expected words passed. At the first size all $`57\,344`$ checks of the explicit map, the unreduced key combination and a reconstruction by dummy calls agreed. This includes unsatisfying inputs.

## Failure with auxiliary gates

[Guarding each clause](why-a-short-certificate-can-reject-every-corrected-cut.md#the-actual-proper-input) retains exactly one extension per genuine word. The directed implication cycle has only the all-zero and all-one words. With eight raw sites and the grid of side three, the proper version has $`38\,200`$ sites and $`140\,990`$ distinct clauses. The public rule returns width $`38\,198`$. Interchanging the first and last positions gives width $`38\,200`$. Neither renaming nor adding the gates increased the number of words. The [certificate obstruction](why-a-short-certificate-can-reject-every-corrected-cut.md#consequence-for-keys) proves the asymptotic failure for every numbering.

There is a useful control on the scope. With the original numbering, [strip](../experiments/guarding_each_old_clause_against_a_certified_key.py) recovers the old input by trying the possible private block sizes. It reads the two positive-output AND clauses per controller, rebuilds the entire candidate print and compares clause sets. This takes polynomial time even by direct enumeration. The old cycle immediately permits the first bit. Removing one clause or applying the indicated transposition made this recognizer decline. In general the recovered clauses can be an arbitrary proper input with two words. Recognizing this one compiler does not supply the required rule on those inputs.

```sh
python3 -B experiments/choosing_a_corrected_cut_from_small_clause_tables.py
python3 -B experiments/guarding_each_old_clause_against_a_certified_key.py
```
