# Forced prefix answers without private witness recovery

December 16, 2026 · Family 947 · `MISS` · r1861.

The [two-prefix lower bound](how-many-hash-rows-can-name-an-arbitrary-sat-prefix-list.md#lower-bound-for-the-encoding) required exact projection onto the requested prefixes. Here **only the reply bit matters**. This gives one common adverse input for all readers with a specified limit on how they combine the two visible parts of the print. The direct reader at the end explains the limitation.

## A common forced test

Use one proper formula with public header $i$ of $n$ bits, free argument $x$ of $n$ bits and marker $b$ constrained to $`[i=x]`$. Pin the header. For request $j$, ask whether the two prefixes $`(1,j),(0,j)`$ in marker and argument admit extensions. Equivalently use one-hot indicators for the argument blocks and one affine row per block selecting its required value, as in the parent. Both arms are publicly available. Exactly one is feasible, with normalized label $`[i=j]`$. In particular a single request against all the others supplies all opposite pairs at this header. The printed source, polarity and header stay fixed throughout that test.

Here is the restriction on a reader. It may use an entirely different private relation.

* Split the visible data into the header and the request. All common data and the reader description are free on both sides. Allow any deterministic communication protocol of at most $c$ bits between the sides, including preprocessing. At each terminal transcript the header side defines arbitrary legal states and an output bit of each. Each state exposes $N$ bits to the last test. The request side specifies up to $k$ affine equations on those bits. The two sides may use their entire respective inputs.
* For each pair there must exist a legal state passing all the equations. All passing states must give the same output bit, the reader's reply. There is no requirement to know a passing state, to return the original assignment, or to use its true marker. A total deterministic reader can be charged through any representation satisfying this rule. The external clock for the original reader still counts all computation.

Put $`L=\sum_{a=0}^{\min(k,N)}\binom Na`$. Among all $`2^n`$ headers, at most $`2^cL`$ have **no collision** for that reader. Hence if

```math
G\,2^cL\lt 2^n
```

then a single header has a collision for **every** one of $G$ readers. In fact at least $`2^n-G2^cL`$ headers do. We allow different internal relations, protocols and orientations. These are single-request readers. The estimate does not cover passing true earlier labels between requests.

To prove this, consider only the headers without a collision. For each such $i$, on request $i$ choose a passing state and record the terminal transcript. Its output is opposite to every reply on a different request at that header. Group the chosen states by transcript. Within one group, every crossed pair follows the same transcript. This is the deterministic rectangle property, by induction on the successive messages. Use the chosen exposed word at header $i$ with the equations for request $j$ in the group. It passes at $`i=j`$. At $`i\ne j`$ it must fail, because its reply bit would otherwise still be admissible. Thus each group gives an identity matrix of passing indicators.

Over the binary field the product of the accepting affine factors is linear on the multilinear lift of degree at most $k$. Apply [SelectingPublicPrefixes.cost](../lean/SelectingPublicPrefixes.lean) with each chosen state labelled by its header. The dimension within one group is at most $L$. There are at most $`2^c`$ terminal transcripts. This proves the bound. The only use of uniqueness is at the **response**. If a procedure may output either bit of a multivalued surviving relation by inspecting both inputs again, its selection rule must also be accounted for.

## Paying for the join

For $`G=2^g`$ and $`c+g\le n`$, give each reader a different guess for $g$ header bits. Send $c$ other header bits to the request side. Let $`u=n-c-g`$. Use a private flag and $k$ blocks for a private argument on the remaining $u$ bits. If the guess and sent bits agree with the corresponding request bits, require the flag and select the requested tail. Otherwise disable the flag and allow any tail. This is one equation per block on one-hot indicators indexed by flag and local digit. Each equation selects the appropriate set of addresses, with all blocks sharing the flag. Use the flag times equality of the private and actual header tails as the output. One reader has the correct guess on the entire test. It is correct at every request. A header-dependent complement preserves collision avoidance.

This construction needs at most $`2k\,2^{\lceil u/k\rceil}`$ exposed bits for $`k\ge1`$. With $`k\le N`$ the lower bound needs $`N\ge(k/e)2^{u/k}`$ to avoid the simultaneous test. Both constructions are efficient in the actual table size, including preparing and solving the displayed private systems. The original equality test can also use a fixed proper formula of size polynomial in $n$ by pinning the argument with $n$ unit rows. The reader's internal row bound is separate from the physical width.

The [standard rectangle comparison](https://arxiv.org/pdf/1403.8106#page=1), Lovett’s survey opening argument crediting Mehlhorn and Schmidt, bounds rank by the number of monochromatic rectangles. Here the rectangles need not be monochromatic. They still have a final existential affine test, whose cost is charged by a selected state at each diagonal entry. This last connection and the menu count are handwritten. No independent novelty claim is made.

## Why direct access survives

A public program can compare $i$ with $j$ in linear time after decoding them. It can even specialize its last affine row to pin the marker to the result. This uses the header and the request together. A one-bit result of that joint computation need not be obtainable by a one-bit separated protocol. The unrestricted reader remains a counterexample to applying this bound with an arbitrary communication cap. `MISS` stays open.

[The signed test](../experiments/forced_prefix_answers_without_private_witness_recovery.py) at `5677b3359` uses two header bits, two argument bits, one request row and the same raw marker. All sixteen pairs and both polarities were checked. The original row selects one word. The specialized row keeps the same bit but allows three arguments on a mismatch. Across both signs 48 surviving words have a different private argument from the original. The right-side matrix of the last equation changes from rank one to four. Both diagonal passing matrices have rank four. There are 64 and 160 complete signed checks respectively, each on 17,891 lifted names and 69,843 active clauses. Four further small menus test the sent bits, guesses, arbitrary header complement and the shared private flag.

```sh
python3 -B experiments/forced_prefix_answers_without_private_witness_recovery.py
```
