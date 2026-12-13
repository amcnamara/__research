# Sampling a rare parity after restoring a signed SAT word

Family 001, December 13 UTC. Working result for `sampling-a-rare-restored-sat-parity-from-low-rank-cut-tables`. [Sampler](../experiments/rare_restored_sat_parities_by_conditional_tree_completions.py) · [Checks](../experiments/check_rare_restored_sat_parities_by_conditional_completions.py) · [Lean](../lean/ParityCoverPrice.lean)

**Result.** Give the [signed restoration reader](the-degree-of-a-restored-sat-observation-on-the-actual-product-fiber.md) its usual input and one requested XOR on any of the original names. On its checked fixed-degree, logarithmic-cut class we can now sample a **uniform complete satisfying word with that XOR** in expected polynomial bit time, even when the fraction passing is exponentially small. Emptiness is decided exactly. There is also a fully polynomial randomized relative approximation scheme for the passing count. Computing it exactly is #P-hard under polynomial-time reductions, already on independent binary pairs with free bits, fixed boundary degree one, and a sum of private outputs.

The previous representative list answers existence and can return a single word. Its frequencies can be wrong. An additional parity on a fixed number of linear features can instead be implemented by enlarging the [old count tables](linear-coupling-between-recovered-quadratic-sat-factors.md) to carry the features. Our bound uses degree in the parameters on their actual solution set, allowing arbitrarily many operands. The correction for overlap uses the same counting principle as the coverage estimator of [Karp, Luby and Madras](https://doi.org/10.1016/0196-6774(89)90038-2). Here a large union can cancel to a tiny event under XOR. The main step bounds the cost of those cancelled terms.

## Counted tree

A fixed rooted tree has \(h\) positions in parent-first order, a prescribed root state and explicit local choices. A choice specifies the state it consumes, one state for each child, and a binary vector. Derivations choose once per position, consistently. Their label is the XOR of all chosen vectors. Repeated choices and repeated labels count separately. Let \(M\) be the total number of choices. For any pins fixing some positions to particular choices, recompute feasible counts in every cell by sums of products. A uniform random rank then gives a uniform derivation by ordinary mixed-radix unranking. Counts have polynomial bit length since there are at most \(\prod_i\max(1,M_i)\) derivations for menu sizes \(M_i\).

In the signed reader take the actual two-direction cut tree with cell states (incoming, outgoing). A merge choice selects an allowed pair of child cells and contributes zero. Each local solution at a leaf is a different choice contributing its vector in reduced coordinates. Enumerating these choices costs polynomial time under the checked logarithmic leaf bound. The root cell is \((0,0)\). A new root includes an additional binary leaf for every independent eliminated or private seed, with labels zero and its own coordinate bit. In the purely affine case use only independent bits. Each full legal parameter vector has exactly one derivation. The leaf coordinates are in a direct sum, and the chosen inputs determine both transfers across every cut. The [inverse sections](hidden-quadratic-factors-in-a-shared-sat-sign.md) give a bijection to complete original words. The code checks the total against the old unranking count and verifies the original clauses on restoration.

More generally, let the test \(F\) of a derivation's label agree with some binary polynomial of degree at most \(k\) on attainable labels. Only evaluation there is needed. For a prescribed parity value \(s\), evaluate \(1+s+\sum_{j\text{ queried}}x_j\) over \(\mathbb F_2\) after restoration. The previous test of every inverse layer gives \(k=d\) for boundary names and \(k=2d\) including private names. Unsupported width or degree is outside the theorem. The generic tree entry takes the degree as a premise.

## A random XOR of simple conditions

A term is the entire set of derivations extending some pins. Its weight is that set's exact cardinality. We construct a list of such terms whose pointwise XOR is the test. For \(T\) accepting derivations and total term weight \(W\), including all overlaps, we claim
\[
       \mathbb E W \le B_k(h) T,\qquad
       B_k(h)=\sum_{i=0}^{k}2^i\binom{h}{i}.
\]
A recursive call works under its existing pins, with an active prefix of length \(h\) and zero labels after that prefix. Skip an empty call. For \(k=0\) evaluate on any legal label. For \(h=0\) evaluate at zero. Return the current pins exactly when the test passes.

Otherwise, for each active node and each state of positive subtree count, independently choose a uniform legal subtree derivation given that state and the pins. Write \(A_{i,s}\) for its label. Inactive subtree labels are zero. For choice \(t\) at position \(i\), with state \(s\), local vector \(v_{it}\), and child states \(s_c\), form
\[
   D_{it}=A_{i,s}+v_{it}+\sum_{c\text{ child of }i}A_{c,s_c}.
\]
Ignore choices with no completions. Put \(a=A_{0,\mathrm{root}}\). For any legal choice sequence \(t_i\), the successive labels
\[
   H_i=a+\sum_{j<i}D_{jt_j},\qquad 0\le i\le h
\]
are attainable. Indeed, retain the actual choices before \(i\), then complete each pending subtree by its chosen derivation. Expanding one further node removes its old completion and inserts the actual choice and the new completions. The last label is the original label. Inactive subtrees admit arbitrary legal completions with label zero.

* Include the current pins once if \(F(a)=1\).
* For each \(i<h\) and each \(t\) with \(D_{it}\ne0\), fix that choice. Skip globally infeasible pins. Recurse with prefix length \(i\), earlier labels \(D_{ju}\), all other labels zero, and the test
\[
          y\longmapsto F(a+y)+F(a+y+D_{it}).
\]
Use fresh independent completions in the recursive call and concatenate its terms.

For every legal child derivation, both arguments occur as successive parent labels. Hence a polynomial extension of the parent test gives an extension of degree at most \(k-1\) for the child, by cancellation of top-degree terms under a fixed translation. This applies even if no particular extension is known. For a given derivation only the subcalls whose extra pin it satisfies can contribute. The resulting XOR telescopes from \(F(a)\) to \(F(H_h)\). In particular, if \(T=0\) all attainable labels fail, all subtests are identically zero and there are **no** emitted terms. If \(T>0\) some term is necessary.

To bound weight, take a uniform legal derivation independent of the chosen subtree completions. For each fixed \(i\), conditional on the chosen prefix of the derivation, the pending subtrees are independent and uniform in their states under the pins. Replacing all of them by the sampled completions preserves exactly that conditional law. This is a statement averaging over the completions. The two consecutive hybrids need no independence. The expected cost of the constant term is \(T\), and the expected sum of true passing counts of child calls at position \(i\) is at most \(2T\), since a changed bit needs at least one passing endpoint. Conditioning on the parent's choices before applying the child bound therefore gives
\[
   \mathbb E W \le T\big(1+2\sum_{i<h}B_{k-1}(i)\big)=T B_k(h).
\]
The binomial identity follows by Pascal's rule. The [Lean declarations](../lean/ParityCoverPrice.lean) telescope the Boolean values, bound changed counts and check the base and step of the binomial recurrence. Lean 4.19.0 with trust zero and warnings as errors reports propext for `telescope` and `start`, propext and Quot.sound for `changed_mass` and `step`. The probabilistic argument and tree correspondence above are separate.

## Distribution and costs

Choose a uniformly random incidence in the disjoint union of terms by integer weight, then unrank inside the term. If the proposed derivation occurs \(m\) times in the list, reject for even \(m\), otherwise keep with probability \(1/m\). Every accepted derivation has probability \(m/W\cdot 1/m=1/W\) per trial and all others have probability zero. Given the terms, repeating yields a uniform output with expected \(W/T\) trials. Averaging the preparation gives at most \(B_k(h)\) trials. Choosing a single unlucky preparation can be costly.

Depth is at most \(k\), with at most \(1+M+\cdots+M^k\) calls. A test costs at most \(2^k\) original evaluations. Recomputations, exact overlaps, pin lists, integer weights, counts and restorations use polynomial work and space for fixed \(k\). Exact bounded-integer draws take expected polynomial fair-bit time by rejection. One can terminate with a small failure probability by a time cap using Markov's inequality. A fixed number of simultaneous tests also works by multiplying their indicators and adding their degrees. This bound alone gives no polynomial guarantee for a growing total degree.

For relative error \(1/q\) and failure at most \(2^{-r}\), with positive integers \(q,r\), handle zero separately. Take the lightest of \(r+1\) fresh preparations. With failure at most \(2^{-r-1}\), it has \(W\le2B_k(h)T\). In \(6B_k(h)q^2(r+2)\) independent incidence trials estimate \(T\) by \(W\) times the fraction kept. Multiplicative Chernoff bounds the additional failure by \(2e^{-r-2}<2^{-r-1}\). The implemented version uses ideal random integers. For a strict time bound, use \(r+1\) instead of \(r\) throughout and cap each bounded-integer draw at \(r+1+\lceil\log_2 L\rceil\) attempts for a polynomial upper bound \(L\) on the number of such draws. Each attempt succeeds with probability at least half, so a union bound covers timeout. This is a classical approximation algorithm on the checked class.

## Why exact counting is different

Start with a graph on \(n\) vertices, removing isolated vertices and remembering their factor of two. Grant [Valiant's counting theorem for monotone 2-CNF](https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/enumerate.pdf), equivalently counting vertex covers, or independent sets by complementation. Even the bipartite version is [#P-complete](https://doi.org/10.1137/0212053). Use a free boundary bit \(x_i\) per vertex, and for each edge \(ij\) take \(2\ell\) distinct boundary pairs \(y,z\) with \(yz=0\). For every copy print functional private products
\[
        (1+x_i)y,\qquad (1+x_j)z .
\]
Query the XOR of **all** these outputs. The private gates have unique completions and impose no further feasibility constraints. The vertex bits are free radical coordinates. The independent pair polars have width zero, the restored boundary is affine and every probe has degree at most two.

For fixed vertex bits, one pair contributes signed count \(1+(-1)^{1+x_i}+(-1)^{1+x_j}\), respectively \(-1,1,3\) on zero, one, or two selected endpoints. Thus, writing \(T_s\) for the count at sign \(s\),
\[
 T_0+T_1=2^n 3^{2\ell |E|},\qquad
 T_0-T_1=\sum_{S\subseteq V}9^{\ell |E(S)|}.
\]
Choose \(\ell=n\). The second expression modulo \(9^\ell>2^n\) is exactly the independent-set count. One exact parity count suffices by subtraction, with polynomially many bits. This is a hardness statement for exact counts. The small difference used by the reduction need not survive relative approximation of either count.

## Actual controls

On each of two disjoint rings impose \(a_i b_i=a_{i-1}\) cyclically. Each has \(2^n+1\) words, with all \(a=0\) and free \(b\), or all \(a=b=1\). With mode bits \(A,C\) and free bits \(x,y\), query the XOR of two private products \(Ax,Cy\). Sign one has \(2(2^{n+1}+1)\) words among \(4(2^n+1)^2\). With all \(b\)'s one, six of the sixteen choices pass, excluding any single affine system for the event on this slice. Tracking those four bits in the old count tables would suffice for this example. Its purpose is to price unconditional rejection and exercise the general construction on actual rare signs. The graph-count example above allows growing interaction.

The [literal checker](../experiments/check_rare_restored_sat_parities_by_conditional_completions.py) uses the measured order, two-way width two throughout. It changes basis on all boundary names at sizes two and four and checks both signs, all complete words against the original unranking and all term masses there. In all four cases it verifies sixteen returned words directly.

| Ring length | Signed clauses | Passing | All | Prepared weight | Terms | Trials for 16 words |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 216 | 18 | 100 | 542 | 17 | 435 |
| 4 | 572 | 66 | 1,156 | 10,222 | 24 | 2,924 |
| 8 | 104 | 1,026 | 264,196 | 1,028 | 2 | 16 |
| 16 | 200 | 262,146 | 17,180,393,476 | 1,048,592 | 5 | 68 |

The checker also verifies the affine and empty cases. On the 417-clause restored cycle with both kinds of free seed it enumerates 108 words, four passing the private test and forty passing the boundary test, with an impossible sign of weight zero. At \(\ell=1\), the two- and three-vertex clique tests give \(T_1=12,2536\), and residues 3 and 4. Random sibling tests with conditioned states cover 6,400 derivations and reach overlap twelve. A two-choice binary chain with a single passing word yields weights \(1,3,5,7,9,11\) in proportions \(3,6,3,1,2,1\) out of sixteen under exhaustive completion tapes, mean \(9/2\). The per-word thinning probabilities are checked by exact fractions, including overlaps two and three.

Finally let one root choice force a unique passing suffix and the other permit all \(2^r\) failing suffixes, with the tested bit on the root alone. A failing root completion gives weight one. A passing root completion includes the whole tree and adds all failing words for cancellation, giving weight \(2^{r+1}+1\). Its probability is \(1/(2^r+1)\). Both are tested at \(r=60\). Thus the preparation randomness in the expectation is essential for this method. The argument leaves unrestricted observation degree and arbitrary high cut rank open.
