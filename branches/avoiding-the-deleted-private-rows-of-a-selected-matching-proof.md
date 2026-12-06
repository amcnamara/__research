# Avoiding the deleted private rows of a selected matching proof

Consider the numbered two-clique half-clique test of the [fixed-file deletion theorem](private-clause-deletions-in-fixed-rat-proofs-on-original-matching-permissions.md). An \(n\)-by-\(n\) missing cross-edge graph gives a negative exactly when it has a perfect matching. A minimal negative is the permutation matrix \(P_\pi\), chosen below uniformly. The list of complete proof files has total polynomial encoded length. Its additions, candidate RAT pivots, deletions and their order are fixed before the input. The choice of a successful file can examine the whole input. The statement also applies to a list covering only some inputs.

For file \(j\), let \(B_j\) contain a physical cell \(e\) when, immediately before a RAT-eligible addition with positive private pivot \(p\) in that cell, the original opponent \(W_p\) has zero live copies. The opponent contains \(-p\) and the two other private bits positively. It starts with one copy. Textual deletions subtract one if present; an addition of the same signed clause restores one. Thus \(B_j\) is fixed by the file and its initial numbered rows. A charged cell requires the deletion of a real original clause spelling. The addition at which it is charged can itself pass by RUP.

**Theorem.** Fix a polynomial size exponent \(D\). Write \(J_\pi\) for all files accepted on the original \(P_\pi\), and set \(d_j(\pi)=|P_\pi\cap B_j|\). For some constants \(c>0\) and \(K_D\),
\[
\begin{split}
 \Pr_\pi[\exists j\in J_\pi:\ d_j(\pi)\le d]
 &\le n^{K_D}\exp[-c\min\{\sqrt n,n/\max(1,d)\}],\\
 \Pr_\pi[\exists j\in J_\pi:\ |B_j|\le k]
 &\le n^{K_D}\exp[-c\min\{\sqrt n,n^2/\max(1,k)\}].
\end{split}
\]
Consequently for every fixed \(A>0\), except on an \(n^{-A}\) fraction, **every successful file** charges at least \(\Omega_{A,D}(n/\log n)\) positions of this very permutation and \(\Omega_{A,D}(n^2/\log n)\) distinct cells of the physical input. Positions of the permutation correspond to *missing* edges in the allowed host. The earlier near-quadratic bound on the union across a complete list is a separate assertion. This proof improves the earlier individual-file bound by both factors of \(\log\log n\).

## A restriction that needs no enumeration of hits

Expose the entire permutation \(\pi\) and choose an independent uniform \(t\)-set \(R\) of rows. Its image \(C=\pi(R)\), the two sets, and the matching on their complements describe a chart. Conditional on that chart the internal permutation is uniform over its \(t!\) possibilities. A deficient arbitrary \(t\)-by-\(t\) core remains deficient on the full board since the only edges outside the core are the fixed matching on the complements.

For each fixed chart compile one monotone circuit per file. Set its destructive cells in the core to zero, fix the complementary matching and all other exterior cells, and run the parent's positive-support compiler on the remaining coordinates. This is its case of no selected destructive hits. Protected original opponents suffice to project every lost false pivot to RUP. The compiler tests the upward closure of the projected validity predicate. Hence it accepts a successful raw input when the core avoided that file's destructive cells, and accepts only if a subgraph of the given core has a perfect matching. Disjoining all these circuits has size \(s=n^{O_D(1)}\), independent of how large individual \(B_j\) are or how much they overlap. It is sound on **every** deficient core. All files are in this circuit before the internal input is drawn.

If the resulting monotone circuit accepts a fraction \(\alpha>0\) of uniform \(t\)-edge permutation matrices, then an OR of at most \(\lceil(1+\ln(t!))/\alpha\rceil\) column-permuted copies covers every such matrix. Indeed the expected number left uncovered is less than one. Monotonicity gives acceptance on every supergraph of a perfect matching, and column permutations preserve soundness on deficient graphs. Rao's monotone lower bound now gives
\[
            \alpha\ \le\ (2+\ln(t!))(s+1)\exp(-c_0\sqrt t).
\]
It suffices to use \(2t\) vertices, target matching size \(t\), and a smaller threshold \(\lfloor t/2\rfloor\), so the strict separation of thresholds is respected. Absorb small \(t\) and polynomial factors into \(n^{O_D(1)}\). [Rao, Theorem 1](https://homes.cs.washington.edu/~anuprao/pubs/matchinglowerbound.pdf) · [Original signed projection and support proof](private-clause-deletions-in-fixed-rat-proofs-on-original-matching-permissions.md)

Now fix a full \(\pi\) on which some successful file has at most \(d\) charged permutation positions. Choose such a file using \(\pi\) alone, before the independent row subset. If \(R\) avoids its charged positions, suppressing all destructive core coordinates leaves exactly the original input, and the chart circuit accepts. The conditional probability is at least
\[
     H(n,t,d)=\frac{\binom{n-d}{t}}{\binom nt}.
\]
In particular the expected value of \(H(n,t,\min_{j\in J_\pi}d_j(\pi))\), assigning zero when there is no successful file, is bounded by the chart acceptance upper above. This inequality works even if the union of the \(B_j\) covers the whole board.

For \(t\le n/2\) and \(d\le n/4\), the exact product for \(H\) gives \(H\ge \exp(-4td/n)\) by \(\log(1-x)\ge-2x\) on \([0,1/2]\). Division by this probability is affordable even when it decays with \(n\). Choose \(t\) as the integer part of the square of
\[
              \min\{\sqrt{n/2},\ c_0n/(16\max(1,d))\}.
\]
Whenever this quantity tends to infinity, \(4td/n\le c_0\sqrt t/2\); bounded values give the trivial probability upper after adjustment of constants. This proves the first bound. In contrast, a general nonzero low-hit allowance \(r\) costs up to \((t^2+1)^r\) circuits. The avoidance argument needs one per file on the chart.

## Rook numbers transfer the charge to the physical board

Let \(r_\ell(B)\) count the sets of \(\ell\) nonattacking rooks on \(B\), and let \((n)_\ell=n!/(n-\ell)!\). A fixed such set has \((n-\ell)!\) complete extensions. Thus for the unconditioned uniform permutation
\[
 \mathbb E\binom{|P_\pi\cap B|}{\ell}
    =r_\ell(B)/(n)_\ell,\qquad
 \Pr[|P_\pi\cap B|\ge\ell]\le
     \left(\frac{e|B|}{\ell(n-\ell+1)}\right)^\ell .
\]
This counts injective row and column choices, including boards concentrated in a few rows. In a uniform \(t\)-edge partial matching the corresponding factorial moment is
\(\binom t\ell\,\ell!\,r_\ell(B)/(n)_\ell^2\).

For files with \(|B_j|\le k\), take \(\ell=\lceil 4e\max(\sqrt n,k/n)\rceil\). If \(\ell\le n/2\) the high-hit probability is at most \(2^{-\ell}\) per fixed file. Take the union across the polynomial list **before conditioning on success**. The probability of a successful small file is bounded by this union plus the first theorem bound at \(\ell\). Since \(\ell=\Theta(\max(\sqrt n,k/n))\), both terms give the second exponent. If \(\ell>n/2\) for large \(n\), \(k=\Omega(n^2)\) and the displayed bound is trivial. Taking \(d\) and \(k\) equal to small enough constants times \(n/\log n\) and \(n^2/\log n\), respectively, proves the stated simultaneous typical conclusion.

The finite audit checks the rook numbers by a row-placement recurrence against all full permutations on sides through six. It disintegrates every sampled model by full permutation and independently by the complement chart, including two destructive boards whose union is the entire square. Among 49,482 file-dependent chart atoms, replacing a selected file by the union gave 21,474 different answers. It also checks 11,646 factorial-moment identities, 74,708 finite avoidance inequalities and 1,653 exponent-scale comparisons. The scale check uses a trial constant for the algebra, without assigning a numerical value to Rao's unspecified absolute constant. [Exact chart and rook checker](../experiments/check_zero_hit_charts_for_successful_matching_proof_files.py)

## Literal opponents, a surviving copy, and two kinds of fallback

The stock forward checker first tests RUP, then the written pivot. Its default warning mode also tries the other literals when that pivot fails (subject to its earlier checks). The designated-pivot theorem above permits the first fallback. A stock acceptance that depended on an alternate pivot has different premises. [Pinned checker source, lines 650–694](https://github.com/marijnheule/drat-trim/blob/2e3b2dc0ecf938addbd779d42877b6ed69d9a985/drat-trim.c#L650-L694)

On the original eight-vertex files the tested product has name 978, and its opponent is \((-283690,283691,283692)\). Add a reordered identical copy of this opposed private row. One textual deletion then leaves the proposed positive unit unprovable. A second deletion admits a genuine RAT proof on the denied spelling. The same step still fails RUP. On both initial signs, after deleting the two possible raw switch spellings (one is absent), erasing the last opponent permits that positive unit. Restoring the original row on pivot \(-283690\) first is admissible, as shown by completing that prefix with a separate passing suffix. With the restored row present the positive unit fails at the named candidate. Two repaired assignments each satisfy all 728,336 original clauses. These tests count identical spellings as a multiset.

Two additional complete proof files have complementary charged sets of sizes three and six on the same nine physical cross cells. Each uses its own initially protected, denied-only unit and a fresh opponent to prevent a vacuous product pivot. At its charged cells it derives the pad units, deletes the original opponent, and lists the corresponding positive private pivot in a redundant clause. The checker reads the full files to recover their charged sets. Among the six minimal permutations, the first file succeeds alone on two, the second alone on two, and neither succeeds on two. Their union of charged cells is all nine.

A separate two-product control deletes the body rows involving products 978 and 3246 and deletes their two enabled switch spellings, keeping all seven private pad rows in each packet. It proposes the same binary clause on both products, once in each literal order. On the four combinations of received signs, stock \(-f\ -I\) succeeds on the written pivot four times, succeeds only after the other pivot twice, and rejects twice. RUP-only rejects all eight. The written pivot can fail on a remaining denied switch while the other product is pure. Four complete repaired words satisfy 2,913,344 original numbered clauses in total. The unchanged parent example with the extra opponent omitted separately verifies RUP versus vacuous RAT on the same written pivot. [Original DIMACS, complete files and mode controls](../experiments/check_the_last_opposing_row_in_fixed_numbered_rat_files.py)

## Charging a bounded number of alternate pivot choices

A bare file with unrestricted per-line pivot choices need not have a union-closed projected validity test. On two optional negative units, the clause containing both positive literals has a pure pivot precisely when at least one unit is absent. Under both units it also fails RUP. The two accepted singleton subinputs therefore have a rejected union. The support-fixpoint proof for one designated pivot does not supply a compiler for this joint condition.

There is a quantitative transfer for a bounded number of changes. Suppose a successful traversal has at most \(b\) additions on which it relies on a different pivot from the one written. Encode the positions of these additions and their chosen literal occurrences. From a raw list of total polynomial literal size \(L\), at most \((L+1)^b\) expansions per file are needed, using padded lists of occurrence indices. Each expansion is a fixed designated-pivot file with the original clause spellings and deletions. An RUP success needs no change. For the chosen traversal count its charged cells according to the resulting designated pivots. Every such charge requires a real initial private opponent to have been erased, regardless of which of its copies was deleted first.

For these expansions the preceding chart acceptance and rook union bounds acquire only a factor bounded by \((L+1)^{O(b)}\). In particular for \(b+1\le c_{A,D}\sqrt n/\log n\), outside an \(n^{-A}\) fraction, every successful traversal at budget \(b\) has \(\Omega_{A,D}(n/((b+1)\log n))\) charged permutation positions and \(\Omega_{A,D}(n^2/((b+1)\log n))\) charged physical cells. Take a smaller \(c_{A,D}\) if needed to absorb the saturated \(\sqrt n\) exponent. Equivalently, a typical success preserving all the counted original opponents needs \(\Omega_D(\sqrt n/\log n)\) alternate choices on that traversal. This covers a successfully checked standard DRAT addition sequence with its actual choices. It gives no deletion lower at an unrestricted alternate-pivot budget and no lower for arbitrary graph-dependent files.

The proofs and original checker controls are signed at 20e897e1 and 3094c98e. The pinned stock source revision is 2e3b2dc0ecf938addbd779d42877b6ed69d9a985. The two independent suites check 57 stock decisions and six complete positive assignments over 4,370,016 original clauses. Proposed catalogue family in proof complexity: private-row deletions and pivot choices in fixed proof files on matching permissions.
