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
