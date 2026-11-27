# Feedback after a failed ternary clause

Consider ordinary raw 3SAT measurements at the endpoint tilt. They ask whether the three measured word bits equal the clause's unique forbidden row. Retain both outcomes. A pass leaves the state in its passing subspace. After a failure, allow a correction on the three tested bits. The following complete exact-SAT image makes symmetric corrections exponentially ineffective, even with adaptive access to the whole input. On the same added clauses a small change in the repair probabilities gives a polynomial hitting time. The obstruction concerns returning a genuinely satisfying word.

Schöning's local-search algorithm flips a uniform bit of a false clause. Wei and Selman proved exponential expected time for the classical walk on a related ternary implication chain. Here the estimate controls polynomial-time success on a padded complete image for adaptive scheduling and correlated quantum repairs, with explicit allowances for finite tilt. [Schöning, FOCS 1999](https://www.eecs.harvard.edu/~michaelm/CS223/schoning99.pdf) · [Wei and Selman, Theorem 2, CP 2002](https://www.cs.cornell.edu/selman/papers/pdf/02.cp.randomwalk.pdf)

## A bounded-occurrence extension and its conserved quantity

Build a chain of two bits per level, denoted by \(a_i,b_i\) for \(0\le i\le L\). Use seven proper ternaries on \(a_0,b_0,z\) to pin this triple to zero. For each \(i\ge1\) and \(u\in\{a_i,b_i\}\), add
\[
                    \neg u\ \lor\ a_{i-1}\ \lor\ b_{i-1}.
\]
The chain has the unique solution zero by induction. Each new variable occurs at most nine times. Independently complementing arbitrary sites, with corresponding changes to the printed clauses, gives the same result around any signed solution. Attach \(B\) disjoint chains to an arbitrary original formula. Every original solution has exactly one extension; an unsatisfiable input remains unsatisfiable. For old input length \(n\), take \(L=\lceil\log_2(n+2)\log_2(2+\log_2(n+2))\rceil\) and \(B=\lceil n/L\rceil\). The extension uses \(O(n)\) new variables and clauses, and preserves any fixed occurrence bound up to the new constant. It preserves exact SAT and isolation. Words merely failing a small fraction of clauses need not solve the chains.

Fix \(r>1\). For one chain let \(S=\sum_{i=0}^{L}r^i([a_i=0]+[b_i=0])\), with maximum \(Z=2\sum_{i=0}^{L}r^i\). Regard both \(S\) and the word predicates as diagonal observables in the measured Walsh basis. At a false internal clause the head is one and its two predecessors are zero. Let \(p_h,p_a,p_b\) be the three probabilities that the corrected bit differs from that forbidden row. If
\[
                            r p_h\ \le\ p_a+p_b,                         \tag{1}
\]
the conditional expected change in \(S\) is \(r^{i-1}(r p_h-p_a-p_b)\le0\). This holds for correlated changes and coherent superpositions of local corrections. Indeed the rank-one local failure leaves the tested bits in their specified product word, tensor the remaining conditional state. Any channel confined to the three tested bits with these output marginals gives the same change. A bottom correction increases \(S\) by at most two. The inequalities are required for each internal repair chosen from the recorded history. The scheduler may inspect the input and previously measured words to choose the test. More generally arbitrary nondemolition word observations used for scheduling preserve the expectation of every diagonal potential when summed over their outcomes. Old-clause operations may be arbitrary on the old register alone.

Take a cap of \(T\) elementary tests, counting retries and filling unused time after a stop with identity steps. After \(s\) tests form the diagonal observable
\[
           F_s=\prod_{b=1}^B \frac{S_b+2(T-s)}{Z} .
\]
For each admissible next action the expected \(F_{s+1}\) is at most the incoming expectation of \(F_s\). Only one chain can change. On that chain the conditional drift is at most two, and all untouched positive factors decrease with \(s\). This is an operator inequality even for entangled inputs: on a failed word the three-site weight has just the computed scalar expectation, the diagonal potential commutes with the projective test, and the factors on other chains act on untouched sites. Conditioning on the classical history and summing proves the same bound for an adaptive protocol. A simultaneous set of disjoint repairs can instead be charged one test per repair.

A final observed solution has \(F_T=1\), and all other words have nonnegative \(F_T\). From the standard all-zero computational state, the initial word diagonal is uniform and independent over the chains, so
\[
    \Pr[\text{return an exact satisfying word by }T]
          \ \le\ \left(\tfrac12+2T/Z\right)^B .
\]
An initial law with other word probabilities is charged its actual expectation of \(F_0\). At every fixed \(r>1\), \(Z=n^{\omega(1)}\), so every polynomial cap has success \(\exp[-\Omega(n/(\log n\log\log n))]\) on **every YES** of this specified reduction. Polynomial independent restarts retain that bound. This includes uniform single-site flips, independently resampling all three bits fairly, and coherent local resets with equal bit-flip marginals, all with \(r=2\). It allows a choice among all currently false clauses with complete knowledge of the assignment. Operations changing unrelated chain bits or changing the word on a passed clause fall outside the proof.

### Beating the inherited rejection threshold

Start from a bounded-occurrence gap source with \(m\) old clauses and NO minimum at least \(\gamma m\), \(0<\gamma\le1\). Attach \(B=\lceil4m\rceil\) chains and choose the preceding height with \(n=m\), using compact old variable names. Let \(I_b\) indicate that every printed chain clause in block \(b\) passes the final word. For *any* specified subset \(J\), the proof using only its factors gives \(\mathbb E\prod_{b\in J}I_b\le p^{|J|}\), where \(p=1/2+2T/Z\). Selection of tests may still depend on all blocks. Expanding \(\prod_b[1+(e^\theta-1)I_b]\) at \(\theta>0\) therefore gives exactly the independent Bernoulli upper moment bound \((1-p+pe^\theta)^B\). For \(p<q<1\) this implies
\[
                 \Pr\!\left[\sum_b I_b\ge q B\right]
                   \le \exp[-B D_{\rm KL}(\operatorname{Bern}(q)\Vert\operatorname{Bern}(p))].
\]
Every unfinished block contributes at least one raw failure. A word with total padded loss below \(\gamma m\) must thus finish at least \(3B/4\) blocks. On every YES its probability is \(\exp[-\Omega(m)]\) for polynomially many tests. The exact extension and its NO absolute budget are unchanged by this larger number of independent chains. The new input has \(O(m\log m\log\log m)\) clauses, so that inherited gap fraction is \(\Omega(1/(\log m\log\log m))\). The scored quantity here is the total printed loss; projecting away the chain bits changes the observable. For the finite tilts below each nonempty subset estimate acquires the same prefactor \(e^{C_a A}\), with \(p\) replaced by \((1/2+a+2T/Z)/(1+a)\). The moment bound pays that prefactor only once. Taking \(a=1/4\) and \(A=o(B)\) preserves the exponential conclusion.

## A sharp change for single-site repairs

When exactly one of the three bits is flipped, condition (1) holds with fixed \(r>1\) whenever the probability of choosing the head is at most a fixed \(q<1/2\): take \(1<r\le(1-q)/q\) for \(q>0\). Conversely, choose the head with probability \(1/2\) and split the other half among its predecessors. Correct a failed bottom pin by flipping any of its wrong bits. On this chain family every failed repair now decreases Hamming distance \(D\) to the true signed word with probability at least \(1/2\), regardless of the selected false clause. If there are \(k\) sites, the potential \(D(2k-D)\) has expected increment at most \(-1\) at each unsuccessful word, because the increment of \(D\) is \(\pm1\) and has nonpositive mean. Stopping at verification gives expected at most \(k^2\) repairs by truncation. The same argument at any fixed inward probability \(1/2+c\) gives at most \(k/(2c)\) repairs. At the endpoint a full scan finds a false row or verifies all rows. With randomized word flips the record and final word law agree exactly with this classical walk from every input word diagonal. This upper bound solves the added chains; original constraints would need their own repair guarantee.

For arbitrary proper ternaries there is a deterministic consequence at a lower threshold. Suppose printed per-clause single-bit probabilities \(p_{e,i}\) admit some satisfying word \(w\) for which the sum of the probabilities on literals true at \(w\) exceeds \(1/3\) on **each** clause. Delete a minimum-probability literal of each clause, breaking ties arbitrarily. Its probability is at most \(1/3\), so the two retained literals cannot both be false at \(w\). Solve the resulting 2SAT instance; every solution is an original word. Only the deleted-literal indices are needed. A deterministic polynomial-time constructor of these indices with this static guarantee on all YES instances would give \(\mathrm P=\mathrm{NP}\), without any time analysis of the walk. With a non-strict lower bound of \(1/3\), uniform probabilities satisfy the condition on arbitrary SAT and deleting a tied literal can destroy feasibility. Conversely a known witness supplies probabilities \((1/2,1/4,1/4)\) in some order on every clause by designating a true literal. This distinguishes the cost of choosing a successful global orientation from the runtime of feedback given that orientation.

## Perturbing the tilt

The exponential obstruction tolerates a total amount of motion away from the endpoint. For a three-site raw detector at tilt \(t\), write \(d(t)\) for the operator-norm distance of its projector from its endpoint projector. Explicitly \(d(t)^2=1-[(1+t)^2/(2(1+t^2))]^3\), so \(d(t)\le\sqrt{3/2}(1-t)\). On a failed row allow the same local correction channel as in the endpoint comparison, chosen from the history. Its action on the endpoint failing word must satisfy (1); its other matrix elements can be arbitrary. Continue to require ordinary projection on pass. Fix \(a>0\) and replace each factor of \(F_s\) by
\[
          f_b(s)=\frac{S_b/Z+a+2(T-s)/Z}{1+a}.
\]
This leaves \(F_T=1\) on true words and bounds each factor below by \(a/(1+a)\). For large inputs, \(2T/Z\le1\), giving a constant upper bound on the factor as well.

If \(P\) is the local failing projector, the unconditional adjoint on an observable is \(X\mapsto (I-P)X(I-P)+P\mathcal R^*(X)P\). Changing \(P\) by norm \(d\) changes this adjoint on the active chain factor by at most \(4d\|f_b(s+1)\|\), by telescoping its two summands and contractivity of the unital adjoint. All other factors separate. The positive lower bound on \(f_b(s)\) absorbs this additive local error, giving the endpoint one-step inequality with an extra multiplier \(1+C_a d\). Consequently, for any history-uniform cap \(A\ge\sum_j d(t_j)\) on chain tests,
\[
 \Pr[\text{verified success}]\ \le\
          e^{C_a A}\left(\frac{1/2+a+2T/Z}{1+a}\right)^B .
\]
For adaptive costs divide the stepwise potential by the product of multipliers spent so far and use the pathwise cap at the end. Early halts, mixed inputs with the specified initial word diagonal, arbitrary coherent three-site corrections obeying the endpoint marginal condition, and intermediate recorded outcomes are covered. In particular \(A=o(B)\) leaves exponential failure.

For word-dephased runs the same conclusion uses \(A=\sum_j d(t_j)^2\) if each failed repair is a mixture of word permutations or resets its support to a prescribed state independent of the incoming detector. Start by dephasing the measured word basis, and dephase the tested sites after every repair or pass. Given an entering point word, if its ideal outcome is pass then the actual failure probability and the off-word mass in the passing branch are each at most \(d^2\). For the ideal failed word \(f\), the wrong outcome has probability at most \(d^2\); conditional on actual failure, its normalized detector has at most \(d^2\) mass away from \(f\). A word permutation preserves this coupling error, and a reset discards it. Thus the one-step classical law of the outcome and word differs from the endpoint law in total variation by at most \(2d^2\). The same bounded positive factor absorbs the error as above. This includes polynomially many recorded failures and a logarithmic total squared tilt deficit. Neither tilt estimate treats an unconstrained coherent excursion followed by a global repair. [Endpoint projector distances](tilted-tangent-transport.md) · [Exact feedback controls](../experiments/nonlinear_clause_feedback.py)
