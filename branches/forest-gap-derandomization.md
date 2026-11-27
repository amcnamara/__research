# Deterministic gap search from a forest proposal's lower tail

Consider the native verifier after witness-preserving substitutions. Give each original test \(e\) a nonnegative rational weight \(w_e\), put \(W=\sum_e w_e>0\), and let \(V\) be the weighted number of original tests rejected by the lifted word. Every NO has \(V\ge\gamma W\) on every word. Suppose a uniformly constructed forest distribution on a fixed alphabet of size \(q\) has
\[
       Q\{V\le(\gamma-\varepsilon)W\}\ge p
\]
on every YES, for fixed \(\varepsilon>0\) and known inverse-polynomial \(p\). Its vertex or transition tables are explicit polynomial-bit rational probabilities. Different components are independent. Verifier tests need only read a fixed number \(h\) of proposal vertices each. Their endpoints may be far apart or belong to different components. Lift and reconstruction must be defined on supported sampled words and the actual verifier must score their decoded outputs. Then there is a **deterministic polynomial-time algorithm for the same gap decision**. Applied on every YES of a SAT gap reduction, this would give \(\mathrm P=\mathrm{NP}\) unconditionally.

The proposal may depend on all the clauses. The algorithm allows deterministic transitions, arbitrarily long correlation paths, zero-probability assignments and unbounded degree of the proposal tree. It can also try a polynomial list of deterministically constructed proposals if one meets the tail guarantee on each YES. Random construction of a good proposal requires its own derandomization. A guarantee that reaches the NO threshold with only one test of slack need not satisfy the fixed-\(\varepsilon\) hypothesis. [Native verifier and substitution](soft-clause-sampling.md#propagating-labels-through-one-way-constraints) · [Independent-label baseline](balanced-projection-residual.md#independent-clause-labels-and-a-direct-search-criterion)

## Separating the proposal while charging the original tests

For each proposal vertex \(v\) set \(\ell_v=\sum_{e:\,v\in{\rm scope}(e)}w_e\), charging each distinct queried vertex once per test. Thus the total load is at most \(hW\). Scores that are constant under the substitution are kept in \(V\). For integer \(k\ge1\) construct a set \(S\) of fewer than or equal to \(hk\) vertices such that each component of the forest outside \(S\) carries at most \(W/k\) load. Process each rooted tree from the leaves. Aggregate the vertex's load with the uncut amounts returned by its children. If that sum exceeds \(W/k\), put the vertex in \(S\) and return zero. Otherwise return the sum. Every selection charges more than \(W/k\) of previously uncharged load. Each surviving component is the residual subtree returned at its highest vertex.

Enumerate all \(q^{|S|}\) labelings \(s\) and skip those of probability zero. Under \(Q(\cdot\mid s)\) the remaining components are independent. This follows by restricting the tree factors, even when some are deterministic. Replacing the entire word of a component \(C\) can change \(V\) by at most \(L_C=\sum_{v\in C}\ell_v\), including tests that use several components. Hence \(\sum_C L_C^2\le hW^2/k\). Bounded differences for independent component words gives, for \(t>0\),
\[
  Q\{V\le \mathbb E_Q[V\mid s]-tW\mid s\}
              \le \exp(-2kt^2/h).
\]
When the total squared load is zero, the conditional score is constant. Some positive-mass \(s\) retains lower-tail probability at least \(p\). Thus its conditional mean is at most
\[
         W\left(\gamma-\varepsilon+
                  \sqrt{\frac{h\log(1/p)}{2k}}\right).
\]
Taking \(k>h\log(1/p)/(2\varepsilon^2)\) makes this strictly below the NO threshold. This use of concentration is on the *proposal* separator. It imposes no separator or threshold-rank condition on the verifier graph. [McDiarmid's bounded-differences inequality](https://www.math.cmu.edu/~ctsourak/T797003/Readings/concentration/mcdiamird-conc-survey.pdf) · [Comparison with rounding from an SDP on a low-threshold-rank constraint graph](https://arxiv.org/abs/1104.4680)

Compute each conditional mean by summing the test scores against their conditional marginals. These can be computed with evidence by sum-product on the forest, enumerating at most \(q^h\) tuples per original test. If two ports read one variable, only tuples assigning it the same value at both ports are possible. Compute numerator and evidence probability separately and divide only for positive evidence. Products have a common denominator dividing the product of the denominators of the explicit table entries, since each joint word uses each factor once. The bit lengths of all sums are polynomial. Choose the separator labeling with least conditional mean, then successively fix each remaining vertex to a positive-probability value minimizing the updated conditional mean. The final score is at most the chosen mean. Evaluate the verifier on the reconstructed word. NO inputs can never pass. [Exact tree marginal inference](https://doi.org/10.1109/18.910572)

More generally, in time \(q^{O(h^2\log(1/p)/\varepsilon^2)}\operatorname{poly}(|I|,q^h)\) this method finds a word with score below \(\gamma W\) whenever the stated tail occurs. Conversely, if the procedure at a fixed \(k\) returns a word of score at least \(\gamma W\), all its separator conditional means were at least that value and \(Q\{V\le(\gamma-\varepsilon)W\}\le e^{-2k\varepsilon^2/h}\). This gives a numerical upper bound on the candidate's success on the individual input even when satisfiability is unknown.

## Dependent proposals and boundary information

The argument works with a supplied tree decomposition of a more general proposal. Give each verifier output a home bag from which it can be evaluated. Charge a test's weight to each of its at most \(h\) home bags. Remove the selected bags and enumerate the joint assignments of their variables, checking consistency on overlaps. After pinning, remaining variables occur in a single surviving component by the running intersection property. Each tested home bag therefore either has its output fixed or uses unfixed variables in only one component. With maximum bag size \(b\) the separator enumeration costs \(q^{bhk}\). Exact evidence and constant-arity test expectations take polynomial time at fixed \(b,h,q\), by enumerating joint home-bag tuples where needed. The result includes hidden-state trees and bounds on the proposal width independent of the native verifier's width.

There is a useful entropy form. Let \(P\) be any comparison law on the same words supported by \(Q\), and use the same separator. Write
\[
    d_S=\sum_s P(s)\,D_{\rm KL}\big(P(\cdot\mid s)\,\|\,Q(\cdot\mid s)\big).
\]
The word found by the deterministic algorithm has score bounded by
\[
             \mathbb E_P V+W\sqrt{\frac{h\,d_S}{2k}} .
\]
To prove this, under \(Q(\cdot\mid s)\) the exponential-moment form of bounded differences gives \(\log\mathbb E e^{u(\mathbb E_Q[V\mid s]-V)}\le u^2\sum_C L_C^2/8\). Apply Jensen to the log likelihood ratio under \(P(\cdot\mid s)\), giving \(u(\mathbb E_Q[V\mid s]-\mathbb E_P[V\mid s])\le D_{\rm KL}(P_s\|Q_s)+u^2\sum_C L_C^2/8\). Minimize over \(u>0\), average over \(P(s)\) and use concavity of the square root. The minimum conditional mean over the enumerated labels is no greater than this average. This charges no divergence for the separator marginal itself. The algorithm can enumerate a separator value whose probability under \(Q\) is exponentially small.

For example, choose \(P(x)\propto a^{V(x)}\) on the balanced unit-weight Boolean gap source for a fixed \(0<a<1\). If the source has a witness then its normalizer is at least one. Consequently \(\mathbb E_P V\le n\log2/\log(1/a)\) by the Shannon entropy identity. The compiler can make this less than half the NO budget. For that source, a conditional divergence \(O(\log |I|)\) at a suitably chosen \(k=O(\log |I|)\), with constants giving the displayed slack, would suffice for deterministic search. An ordinary polynomial relative second moment of \(P\) against \(Q\) implies \(D_{\rm KL}(P\|Q)=O(\log |I|)\) by Jensen and upper-bounds the conditional divergence through the entropy chain rule. This sharpens the randomized implication when a deterministically constructible low-width proposal is available. [Balanced low-temperature source law](gate-packet-spin-proposals.md#removing-the-trailing-literal-bias-from-an-arbitrary-formula)

## Test on the balanced projection verifier

In the ten-symbol verifier, each clause sends three suggested bits, and choosing each Boolean variable's majority minimizes its incidence loss with those symbols fixed. That score is a sum of one bounded function per variable of its incident clause labels. Its arity and its range are constant by the occurrence bound. One can instead retain the individual incidence tests, computing their Boolean response from that same bounded neighborhood. Each original test then has weight one and uses a bounded number of proposal outputs. Thus the theorem applies directly to correlated clause-label proposals on arbitrary forests, including after this deterministic majority response. The threshold is \(\gamma m\) for \(3m\) original tests, so a slack of \(\varepsilon m\) gives normalized slack \(\varepsilon/3\).

On this very verifier, the canonical uniform tables glued along any forest have exponentially small success probability even after the optimal Boolean response. The clause-conditioned seed calculation is in the companion proof. A different native example makes the loss distribution exactly binomial on every forest and exposes two latent coordinates that can be reconstructed from the local relations. Together these distinguish a poor choice of local tables from the class of all clause-dependent forest proposals. A uniformly successful forest with constant slack, if found, supplies a deterministic SAT algorithm through the separator argument above. [Same-verifier obstruction](balanced-forest-rounding.md) · [Coordinate-splitting example](native-forest-proposal-obstruction.md)

The checker exhausts 7,857 weighted separator cases, tests evidence with deterministic transitions and includes 224 repeated-port and unary comparisons. In a correlated binary star with 64 paired tests, the unconditional expected cost is \(56.75\) against a threshold of \(32\). There is still probability greater than \(1/16\) of cost at most \(16\), and conditioning on the hidden root yields a deterministically recovered zero-loss word. [Exact controls](../experiments/forest_gap_derandomization.py)
