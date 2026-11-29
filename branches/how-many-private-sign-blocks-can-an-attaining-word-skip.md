# How many private sign blocks can an attaining word skip?

Fix one legal signed robust reprint with \(s\) raw parity rows. All row scopes, their order within this received input, and the literal signs at shared sites are public. Each query reveals the private signs in one of its \(4s\) ordinary-clause blocks. Private variable complements are arbitrary and independent between blocks. The algorithm receives an old assignment \(x\) and may query adaptively. Its task is to return a complete word that decodes to \(x\) by the signed anonymous decoder and attains \(h=4G+2V(x)\) microscopic failures. It may prescribe either anchor bit. If \(x\) is optimal, one may instead ask for **any** full optimum, with arbitrary decoded word and anchor. The following exact one-shot minimax probability applies to both tasks. [Decoder, section and information models](attaining-and-rounding-words-in-the-received-robust-names.md)

Let \(u\) blocks remain unread. Form the multiset below. The column for the chosen printer gives the values \(p_j\). Sort its \(4s\) entries decreasingly as \(p_{(1)},\ldots,p_{(4s)}\). Then
\[
 \sup_{\rm algorithms}\inf_{\rm private\ signings}
       \Pr(\text{attain})=\prod_{i=1}^u p_{(i)}.
\]

| True literals \(j\) in the ordinary clause | Multiplicity at \(h\) wrong raw rows | Bare \(p_j\) | Decorated \(p_j\) |
|---|---:|---:|---:|
| 0 | \(h\) | \(162/1024\) | \(270/8192\) |
| 1 | \(3(s-h)\) | \(36/1024\) | \(72/8192\) |
| 2 | \(3h\) | \(96/1024\) | \(192/8192\) |
| 3 | \(s-h\) | \(208/1024\) | \(512/8192\) |

In particular for \(u\le s-h\) the exact probabilities are \((13/64)^u\) and \((1/16)^u\). For growing input size \(N=4as\) at either block length \(a=19,25\), inverse-polynomial worst-case success is possible exactly when \(u=O(\log N)\). Constant success requires \(u=O(1)\). The constructor can use the signs in every queried block without access to any private occurrence sign elsewhere.

## Proof

For a fixed raw word, the number of true literals in an ordinary clause is its Hamming distance from the clause's forbidden corner. A correct parity row has three forbidden corners at distance one and one at distance three. A wrong row has the identical corner and three at distance two. Summing this inventory gives the displayed multiplicities for every raw word with \(H=h\), including words with damaged synchronization hubs. No source or wire coordinate at the optimum can change this inventory.

On a single true-count-\(j\) block, let \(L\) be its microscopic failure count with shared values and anchor fixed. Its minimum is \({\bf1}_{j=0}\). The fraction of private words attaining this minimum is \(p_j\). It is invariant under variable complements, all input reorderings and either value of the anchor. The integers in the table follow by taking \(2[t^{{\bf1}_{j=0}}]H_j(t)\) in the original block polynomial and dividing by \(2^{10}\) or \(2^{13}\). They can also be obtained directly by testing every private filling against the nineteen or twenty-five literal clauses. For example, in the bare all-true case the three local difference polynomials at \(t=0\) are each \((4,2)\). The three patterns of weight one and the one pattern of weight three give \(2(3\cdot4^2\cdot2+2^3)=208\). [Actual partition polynomials](the-full-five-row-partition-and-its-quartic-parity-bound.md) · [Literal test](../experiments/check_private_block_queries_for_robust_words.py)

For achievability compute the anonymous raw section of \(x\) using the shared literal signs. This has \(H=h\), and the public forbidden corners give all its \(j\)'s. Leave the \(u\) blocks of largest \(p_j\) unread. Query the other blocks and fill them to their minima under that raw word and anchor. In each unread block draw independent fair private bits. The decoder depends only on the raw word, so it always returns \(x\). The required full loss occurs precisely when the unread blocks all reach their respective minima. This gives the displayed product for every signing. All steps have polynomial bit cost. In the executable, each callback receives the indices of one queried block and returns one three-bit sign mask per row in its received literal order. Erased private signs may all be written positive in the public input. [Executable constructor and exact rational price](../experiments/word_maps_for_anonymous_robust_reprints.py)

For optimality, fix the complete pre-switch print and reveal it to the algorithm. Independently apply a uniformly random bit complement to every private variable, propagating its sign to all its occurrences in that block. Condition on the algorithm's random tape and entire observation transcript. Every unqueried block retains its independent uniform private complements. A proposed full word is now fixed. The two inequalities \(4G+2V(D(w))\le H(w_{\rm raw})\le F(w)\) force \(H=h\) and attainment of every block minimum whenever the proposed word succeeds. For the alternative task with \(x\) optimal, \(H\ge4G+2\min V=h\) forces the same conclusion for every possible raw output. At its fixed boundary, the proposed private word is translated uniformly over all local assignments by the unobserved complements. Its conditional success on the unread blocks is the product of their \(p_j\)'s. Any set of at least \(u\) such blocks has product at most the top-\(u\) product in the table. Averaging over transcripts and then choosing a signing proves the minimax upper bound, even when the algorithm chooses the raw word after its last query.

A polynomial list chosen from the same transcript multiplies the upper bound by at most its size. One can also allow informed edits after selecting an output. In each unread private block consider the second-junction row on its previous target, negated new target and right endpoint, and the third-junction row on the negated same target, its next target and its right endpoint. They contain five private variables and use the shared target with the same sign. On a fixed proposal both rows fail with probability \(1/32\) under the independent switches. This event forces at least one microscopic failure above the block minimum for **every** raw word and anchor. A bit edit can clear this event in at most one unread block. Given an optimal \(x\), for \(T\) proposed words, \(e\) informed edits and allowed excess \(\ell\) above the optimum, success is therefore at most
\[
  T\Pr\{\mathrm{Bin}(u,1/32)\le e+\ell\}.
\]
The same conclusion follows for a prescribed \(x\) if its final decoded value is required to equal \(x\). This uses the excess over the *final* raw loss and the pointwise rounding inequality. The modified witness must still pass the original verifier.

## Reproduction

~~~sh
python3.13 -B experiments/check_private_block_queries_for_robust_words.py
python3.13 -B experiments/check_word_maps_for_anonymous_robust_reprints.py --full-no
~~~

The first checker enumerates 147,456 literal private completions and all 34,368 possible unread subsets on the small parity inventories. It then erases every private sign in actual shuffled prints of both kinds, queries the original row signs only in the selected blocks and decodes the complete returned words. The two-row control in the second checker verifies all 2,048 word/sign comparisons on the five shared private variables. These are classical signed-access results. The unrestricted old assignment constructor and the project-level conditional implication remain open.
