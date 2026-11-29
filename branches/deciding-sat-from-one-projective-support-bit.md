# Deciding SAT from one projective support bit per sample

Let \(p\) be the least prime at least \(32N^{1/3}\). Give every named bit \(i\) an independent uniform direction \(u_i\) from the \(K=p+1\) points \((1,t)\), \(t\in\mathbb F_p\), and \((0,1)\). For a received signed formula \(F\), the requested bit is
\[
 b_F(u)={\bf1}\!\left[\sum_{x:F(x)}\prod_{i=1}^N u_i(x_i)\ne0
                 \text{ in }\mathbb F_p\right].
\]
Suppose an evaluator reports this bit correctly with probability at least \(2/3\) **on each connected proper 3-CNF of maximum occurrence eight**, averaged over the activities and its private randomness. Then 65 independent calls suffice to decide arbitrary SAT with bounded error in polynomial time. The result holds for a classical or quantum evaluator. On the subfamily printed in the proof, the existence of a uniform efficient evaluator is equivalent to SAT in BPP or BQP, respectively. An efficient evaluator remains an additional hypothesis for the project's conditional objective.

## A connected mask with two possible words

Write \(\theta=p/K\). Suppose all satisfying words of an encoding project onto at most \(T\) distinct words on a specified set of \(m\) names. For each projected word the probability its activity monomial survives is \(\theta^m\). A nonzero full score requires at least one such survivor, even with arbitrarily many completions and cancellations. Hence
\[
                         \Pr(b_F=1)\le T\theta^m .
\]
For bounded \(T\) and \(N=o(m^3)\), Bertrand's postulate gives \(K=O(N^{1/3})=o(m)\), so support tends to zero. A one-bit predictor can return zero on both this family and empty controls within its error allowance. This prices encodings with a bounded number of projected words, including an isolated witness under one common complementary mask.

For exact controls take \(m\ge5\) sites ordered in a cycle. Each edge \(i\to j=i+1\) contributes \((\neg x_i\lor x_j\lor x_{i+2})\) and \((\neg x_i\lor x_j\lor\neg x_{i+2})\), with indices modulo \(m\). Together the rows enforce a directed implication, so all bits agree. On the same additional triple \((a,b,c)=(x_1,x_3,x_5)\), use two mixed-sign rows that accept both constants. Changing one to all-positive selects just the all-one word. Changing the other to all-negative gives an empty control. The three prints are connected, have identical named scopes and maximum occurrence eight. Complementing any chosen subset of variables in all three prints masks a prescribed bit pattern.

With two complementary words, each product survives with probability \(\theta^m\). Both survive with probability \(((p-1)/K)^m\). Given both survive, the ratio of the products is uniform in \(\mathbb F_p^*\) because each coordinate ratio is independently uniform there. Exactly one ratio cancels the sum. The three support probabilities are therefore
\[
 2\theta^m-\frac p{p-1}\left(\frac{p-1}{K}\right)^m,\qquad
 \theta^m,\qquad 0.
\]
At \(m=N=512\) the prescribed prime is \(257\). Even the two-word support is only \(0.25517\) to five decimal places.

## Cubic padding retains a constant decision gap

Start with the project's parsimonious conversion to a connected proper ternary core \(C\) on \(n\ge1\) names. Each clone, circuit gate, unused bit and fixed pad counts toward \(n\). The designated join variable has a spare occurrence. Append the consecutive not-all-equal path and three fixed-zero connector bits, choosing
\[
              N=(n+16)^3,\qquad d=N-n-3 .
\]
The path has \(d\) sites and two clauses per consecutive triple. One clause through a fixed-zero connector joins the core and the path and holds on every allowed word. The maximum occurrence is eight. The full score factors exactly as \(Z_C D\), where \(D\) includes the path and the three connector weights. The previously proved all-characteristic path estimate gives
\[
                   \Pr(D=0)\le16/K+130d/K^3 .
\]
Its depth-five rank certificate uses only unit pivots. It applies at the actual prime of this print. [Core and connected printer](typical-zero-scores-and-ternary-path-padding-for-three-cnf.md) · [All-characteristic padding estimate](integer-counts-from-prime-field-scores-at-the-cube-root.md)

On a satisfiable core, start from its nonzero Boolean truth tensor over \(\mathbb F_p\). At each contraction pick a remaining output coordinate whose pair of coefficients is nonzero. Exactly one projective direction kills that pair, so the tensor survives each step with conditional probability at least \(\theta\). Thus \(\Pr[Z_C\ne0]\ge\theta^n\ge1-n/K\), even for a unique witness. This is also the relative minimum distance obtained by taking the \(n\)-fold product of the length-\(K\), distance-\(p\) degree-one projective-line code. The case used here follows directly from the contraction argument. [Tochimani, Vaz Pinto and Villarreal, Theorems 2.1 and 3.1, v4, published in *Finite Fields and Their Applications* 39 (2016)](https://arxiv.org/abs/1501.01692v4) · [Earlier witness-tensor bound](field-size-for-product-queries-to-sat-witnesses.md)

Since \(K\ge32(n+16)\) and \(K^3\ge32^3N\), the chance of a zero on **any** satisfiable padded input is at most
\[
          (n+16)/K + 130d/K^3
          \ \le\ 1/32+130/32768=577/16384 .
\]
On every unsatisfiable print the true bit is zero for every activity. Even if the evaluator concentrates all its errors on the worst activities, its positive-answer probability is at least \(2/3-577/16384\) on YES and at most \(1/3\) on NO. This uses neither field-residue answers nor witness isolation. The same bounds hold if the evaluator's guarantee is restricted to the padded subfamily.

The prime is found by trial division starting at \(32(n+16)+1\), with a linear search range by Bertrand's postulate. To sample with a worst-case bit budget, use \(B=\lceil\log_2K\rceil+\lceil\log_2(1024N)\rceil\) fair bits per site, reduce their integer modulo \(K\), and index the projective points. Each marginal differs from uniform in total variation by at most \(K/2^B\). Coupling the \(N\) coordinates bounds the joint deviation by \(1/1024\). The YES positive probability remains greater than \(5/8\) and the NO probability stays below \(3/8\). Independent evaluator initializations and points give majority error at most \(\exp(-65/32)<1/3\) by Hoeffding. The explicit rows, activities and all 65 calls have polynomial bit cost. Ordinary SAT self-reduction with amplified decisions returns an old satisfying word which the original clauses verify. For a classical randomized evaluator this places SAT in RP. For a quantum evaluator it places SAT in BQP. The further external premise \(P=BQP\) would then give \(P=NP\). [Bit-only reduction](../experiments/sat_from_projective_support_bits.py)

Conversely, on the promised padded subfamily, a SAT decision procedure with error at most \(1/6\) can ignore the activities and report whether the received formula is satisfiable. Its bit error is at most \(1/6+577/16384<1/3\). This establishes the claimed equivalence on that subfamily, including consistently relabelled copies. The forward implication covers an evaluator for the entire input class. Whether SAT alone suffices to predict the bit on every other connected print is open.

The exhaustive checker scored 41,604 projective vectors on the actual two-word, one-word and empty mask prints, and compared 288 joined signed scores with independent path contraction. At \(N=9261,\ p=673\), activity-dependent corruption on exactly \(\lfloor K/3\rfloor\) first directions produced 21, 48 and 42 positive votes out of 65 on the empty, unique and two-word controls. The bounds above apply to every allowed error pattern. The next operation that would change the project conclusion is an efficient decision-bit algorithm on the padded image with a correctness guarantee for every received formula. [Reproducer](../experiments/check_sat_from_projective_support_bits.py)
