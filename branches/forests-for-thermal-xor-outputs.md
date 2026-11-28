# A hidden forest samples the thermal outputs at a square-root cut-rank deficit

On the connected XOR path let \(k+1\) vertex bits supply \(k\) differences, each written at 24 actual output sites by its own output-first four-clause packet. Set \(n=24k\). Take the full positive IS ring at any of its original fixed strengths and any legal layout. There is a polynomial mixture of symmetric binary terminal laws of visible/hidden cut rank exactly \(n-\lceil\sqrt{k}\rceil\), with unit visible activities and arbitrary joint hidden weights, giving a full proposal \(Q\) such that
\[
       1\ \le\ C(\pi,Q)=\sum_{e,w}\frac{\pi(e,w)^2}{Q(e,w)}
       \ \le\ D(\pi,Q)=\max_{e,w}\frac{\pi(e,w)}{Q(e,w)}
       \ =\ 1+o(1).
\]
Here \(w\) lists the actual outputs, \(e\) contains every other physical variable, and each component's **output marginal** is in the stipulated class. The construction gives a joint law on \((e,w)\) and both bounds concern that law. The degree of the mixture polynomial can be chosen to make the excess \(O(k^{-d})\) for any prescribed constant \(d>0\). On the uniform clean repeated words this same rank deficit forces superpolynomial cost for every polynomial mixture. [Connected instance and proposal definition](cut-rank-of-projected-terminal-laws.md) · [Clean rank threshold](near-full-rank-clean-xor-sampling.md)

## The physical exterior leaves independently noisy outputs

Fix every ternary spin, all original path vertices, every selector, gate and reward, and any remaining Boolean variables outside \(w\). With that exterior fixed, every body edge involving an output uses just that one output. In a four-clause packet each of the four first literals uses its private output. Only the four guard rows of each clause and its one variable pin can see that output. The tail clause sees the two parent vertices and the private gate. Spacers, probe and unary fields are constant at this exterior. Thus for explicitly computable positive local factors \(l_i\) and one exterior factor \(W_0\),
\[
 W(e,w)=W_0(e)\prod_{i=1}^n l_i(e,w_i),\qquad
 W_E(e)=\sum_w W(e,w)=W_0(e)\prod_i\bigl(l_i(e,0)+l_i(e,1)\bigr).
\]
For \(a\) private copies of each body clause, at most \(17a\) individual factors can change upon flipping an output. Their values belong to \(\{341,342\}\). Each conditional probability of either bit is therefore at least
\[
          \epsilon=\bigl[1+(342/341)^{17a}\bigr]^{-1}>0.
\]
This floor depends on the fixed compiler, independently of the path length, exterior and slot ordering. The pointwise product structure uses the ternary spins in the exterior. [Compiler factors](interior-selector-marginal.md) · [Single-output odds](sampler-counterexamples.md#connected-sat-counterexamples-for-clause-dependent-spin-samplers)

## A tree fiber with cut-rank deficit one

Partition the outputs into \(g\) groups of sizes \(L_j\in\{\lfloor n/g\rfloor,\lceil n/g\rceil\}\). In each group introduce one hidden binary site per edge of its complete graph. Use the symmetric binary matrix with visible/hidden block the vertex-edge incidence matrix \(B\) and with zero diagonal blocks. The columns span the even-parity subspace of the group, as the edges of a star already form a basis there. The full cut rank is \(\sum_j(L_j-1)=n-g\).

Choose any nonempty reserve set \(U\) in a group. Set the hidden ones to the edges of a fixed tree on \(U\), with no hidden ones elsewhere. For a visible selected set \(T\), the principal minor has cross block \(B[T,E_{\rm tree}]\) and two zero diagonal blocks. It is nonsingular exactly when that cross block is square and nonsingular. Rows outside \(U\) vanish. Within \(U\) the only row dependence is the sum of all rows, since a row relation takes equal values at both ends of every tree edge. Thus the allowed visible sets are exactly \(U\setminus\{i\}\) for \(i\in U\). Equal visible activities choose the missing vertex uniformly. For \(|U|=1\), the empty hidden selection emits the all-zero word. Independent groups use the block diagonal union of these matrices.

## Recovering a conditional product with positive mass on both bits

Fix a component translation and one physical exterior. In translated output coordinates let \(p_i\in[\epsilon,1-\epsilon]\) be the probability of a one. Put \(q=1-\epsilon\). Independently flag site \(i\) with probability \(p_i/q\). Giving each flagged site an independent Bernoulli(\(q\)) bit, with all other bits zero, would draw precisely the desired product \(P_e\) in these coordinates.

For a group with flagged set \(F\), draw \(s\sim\operatorname{Bin}(|F|,q)\). When \(s<|F|\), choose a uniformly random \((s+1)\)-subset \(U\) of \(F\) and use its hidden tree. Its output is a uniform \(s\)-subset of \(F\), exactly the conditional law of the desired occupied set at \(F,s\). When \(s=|F|\), use the empty hidden selection, emitting the all-zero group. Make these choices independently for all groups at the fixed exterior.

Given a desired product word \(y\), a zero site is still flagged with conditional probability
\[
        \gamma_i=\frac{p_i(1-q)}{q(1-p_i)}
             \ \ge\ \gamma=\left(\frac{\epsilon}{1-\epsilon}\right)^2>0.
\]
The flags are conditionally independent. A group succeeds when it has at least one flagged zero. Its successful subprobability at \(y\) equals
\[
       P_e(y)\left[1-\prod_{i:\,y_i=0}(1-\gamma_i)\right]
\]
with \(P_e\) restricted here to this group. The fallback adds \(\prod_i(1-(p_i/q)(1-q))\) at its all-zero word. These formulas give the entire normalized group density, even for an empty flag set or an all-one output. In particular a group with \(z\) desired zeros recovers at least \(1-(1-\gamma)^z\) of its target atom.

Hidden weights realize these choices by ordinary probability summation. At any chosen edge set the number of passing visible words is the product of the group fiber sizes. Give the hidden word its sampling probability divided by this multiplicity, including all random paths leading to it. Alternatively retain the exterior, flags, counts and reserve choices in hidden-only label bits. An identity matrix on these labels, with all couplings to the old matrix zero, admits every label assignment and adds zero visible/hidden cut rank. Encode each ternary exterior spin with two such bits and assign weight zero to the extra code. Give a consistent label and tree weight \(W_E(e)\) times its conditional selection probability divided by the fiber size. All terms can then be evaluated with polynomial bit complexity at fixed strengths, including the uniform-subset and binomial probabilities. The normalized exterior law in this joint construction is exactly \(\pi_E\).

## Translations cover every physical atom

Use \(R>g\) bitwise translations of the visible labels, with restrictions of any two translations at distance at least \(L_j/8\) in **every** group \(j\). Such translations exist constructively for \(L=\min L_j\ge2b\), \(b=\lceil16\log_2(2R)\rceil\). Greedily pack length-\(b\) binary words of mutual distance at least \(b/4\). One choice excludes at most \(2^{H_2(1/4)b}\) words, where \(H_2\) is binary entropy. Since \(1-H_2(1/4)>1/8\), there are at least \(R\) choices. Exhaustive search of these short words is polynomial in \(R\). In each group repeat each codeword and truncate at \(L_j\). The complete repetitions cover at least half the group, giving the required distance.

For a fixed physical word \(w\), at most one translation per group leaves fewer than \(L_j/16\) translated zeros. Otherwise two translations would both be closer than \(L_j/16\) to the complement of \(w\) on that group. At least \(R-g\) translations are good in every group at once. Give the components equal mixture weights. For every exterior and output their joint density satisfies
\[
      Q(e,w)\ \ge\
      (1-g/R)\bigl[1-\exp(-\gamma L/16)\bigr]^g\,\pi(e,w).       \tag{1}
\]
This pointwise inequality includes words on which a single component has zero mass. The product over groups is conditional on fixed \(e\). The same component matrices and translations apply to every exterior.

Take \(g=\lceil\sqrt{k}\rceil\), \(R=g\lceil k^{d+1}\rceil\) for any fixed \(d>0\). Then \(L=\Theta(\sqrt{k})\), and (1) proves the claimed bounds at the original strengths. More generally \(D=1+o(1)\) whenever \(R/g\to\infty\) and \(g e^{-\gamma L/16}\to0\) under the code length condition. This includes deficits of order \(n/\log n\) with a sufficiently small fixed prefactor depending on the physical floor. Fixed fractional deficits have separate lower bounds. [Physical lower bound at rank \(23.99k\)](cut-rank-of-projected-terminal-laws.md)

## How many groups can a polynomial forest menu cover?

For the displayed incidence construction, the order \(n/\log n\) is also necessary for a polynomial menu to have finite physical second moment. Here the partitions, group sizes and translations may all vary by component. In any group the sum of its visible incidence rows is zero over the binary field. If all visible rows of that group are selected, this dependence persists in the principal minor, since the visible diagonal block is zero. Thus at least one group word is absent even with arbitrary joint hidden weights. Translation changes which word is absent. For group sizes \(L_1,\ldots,L_g\), the support of one component covers at most a fraction
\[
 \prod_{j=1}^g(1-2^{-L_j})
 \ \le\ \exp\!\left(-\sum_{j=1}^g2^{-L_j}\right)
 \ \le\ \exp(-g2^{-n/g})
\]
of the visible cube. The last inequality is Jensen's inequality and uses only \(\sum_j L_j=n\). If each component has at least \(g\) groups, the same bound holds because \(g2^{-n/g}\) increases with \(g\). The union of \(R\) supports therefore misses a word whenever \(g2^{-n/g}>\ln R\). Every output word has positive physical probability, so that missing word gives infinite second moment. For \(g=\omega(n/\log n)\) and polynomial \(R\), the condition holds eventually. Combined with (1), this locates the order of the largest possible deficit within these group incidence matrices. Matrices with different visible interactions or overlapping row dependencies need a separate test.

Overlapping dependencies in logarithmic sections permit a different fixed matrix with full $C,D=1+O(n^{-2})$ even at a small fixed fractional deficit. Its section density is evaluable by explicit flagged-set summation. [Dense dependency construction](overlapping-dependencies-for-thermal-xor-outputs.md)

## Computing the proposal

Given \(e\), the method above samples a component and all its output groups in polynomial expected bit time. The product formula with the fallback evaluates the full conditional mixture density in \(O(Rn)\) rational operations. The local tables for \(W_E(e)\) have polynomial total bit length. Thus both full unnormalized weights share the physical partition function and their ratio is computable directly. An executable draw of the joint proposal also requires an exterior draw. With an exterior proposal \(S_E\) in place of \(\pi_E\), the full moment is bounded by \(C(\pi_E,S_E)\) divided by the factor in (1). At the stronger fixed constants certified for the bounded-depth XOR source or its fixed-width strip, a published exact expected-polynomial sampler supplies the exterior by projecting a physical draw. At arbitrary original constants the theorem gives the representation and the conditional update; the cost of obtaining the exact exterior there is separate. [Bounded-depth exact sampler](causal-polymer-rejection.md) · [Fixed-width exact sampler](regeneration-blocks-for-physical-cycle-sampling.md)

The checker enumerates 5,334 visible principal minors of incidence trees with both values of an extra hidden exterior bit, compares the flag construction and its closed density on 256 translated atoms, and computes the complete joint moment over 512 exterior/output words. The eight-site control has \(C=9.46968388\) and \(D=43.84330633\). On the literal 341/342 edge factors it checks 536 conditional word ratios, including two exteriors with 24 distinct copies of each of two adjacent differences. [Reproducer](../experiments/thermal_xor_forest_proposal.py)

    python3 -B experiments/thermal_xor_forest_proposal.py
