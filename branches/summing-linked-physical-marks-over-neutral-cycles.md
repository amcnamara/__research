# Summing physical corrections over many neutral matching cycles

Consider the unsigned 24-copy physical XOR path of length \(K\), at any original admissible fixed strengths and private order. Impose two perfect matchings of opposed path parities, optional parent pins and consistent individual parity pins. The free choices are the orientations of the unpinned even cycles in the matching union. The following width criterion gives an **exact full physical draw in expected polynomial time** and a randomized relative approximation to the physical partition. It also **deterministically approximates the physical first bit to absolute error below \(1/8\)**. It allows an unbounded number of cycles of unbounded length. Both the factors and their dependencies are recovered from the printed input.

Build the fixed-parity host on its \(V=N+M\) marked selector and spacer sites. Give site \(v\) its physical rate \(r_v=\xi\) or \(\theta\), write \(S=\sum r_v\), and let \(\zeta\) bound the largest rate of a closed neighborhood. At original strengths \(\zeta\le1/64\). Use the smallest nonnegative \(d\) satisfying
\[
                         8S(16\zeta)^d\le1/16.                          \tag{1}
\]
For each connected host set of at most \(d\) sites, take the set of free cycles whose physical work zones it touches. These sets are the scopes of binary factors. Eliminate the cycle bits in a supplied order. At a bit, join all the scopes containing it and retain their union with that bit removed. Let \(w\) be the largest union size **before** removal, counting an isolated bit as width one. The cost bound is \(\operatorname{poly}_{a,J,k_s}(V)\,2^{O(w)}\) for fixed compiler strengths. Thus \(w=O(\log K)\) suffices. The width of a supplied order can be checked first. Putting background cycles last allows every local factor to depend on them. An upper bound on the number of bits in any individual input factor alone does not bound \(w\). [Fixed-parity host and cycle decoder](sampling-short-neutral-opposition-cycles.md) · [Joint physical coefficients at a specified word](full-physical-cost-of-finitely-many-spacer-coefficients.md#a-pointwise-guarantee-at-logarithmic-order)

## The local factors

Fix phase \(b\) and complete orientation \(x\). In the capped selector chart, remove the all-closed reference \(H_b\) and the common physical integer scale \(B\). The reference is independent of \(x\) in each phase because each opposed pair supplies one odd and one even parity. Let \(Z_{b,x}(A;t)\) be the remaining partition with marks allowed on \(A\), each mark multiplied by \(t\). Connected mark components have the actual capped physical activities. At complex radius \(R=(16\zeta)^{-1}\ge4\) the deletion estimate gives
\[
               |\log Z_{b,x}(A;t)|\le4R\sum_{v\in A}r_v .
\]
The analytic logarithm is zero at zero. Cauchy's coefficient estimate on the whole host bounds its tail after degree \(d\) at \(t=1\) by \(4S R^{-d}/(1-1/R)\le1/16\). [Complex deletion proof](full-physical-cost-of-finitely-many-spacer-coefficients.md#a-complex-bound-for-one-deletion)

For a nonempty support \(U\) use the truncated local log
\[
       L_U(b,x)=\sum_{j=1}^d[t^j]\!
           \sum_{A\subseteq U}(-1)^{|U|-|A|}\log Z_{b,x}(A;t).
\]
Inclusion-exclusion deletes every log monomial missing one site of \(U\). The first possible degree is \(|U|\), and disconnected supports give zero because their induced partitions multiply. Hence the sum of the \(L_U\) on the enumerated connected sets gives the complete degree-\(d\) log at one. Computing each induced partition amounts to enumerating its subsets and multiplying the fixed-parity activities of their components. Those activities read only the parities in the work zones touched by \(U\). In particular, an untouched output parity's homogeneous likelihood is independent of its two parents even if those parents are free and shared. This gives a table on precisely the stated candidate scope, using at most \(2|U|\) free orientation bits. A bit omitted from the table can be filled with any globally feasible value. [Physical local activities](observing-the-parity-of-the-physical-xor-outputs.md)

Exponentials of these rational log factors can be replaced with small positive dyadics. For \(j=|U|\), the absolute log on each subhost on the circle is at most \(j/4\). The Möbius sum has at most \(2^j\) summands and starts at degree \(j\), so
\[
              |L_U|\le\frac{j(2/R)^j}{4(1-1/R)}
                           \le (j/3)2^{-j}\le1/6 .
\]
Let \(T\) count the nonempty connected supports retained. Choose \(h=\lfloor\log_2(256\max(1,T))\rfloor+1\). The Taylor sum for \(\exp L_U\) through \(h+1\), rounded down in units of \(2^{-h}\), has absolute error below \(2^{1-h}\). This follows from the exponential remainder even at \(|L_U|=1/2\). Each dyadic is positive and its log error is at most \(4\,2^{-h}\) at \(|L_U|\le1/6\). Multiply these entries to obtain \(D_{b,x}\), using one for the empty product. The tail and all rounding together give the uniform envelope
\[
                  e^{-1/8}D_{b,x}\le Z_{b,x}(V;1)\le e^{1/8}D_{b,x}.   \tag{2}
\]
The maximum physical degree is bounded at fixed strengths and \(d=O(\log V)\). Enumerating rooted connected sets once at their least vertex costs \(V\exp(O(d))\). The subset sums, parity completions and native component evaluations on each set cost \(\operatorname{poly}(V)\exp(O(d))\). For example the free parent bits and open color endpoints each number \(O(d)\), while the other rows use the closed tables. The dyadic tables for identical scopes can be multiplied. The products have polynomial bit length, and each elimination sum has at most one additional bit of growth per eliminated binary coordinate after a common power-of-two denominator is chosen. Every operation is on rationals of polynomial bit length.

## A deterministic first-bit readout

Pin any one cycle bit in the surrogate tables and sum their rational products with the same elimination order, skipping that bit. The width can only decrease. This gives the surrogate probability of either value of any one named physical parity, with its orientation offset restored. At physical fugacity the canonical log differs from the capped log by at most \(4^{-N}\), downwards. By (2) the actual log odds differ from the surrogate log odds by at most \(1/4+4^{-N}\) after summing either bin over both phases. Degenerate pinned bits are exact. The logistic function has derivative at most \(1/4\), and the inequality is strict away from an interval of zero length, so the absolute probability error is below \(1/8\) for \(N\ge1\). This gives a deterministic decision on promise instances of the physical first-bit reduction whenever a logarithmic-width order is supplied. A general method for finding such an order on that reduction would be a stronger result. [Canonical error estimate](full-physical-cost-of-finitely-many-spacer-coefficients.md#a-complex-bound-for-one-deletion) · [Hard first-bit decision gap](a-sat-bit-on-bounded-neutral-matching-cycles.md)

## A draw and an absolute partition estimate

Binary elimination computes \(\sum_x D_{b,x}\). At each elimination retain the one-probability for both choices given the surviving scope. Reverse traversal samples \(x\) exactly from this rational law, since each conditional's denominator is the table just passed forward. Draw \(b\) in proportion to \(H_b\sum_xD_{b,x}\). Denote the sum of these two weights by \(D_*\).

Write \(Z^{\rm can}_{b,x}\) for the normalized unit-fugacity gas restricted to the true selector majority, breaking ties toward zero. Given the candidate, use the rational envelope \(E=8D_{b,x}\). An exact coin of mean \(Z^{\rm can}_{b,x}/E\) is available from the existing fixed-parity gas. Compare its capped partition with an empty gas of reference weight \(E\) using the two-chart selector. This gives a coin of mean \(p=Z/(E+Z)\), with \(Z=Z_{b,x}(V;1)\). By (2), \(Z/E\le e^{1/8}/8<1/4\), hence \(p<1/5\). Use the bounded odds factory to produce \(p/(1-p)=Z/E\). Independently sample the capped gas and require the true canonical majority. This multiplies the success probability by \(Z^{\rm can}_{b,x}/Z\). The selector, odds and majority algorithms have polynomial mean cost under the fixed-word rate bounds. [Exact chart selection](physical-xor-tables-with-the-parents-supplied.md) · [Bounded odds coin](../experiments/exact_padded_old_transfer.py)

When \(S\le1/2\), a direct implementation first pays \(\prod_v(1+r_v)/E\le e^{5/8}/8<1\), using \(Z\ge1\) and (2). Include sites independently with probabilities \(r_v/(1+r_v)\), require the canonical majority and use the exact thinning coin on each connected component. Multiplying cancels the independent site envelopes and gives \(Z^{\rm can}_{b,x}/E\) again. Both implementations retain arbitrary free parents.

At physical fugacity the cap has canonical fraction at least \(1/2\) uniformly in \(b,x\), by the wrong-majority estimate (for one selector the fraction is one). Equation (2) gives success at least \(e^{-1/8}/16>1/32\). The joint accepted law has mass proportional to \(H_bZ^{\rm can}_{b,x}\). Discard its phase and complete the accepted parity word with the existing exact fixed-parity sampler to return the original named Boolean and color variables. This supplies the full target and second moment one. Each proposal has success mean \(p_*=W/(8BD_*)\) for the unnormalized physical total \(W\). Using \(O(\epsilon^{-2}\log(2/\delta))\) fresh attempts and the lower bound \(p_*>1/32\) gives a relative \(\epsilon\) estimate with failure at most \(\delta\) by the multiplicative Bernoulli bound. The expected work is polynomial, and a time cutoff with an independent timeout error budget gives a polynomial-time approximation scheme with the same confidence by batching fixed-confidence repetitions. [Canonical fraction](full-physical-cost-of-finitely-many-spacer-coefficients.md#a-complex-bound-for-one-deletion) · [Exact conditional completion](../experiments/xor_output_parity_path.py)

The checker compares 1,143 eliminated atoms with exact enumeration, checks each one-bit conditional sum, and reproduces widths two and thirteen on the same binary star. It tests 260 precision and tail bounds. On the physical four-edge fixture it compares nine allowed-word masses and sixteen one-bit probabilities with literal matrices, builds 176 actual one-mark factors and returns eight named microscopic atoms. Both exact correction branches and the physical partition estimator are exercised.

The exact correction uses access to the original printed physical law. For unrestricted matching geometry the induced elimination width can grow, and the joint SAT decision bit remains open. [Implementation](../experiments/summing_linked_cycle_marks.py) · [Literal-mass and sampling checks](../experiments/check_summing_linked_cycle_marks.py)

    python3 -Bu experiments/check_summing_linked_cycle_marks.py
