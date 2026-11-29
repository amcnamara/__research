# Collective measurements of two masked energy queries

Grant exact copies of the positive square-root state of two independent uniform queries and their masked reply. On \(K\) opaque query names, arbitrary collective measurements need \(\Theta(\sqrt K)\) copies to determine the hidden bit with constant advantage, even with a perfectly honest reference having the same one-query marginals. Independent measured pairs take \(\Theta(K)\) samples in the hidden-table experiment. A reference with the *same labeled pair law* up to the unknown bit gives a constant-copy test. The difference is in which correlations the reference exposes. [Classical odd-cycle and sample bound](odd-cycle-certificates-for-two-correlated-physical-energy-queries.md#why-sampling-an-edge-need-not-find-a-certificate) · [Positive-state comparison for a matching query law](hiding-one-masked-physical-gibbs-query.md#when-the-hidden-tape-can-be-erased-coherently)

Write \(B_i\) for the unknown energy bit of name \(i\), \(\sigma_i=(-1)^{B_i}\), and \(b\) for the answer. Each supplied state is
\[
        |\Psi_{\sigma,b}\rangle=
        K^{-1}\sum_{i,j=1}^K |i,j,b\oplus B_i\oplus B_j\rangle.             \tag{1}
\]
All copies use the same \(\sigma,b\). An unlimited reference may supply \(K^{-1/2}\sum_i|i,i,b_0\rangle\) for a known answer \(b_0\). Its state is independent of \(\sigma\). Its two marginals are identical to those in (1). Both its ordinary decoder and the independent-pair decoder succeed with probability at least \(5/9\) against every \(2/3\)-accurate independently randomized answer table. On the diagonal reference this follows from \(\mathbb E[2p_i(1-p_i)]\le2p(1-p)\), where \(p_i\) is the local error and \(p\) its mean.

**Theorem 1.** For \(m/\sqrt K\to c\in(0,\infty)\), the optimal worst-case success on (1) tends to
\[
              \frac{1+\sqrt{1-e^{-2c^2}}}{2}.                            \tag{2}
\]
This holds both for an arbitrary hidden sign table and for an unknown permutation of a table in which exactly half of the energy bits are low. For \(m=o(\sqrt K)\) the limit is \(1/2\); for \(m/\sqrt K\to\infty\) it is one. The leading copy count for success \(2/3\) is \(\sqrt{\log(9/8)/2}\sqrt K\). The finite optima for both models can be enclosed to additive error \(2^{-p}\) in \({\rm poly}(m,\log K,p)\) bit operations.

The lower bound allows every joint measurement on the copies. It concerns access by copies with opaque names. A circuit that generates states on selected tapes, a preparation unitary with its inverse, or the ability to inspect the posted clauses supplies a different interface. Both numbered printers implement the pair and reference distributions. On their parity controls, four indexed literal signs, two per query, already return the answer from one measured pair. No computational lower bound for arbitrary algorithms receiving those clauses follows from (2).

## Exact sector measurement for arbitrary sign tables

Apply a Hadamard to the reply qubit. The state becomes \((|A\rangle+(-1)^b|F_\sigma\rangle)/\sqrt2\). Here \(A\) has a zero flag and two fixed uniform name registers, and \(F_\sigma\) has a one flag and two independent copies of \(K^{-1/2}\sum_i\sigma_i|i\rangle\). On each zero-flag slot unprepare the known uniform registers. The resulting record consists of blank slots and ordered pairs of names. If \(j\) slots are active, and \(S\) is the set of names occurring an odd number of times in the \(2j\) endpoints, a record has amplitude
\[
                   2^{-m/2}K^{-j}(-1)^{bj}\prod_{i\in S}\sigma_i.
\]
The binary-phase average used here has related applications to random quantum states. The side information in (1) is a coherent superposition of an inactive slot and *two* phase states with a hidden relative sign. [Brakerski and Shmueli, *\(Pseudo\) Random Quantum States with Binary Phase*, v2](https://arxiv.org/abs/1906.10611)

Let \(E_S,O_S\) be the unnormalized positive vectors on records of this parity set with even and odd \(j\), respectively, and \(e_S,o_S\) their squared norms. Under independent uniform signs, averaging the density matrix kills exactly the terms with unequal parity sets. Within each remaining block the difference of the two average densities is \(2(E_SO_S^\dagger+O_SE_S^\dagger)\). Its nonzero eigenvalues are \(\pm2\sqrt{e_So_S}\). The optimal trace distance and worst-case success are therefore
\[
                D_{K,m}=2\sum_S\sqrt{e_So_S},\qquad
                P^*_{K,m}=(1+D_{K,m})/2.                                 \tag{3}
\]
For the converse, any binary measurement's average success on a uniformly chosen answer is at most \((1+D)/2\), by maximizing against the positive part of the difference of the two densities. For attainment, measure \(S\) without measuring \(j\), then compare the sum and difference of the *normalized* even and odd vectors. On a missing side guess fairly. This measurement attains (3) for each fixed sign table and either answer, since the remaining table phase is common to the entire block.

For the finite calculation, sample \(J\sim{\rm Bin}(m,1/2)\), throw \(2J\) independent names, and record their parity set. The probabilities of \((S,J\bmod2)\) are exactly \(e_S,o_S\). They depend on \(S\) only through its size. The implementation counts completions to each prescribed set. An inactive slot has integer multiplicity \(K^2\); each active ordered pair has multiplicity one. From mismatch size \(w\), two endpoints change it to \(w-2,w,w+2\) with counts
\[
              w(w-1),\quad w(K-w+1)+(K-w)(w+1),\quad (K-w)(K-w-1).
\]
The empty continuation permits only \(w=0\) and even remaining parity. After \(m\) steps, multiply the fixed-set counts by \(\binom K w\) and divide by \((2K^2)^m\) for the radial probabilities. Integer square-root floors give the asserted rational enclosures.

The same counts implement the collective measurement in \({\rm poly}(m,\log K,\log(1/\varepsilon))\) gates at additive accuracy \(\varepsilon\) on binary name registers. Compute \(S\) reversibly from the active pairs. For a given \(S\) and an even or odd branch, prepare its normalized positive vector slot by slot using rotations with squared probabilities proportional to continuation counts. To generate an endpoint, choose inside or outside the current mismatch set by its total continuation mass, then draw a uniform name from that class. Rank and unrank the complement using a sorted list of at most \(4m\) names. Intermediate class choices are determined by the chosen name and preceding prefix, so their registers can be erased. A uniform superposition over a known integer range can itself be prepared by recursive binary splits with these count rotations. The integer counts have \(O(m\log(2K))\) bits. Approximating each of polynomially many rotations to inverse-polynomially smaller error suffices. Copy the active-slot parity into a qubit, apply the inverse of the two conditional preparations under its control and measure that qubit in the Hadamard basis. The conditional sampler in the checker exercises these transition probabilities. No implementation assumes an energy oracle.

## The limiting curve

Put \(H=|S|/2\) and \(Z=J-H\). At \(m/\sqrt K\to c\), the joint law of \((J,Z)\) approaches in total variation that of \(J\) and an independent Poisson variable of mean \(\lambda=c^2/2\). Indeed, with probability \(1-o(1)\), \(|J-m/2|\le m^{2/3}\). Conditional on this range the number \(n=2J\) of endpoints satisfies \(n/\sqrt K=c+o(1)\) uniformly. The chance that any three draws agree is at most \(\binom n3/K^2=o(1)\). Without triples \(Z\) counts the doubled names. For exactly \(z\) doubled pairs and no triple the probability is
\[
        \frac{(n)_{2z}}{2^z z!}\frac{(K)_{n-z}}{K^n}
                  \ \longrightarrow\ e^{-\lambda}\lambda^z/z!
\]
uniformly in the central range for each fixed \(z\), using falling factorials. The expected \(Z\) is bounded by \(\binom n2/K\), so the tails are tight. This proves the joint approximation.

If \(Z'\) is that independent Poisson variable, \((J-Z',Z')\) is within \(o(1)\) of the product of an unshifted binomial and \(Z'\). A unit shift of a unimodal integer law changes it in total variation by its largest atom, here \(O(m^{-1/2})\); integrate the \(Z'\) shifts. Consequently the parity ambiguity of \(J\) at a given \(H\) is asymptotically the parity of an independent Poisson count. Expression (3) is the classical affinity of the joint law \((H,J\bmod2)\) with its parity flip. Changing either law by \(o(1)\) in total variation changes this affinity by \(o(1)\), by Cauchy–Schwarz on their square roots. The limiting distance is twice the geometric mean of the even and odd Poisson probabilities, namely \(\sqrt{1-e^{-4\lambda}}\).

At smaller \(m\), the chance of any repeated endpoint is at most \(\binom{2m}2/K\). Outside this event \(J=H\). Splitting the affinity by whether \(J\equiv H\bmod2\) bounds (3) by twice the square root of the repeat probability. At larger \(m\) discard all but \(c\sqrt K\) copies for arbitrary fixed \(c\), then let \(c\) increase.

## Exactly balanced printed tables

For even \(K\), average the unknown table uniformly over sign vectors with \(K/2\) positive signs. Permuting names acts transitively on these tables, and flipping the reply swaps the two hypotheses. Symmetrizing a binary measurement over the two actions makes its success uniform, so the trace distance of these two balanced mixtures likewise gives the minimax optimum.

Here is why the same curve (2) applies. Inside either fixed-answer density use one orthonormal record vector per parity set \(S\), in the direction \(E_S+(-1)^bO_S\). Write \(p_S=e_S+o_S\). Relative to this isometry, the iid density is diagonal with entries \(p_S\), and the balanced density has entries
\[
             \sqrt{p_Sp_T}\,\mathbb E_{\rm bal}\prod_{i\in S\triangle T}\sigma_i .
\]
Omit zero-weight layers. On the layer of \(h\)-subsets project onto the subspace of coefficients \(a_S\) with \(\sum_{S\supset U}a_S=0\) for every \((h-1)\)-subset \(U\). At \(h=0\) retain the whole layer. The defining sums vanish for all smaller \(U\) by repeated summation. In the iid density the projection loses at most a fraction \(\binom K{h-1}/\binom K h\) of the layer's mass.

A permutation-invariant kernel between two layers is a function of \(|S\cap T|\). Expand it in \(\binom{|S\cap T|}{j}\). The corresponding bilinear form sums the two incidence sums over \(j\)-subsets. Between distinct projected layers it vanishes. Within a projected \(h\) layer only \(j=h\) survives and acts as a scalar. To evaluate the balanced scalar relative to the iid one, use the coefficient vector of \(\prod_{i=1}^h(\sigma_{2i-1}-\sigma_{2i})\), which satisfies all the incidence cancellations and has squared coefficient norm \(2^h\). Its square as a function is \(4^h\) precisely when each pair has opposite signs. The resulting normalized second moment is
\[
                4^h(K/2)_h^2/(K)_{2h}
                       =\prod_{i=0}^{h-1}\frac{K-2i}{K-2i-1}\ \ge1 .
\]
Thus the compressed balanced density dominates the compressed iid density. For \(2m\le K/2\) the iid discarded mass is at most \(r=2m/(K-2m+1)\), and the balanced discarded mass is no larger. Projecting a density with discarded mass \(r'\) changes it by at most \(2\sqrt{r'}\) in trace norm, as follows by applying the projection to a purification and using contractivity under tracing out the purifying system. The iid density commutes with the projection. The trace norm between the two compressed matrices is at most \(r\) by their ordering. In trace distance the two fixed-answer mixtures are consequently within \(\sqrt r+r\) of one another. This tends to zero at the critical scale. The larger-copy result again follows by discarding copies. On one copy the exact balanced distance is \(1/\sqrt{K-1}\), compared with \(1/\sqrt K\) for arbitrary tables.

### A finite formula for the balanced physical optimum

Set \(k=K/2\) and identify each field with its \(k\) positive names. For two fields with overlap \(u\) the one-name phase overlap is \(r_u=(4u-K)/K\). Split each \(m\)-copy state into its even and odd active-slot vectors. The two Gram kernels on the set of balanced fields are
\[
      F_{0,1}(u)=\tfrac12\left[\left(\tfrac{1+r_u^2}2\right)^m
                           \ \pm\left(\tfrac{1-r_u^2}2\right)^m\right].
\]
Normalize their matrices by the number of fields. If \(X_0,X_1\) contain the corresponding even and odd vectors as normalized ensemble columns, the trace distance equals \(2\|X_0X_1^\dagger\|_*\). This follows by taking the trace norm of the two off-diagonal blocks of the density difference. The squared singular values are the eigenvalues of the product of the two positive Gram matrices, equivalently their Hermitian square-root sandwich.

Use \(d=\min(2m,k)\) and \(c_{p,j}=\Delta^j F_p(0)\), so \(F_p(u)=\sum_{j=0}^d c_{p,j}\binom uj\) on \(0\le u\le k\). For \(0\le i\le d\) define
\[
 \lambda_{p,i}=\sum_{j=i}^d c_{p,j}\binom{k-i}{j-i}
                            \frac{(k)_j(k)_i}{(K)_{i+j}},\qquad
 m_i=\binom Ki-\binom K{i-1},
\]
where \(\binom K{-1}=0\). The **exact balanced trace distance** is
\[
                       D^{\rm bal}_{K,m}
                       =2\sum_{i=0}^d m_i\sqrt{\lambda_{0,i}\lambda_{1,i}} . \tag{4}
\]

For the diagonalization, let \(I_{a,b}\) be the incidence matrix of \(b\)-subsets in \(a\)-subsets. The kernel \(\binom uj\) on the balanced slice is \(I_{k,j}I_{k,j}^{\mathsf T}\). Lift the preceding top incidence subspace at size \(i\) to the \(k\)-slice by \(I_{k,i}\). For a vector in that subspace, applying \(I_{k,j}^{\mathsf T}I_{k,i}\) gives zero when \(j<i\), and otherwise gives \(\binom{K-i-j}{k-j}I_{j,i}\) acting on the vector. Indeed the relevant common-extension count is \(\binom{K-i-j+\ell}{K-k}\) at intersection \(\ell\); only its \(i\)th binomial coefficient survives, by the same cancellation. Applying \(I_{k,j}\) then multiplies \(I_{k,i}\) by \(\binom{k-i}{j-i}\). The lifts are mutually orthogonal and injective on the top subspaces, the latter by setting \(j=i\) and using \(\binom{K-2i}{k-i}>0\). Their dimensions are at least \(m_i\), and these bounds sum to the dimension \(\binom Kk\). They therefore exhaust the space. Dividing the eigenvalue by \(\binom Kk\) gives the displayed \(\lambda_{p,i}\), simultaneously for both kernels. All higher modes vanish. The formula uses rational finite differences and falling factorials of order \(O(m)\), without materializing the \(\binom Kk\) possible fields. At \(K=16,m=3\), (4) gives \(0.80812684615165<D^{\rm bal}<0.80812684615166\).

## Access to the actual signed lists

The two packet choices \(a,b'\) in the numbered parity printer give the physical bit \({\bf1}\{a=b'\}\). Add \(s\) private helper switches, giving \(K=4\cdot2^s\) different genuine lists of the same length and threshold, exactly half low. Start with a uniform template. In the second template, attach the two raw half parities to the two packet choices with independent fair masks and use fresh uniform switches. The retained XOR pad has the graph law (1) with the even-parity answer. The signed marker loads and the conditional inverse of each masking tape were checked for the original printers. The endpoint pair can be prepared in a coherent uniform superposition, with the pad computed and the independent seed tape erased using that inverse. [Construction and numerical Gibbs promise](hiding-one-masked-physical-gibbs-query.md#a-reversible-mask-on-both-original-printers) · [Pair transition](odd-cycle-certificates-for-two-correlated-physical-energy-queries.md#using-a-transition-that-can-be-continued-from-a-supplied-query)

When the names of these physical atoms are treated as opaque and the indexing is permuted arbitrarily, (4) prices the exact worst permutation and (2) gives its limit. When the real clauses are exposed, their two packet-marker signs recover the native bit on each template. With an informative independent-pair reference at a known label, the target state is either identical to or orthogonal to its matched reference, allowing a constant number of SWAP tests. The diagonal reference has squared overlap \(1/K\) on the matching answer and zero on the opposite answer. Its unlimited copies give no table information. An algorithm able to make additional reference preparations with matching laws has the stronger resource. The theorem supplies a boundary for a proposed inference from coherent samples alone. An unrestricted uniform SAT constructor, a predictor on its hard queries, or a general efficient decision from the actual signed clauses remains open.

## Reproduction

The checker directly diagonalizes seven small physical-register density differences and compares 5,250 normalized Gram eigenvalues with (4). It checks 3,675 exact balanced moments, 6,546 enumerated records and 544 conditioned draws, including a three-slot sector over more than \(2^{140}\) names. For the two actual printers it compares all 2,048 target atoms across eight raw inputs/printing choices and both reference overlaps. At \(K=2^{20},m=256\) the unrestricted distance lies in \([0.3427600453644938,0.3427600453644957]\); the limiting value is \(0.342787248034994\).

    python3.13 -B experiments/check_coherent_copies_of_masked_energy_pairs.py
    python3.13 -B experiments/check_odd_walk_certificates_for_two_masked_gibbs_queries.py
    python3.13 -B experiments/check_masked_gibbs_bits_on_a_common_query_distribution.py
