# Overlapping binary dependencies can absorb a linear amount of thermal noise

Let \(n=24k\) be the number of private output bits on the connected 24-copy XOR path. Use the original positive IS ring at any fixed permitted strengths. Given the full physical exterior \(e\), these output bits are independent and either value at each site has conditional probability at least
\[
   \epsilon=[1+(342/341)^{17a}]^{-1},\qquad
   \gamma=\left(\frac{\epsilon}{1-\epsilon}\right)^2,\qquad
   c_\epsilon=\gamma/65536 ,
\]
where \(a\) is the fixed number of private edge copies per clause. The exterior includes all ternary spins, original vertices, selectors, gates and rewards. Each of the \(17a\) factors that can see one output has value 341 or 342. [Factorization and polynomial exterior weights](forests-for-thermal-xor-outputs.md#the-physical-exterior-leaves-independently-noisy-outputs)

**Theorem.** For every integral deficit \(0\le g\le c_\epsilon n\) and all sufficiently large \(n\), there is a polynomial mixture of symmetric binary terminal laws with zero visible diagonal block, unit visible activities, arbitrary joint hidden weights and visible/hidden cut rank exactly \(n-g\). With the true exterior marginal, its full joint proposal obeys
\[
  1\le C(\pi,Q)\le D(\pi,Q)=\max_{e,w}\frac{\pi(e,w)}{Q(e,w)}
         \le 1+O(n^{-2}).
\]
The output law given any exterior can be sampled and evaluated in polynomial bit time at fixed strengths. In particular \(g=\lceil n/\sqrt{\log n}\rceil\) is covered asymptotically. The constant \(c_\epsilon\le1/65536<1/2400\) is compatible with the published exponential physical obstruction beginning at deficit \(n/2400\). The clean target has a separate logarithmic threshold. [Physical lower bound](cut-rank-of-projected-terminal-laws.md) · [Clean lower bound](near-full-rank-clean-xor-sampling.md) · [Disjoint-group support limit](forests-for-thermal-xor-outputs.md#how-many-groups-can-a-polynomial-forest-menu-cover)

## Determinants in a flagged set

Consider one section of \(L\) outputs. Fix a full-row-rank binary matrix \(H\) with \(b\) rows and \(L\) columns. Its rows will be dependencies of the visible/hidden cross block. For a flag set \(F\subseteq[L]\), let \(K_F\) be the vectors supported in \(F\) and killed by \(H\). For \(T\subseteq F\), the coordinate projection \(K_F\to\mathbb F_2^T\) is surjective exactly when
\[
                   \operatorname{rank}H_{F\setminus T}
                         =\operatorname{rank}H_F .                 \tag{1}
\]
Indeed every choice on \(T\) extends to a kernel vector if and only if its syndrome can be cancelled using columns in \(F\setminus T\). Draw \(s=|T|\) independent uniform columns from \(K_F\). When (1) holds, their restrictions to \(T\) form a uniform \(s\times s\) binary matrix. The chance of a nonsingular matrix is
\[
        \theta_s=\prod_{j=1}^s(1-2^{-j})\ge1/4,\qquad \theta_0=1.
\]
The product follows by choosing independent columns in order. Its tail from \(j=2\) is at least \(1-\sum_{j\ge2}2^{-j}=1/2\). When (1) fails that chance is zero.

Fix a visible translation, an exterior, and the resulting one-site probabilities \(p_i\in[\epsilon,1-\epsilon]\) for a translated one. Set \(q=1-\epsilon\). Flag each site independently with probability \(p_i/q\), then occupy each flagged site independently with probability \(q\). The occupied set \(T\) has exactly the desired conditional product law \(P_e\). If (1) holds, emit \(T\). Otherwise emit the empty set in the translated coordinates. This specifies a normalized one-section proposal.

To realize its successful part with one fixed terminal matrix, allow \(s\) chosen cross columns \(v_1,\ldots,v_s\) from \(K_F\), using the construction below. For a tag specifying \(F,s\) and labeled column choices, assign joint hidden weight
\[
   \Pr(F)\,q^s(1-q)^{|F|-s}\,
                2^{-s\dim K_F}/\theta_s,\qquad 0\le s\le |F|.     \tag{2}
\]
The visible principal minor is nonsingular exactly for \(s\)-subsets on which the columns restrict invertibly. A selected visible site outside \(F\) has zero row in this effective cross matrix. Summing (2) over the columns contributes exactly \(\Pr(F)q^s(1-q)^{|F|-s}\) to each passing \(T\), and zero to each failing \(T\). For each failing pair \(F,T\), a separate hidden tag with weight \(\Pr(F)q^{|T|}(1-q)^{|F|-|T|}\) selects no cross columns, emitting the empty set. The total of both parts is one. This identity calibrates each fiber despite its variable number of visible bases.

Conditioned on a desired word \(T\), all its ones are flagged. Its zero sites are flagged independently with probabilities
\[
              \gamma_i=\frac{p_i(1-q)}{q(1-p_i)}\ge\gamma .
\]
If each nonzero row combination of \(H\) has at least \(L/32\) ones at desired zero sites, the flagged zeros span \(\mathbb F_2^b\) except with probability at most \((2^b-1)e^{-\gamma L/32}\). Indeed failure to span leaves a nonzero linear form annihilating every flagged zero column. Full span implies (1), regardless of the occupied sites. The success contribution at that desired word is at least the same fraction \(1-(2^b-1)e^{-\gamma L/32}\) of its product probability.

## One fixed raw matrix for all column choices

Let \(S\) have as its columns a basis of \(\ker H\), so its rank is \(L-b\). Introduce \(L\) hidden slots. For every basis index \(i\) and slot \(j\) introduce two more hidden vertices \(x_{ij},y_{ij}\). Join \(x_{ij}\) to the visible sites indicated by \(S_i\), join \(x_{ij}\) to \(y_{ij}\), and join \(y_{ij}\) to slot \(j\). Use symmetric binary entries, zero visible-visible entries, and no other edges. The raw cross block has columns consisting of repeated \(S_i\)'s and zeros, hence rank exactly \(L-b\).

Select the first \(s\) slots. To specify \(v_j=S u_j\), select both switch vertices indexed by \(i,j\) precisely when \((u_j)_i=1\). Their principal block is a direct sum of invertible two-site edge matrices, each its own inverse. Taking its Schur complement adds \(S_i\) to the visible cross column of slot \(j\). The two ends attach only to the stated visible sites and that slot respectively, so neither effective diagonal block changes. After this elimination, the selected visible set \(T\) and slots have the symmetric matrix with off-diagonal block \([v_1,\ldots,v_s]_T\) and zero diagonal blocks. Its determinant is precisely the indicator required in (2). Encoding \(F\), the fallback record and the physical exterior uses disconnected hidden identity entries admitting both values of every tag bit. Inconsistent tag or switch patterns have zero joint weight. Every section uses \(O(L^2)\) hidden vertices and \(O(L^3)\) nonzeros. The visible diagonal block of the *raw* presentation is zero as required.

## A polynomial family of translations

Put \(L_0=\lceil65536\ln n/\gamma\rceil\). For large \(n\) partition into \(m=\lfloor n/L_0\rfloor\) nearly equal sections, of lengths \(L_j\in[L_0,2L_0]\). Distribute the integer \(g\) by successive differences of the floors of its cumulative proportional shares. This assigns \(b_j\le c_\epsilon L_j+1\) dependencies to section \(j\) and \(\sum_j b_j=g\). Let \(h=\lceil3\log_2 n\rceil\) and \(R=2^h\).

For any section of length \(L\) and positive deficiency \(b\), construct matrices \(H\) and \(G\) with respectively \(b\) and \(h\) rows such that for every nonzero \(u,v\in\mathbb F_2^b\) and nonzero \(a\in\mathbb F_2^h\),
\[
         |\operatorname{supp}(uH)\cap\operatorname{supp}(vH)
                       \cap\operatorname{supp}(aG)|\ge L/16 .       \tag{3}
\]
Random independent columns uniform on \(\mathbb F_2^{b+h}\) reach each specified intersection with probability \(1/8\) when \(u\ne v\), and \(1/4\) when \(u=v\). A binomial lower-tail bound makes its failure probability at most \(e^{-L/64}\). There are fewer than \(2^{2b+h}\) tests, and \(2^{2b+h} e^{-L/64}<1\) at the chosen constants for large \(n\). The matrices can be built deterministically. Fix successive columns to minimize the conditional expected number of failures, using the binomial tail at each test's current hit count. The conditional expectation never increases, so no failure remains at the end. Both the list of tests and the alphabet of candidate columns are polynomial in \(n\) since \(b+h=O(\log n)\). The binomial tails are rational of polynomial bit length. Condition (3) forces \(H\) to have full row rank. In a zero-deficiency section choose \(H\) empty and \(G=0\); (1) always holds.

Index the mixture by \(a\in\mathbb F_2^h\), translating a section's visible labels by \(aG\). For the same fixed physical word, call a translation bad in a section if some nonzero \(uH\) sees fewer than \(L/32\) translated zero sites. Two distinct translations \(a,a'\) cannot both be bad there. On the intersection in (3) for their two witnesses and \(a+a'\), the two translated bits differ, so at least one is zero at each of at least \(L/16\) sites. Their two witness counts would sum to less than \(L/16\), a contradiction.

At least \(R-m\) translations are good on **all** sections for every word. For a good translation the probability of any section failure conditional on that desired word is at most
\[
   \sum_{j=1}^m 2^{b_j}e^{-\gamma L_j/32}
      \le 2m e^{-\gamma L_0/64}.
\]
Grant all translations equal weight and make conditional independent choices across sections. Lift by \(\pi_E(e)\) using the exterior tag with unnormalized weight \(W_E(e)\). At every physical atom the successful contribution alone gives
\[
   Q(e,w)\ \ge\
     (1-m/R)\bigl(1-2m e^{-\gamma L_0/64}\bigr)\,\pi(e,w).        \tag{4}
\]
Here \(m/R\le n^{-2}\) and \(e^{-\gamma L_0/64}\le n^{-1024}\). The total raw cut rank is \(\sum_j(L_j-b_j)=n-g\). This proves the theorem without a probability loss involving the clean mass.

## Evaluation and sampling costs

Given \(e\), the conditional draw needs a translation, independent flags and occupied bits, and two binary rank computations per section. To evaluate any output atom, sum over \(F\supseteq T\) in the successful term of (1) and add the failure mass at the empty output. Enumerating all \(T\subseteq F\subseteq[L]\) prices the fallback in at most \(3^L\) terms. Take the product across sections and average over the \(R\) translations. This is polynomial bit time since \(L=O_\epsilon(\log n)\). Conditional denominators divide products of the fixed per-site rational denominators, and adding the polynomially many terms preserves polynomial bit lengths. The exponent of the enumeration can be large at the original strengths. The switch presentation uses \(O_\epsilon(n\log n)\) hidden vertices apart from exterior and tag records, and \(O_\epsilon(n\log^2 n)\) incidences. The extra labels also have polynomial length.

The full proposal's unnormalized physical weight is \(W_E(e)Q(w\mid e)\). Its partition equals that of the physical target, making the likelihood ratio directly evaluable. Drawing the exterior from its exact marginal remains the representation assumption at arbitrary original fixed constants. At the fixed parameters certified for the bounded-depth or bounded-width path source, an exact expected-polynomial sampler supplies that draw. For an exterior proposal of moment \(M\), the same conditional update gives joint moment at most \(M\) divided by the factor in (4). [Exterior samplers and parameter scope](forests-for-thermal-xor-outputs.md#computing-the-proposal)

The checker compares 11,400 selected principal minors of the raw switch matrices to their indicated effective column ranks and enumerates 324 flagged-set rank-survival fractions. A two-exterior four-site control checks all 32 joint atoms, with \(C=39.92897762\) and \(D=128\). The deterministic column construction gives a 96-site section with minimum tested triple intersection six. On 1,120 words it found 104 bad translations and never two for the same word. [Exact checker](../experiments/overlapping_thermal_rank_dependencies.py)

    python3 -B experiments/overlapping_thermal_rank_dependencies.py
