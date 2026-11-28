# How many printed rows must a sampler read on the frustrated grid?

Repeat each of \(k\) independent order signs on a public square of \(\Theta(\log(k+1))\) cells in the unanchored, fully frustrated physical grid. Keep every physical strength, internal edge multiplicity and unit connector fixed. In the row-query model, grant arbitrary computation on information already acquired. For one proposal using \(T\le k\) native row reads, the minimum worst-layout full relative second moment lies between \(a_k^2 M\) and \(M\), where \(a_k=1-o(1)\) is explicit. The two query models give
\[
     M_{\rm classical}=2^{k-T},\qquad
     M_{\rm quantum}=\frac{2^k}{\sum_{j=0}^T\binom{k}{j}} .
\]
The lower bound allows exact microscopic completion after the reported vector is chosen. The upper bounds draw the exact physical law for a guessed layout. The single-member constructions now run in expected polynomial time on the explicit physical input. With polynomially many proposal laws and layout-dependent choice, polynomial full moment is possible precisely at \(k-T=O(\log k)\) for randomized classical reads, and at \((k/2-T)_+=O(\sqrt{k\log k})\) for coherent reads. These are query costs for a supplied oracle of the literal row order. [Physical construction and native sign decoder](relative-readouts-on-frustrated-physical-grids.md)

## Decoding a common physical observable

Take \(k=j^2\) and let \(s=d^2\) be the least square at least \(\log_2(k+1)\). Tile the \(2jd\)-by-\(2jd\) vertex grid as before. Replicate each independent sign on its own \(d\)-by-\(d\) block of cells. The row counts, variable names, sign-independent matching observations and cell geometry are public. Each literal row at a specified position depends on at most one independent sign. Each sign has a known probe position with two distinct publicly computable row answers. Repetitions introduce no gauge interactions between two different signs at a single row address.

From a physical sample take the majority of the \(s\) opposite-corner readings in each block, breaking ties by a fixed rule. The preceding local theorem gives mistake probability at most \(2^{-40}\) per cell, conditioned on any prior cell readings. Each block fails with probability at most \(2^s (2^{-40})^{s/2}=2^{-19s}\). The same decoder \(D\) on the physical sample space therefore satisfies
\[
     P_\sigma(D=\sigma)\ge a_k:=1-k\,2^{-19s}
\]
for all \(2^k\) orders \(\sigma\). Here \(P_\sigma\) is the full physical law conditioned on the matchings. This argument covers both selector majorities.

Suppose a proposal for this decoded variable has probabilities \(q_\sigma(x)\le d_T q_*(x)\) for one normalized law independent of \(\sigma\). For an \(R\)-element menu allow each member its own \(q_{j,*}\) and any mixture weights depending on \(\sigma\). Cauchy–Schwarz on the physical event \(D=\sigma\) gives \(a_k^2/C_\sigma\le Q_\sigma(D=\sigma)\le d_T\sum_j q_{j,*}(\sigma)\). Thus some order satisfies
\[
       C_\sigma\ \ge\ \max\!\left(1,\frac{a_k^2\,2^k}{R d_T}\right).       \tag{1}
\]
This includes arbitrary randomized microscopic completions preserving the chosen readings. Conversely, whenever a proposal guesses the full layout with probability \(h\) on every input, drawing \(P_{\hat\sigma}\) at that guess gives \(Q_\sigma\ge hP_\sigma\) on the full space and \(C_\sigma\le 1/h\). Each guessed law is defined on the same named microscopic variables and can in principle be drawn by finite enumeration of its weights.

## Randomized classical reads

Simulate the algorithm on a uniform dummy signing with the same random coins. Conditional on those coins, fix the true transcript. At most \(T\) distinct layout bits affect its answers. A dummy assignment matching them produces that same transcript and output, including when the addresses or the stopping rule are adaptive. It does so with probability at least \(2^{-T}\). Integrating over the coins gives the common decoded law in (1) with \(d_T=2^T\).

For the upper bound read \(T\) distinct sign probes and guess the other bits fairly. With \(R'=2^b\le R\) menu members one may instead select the member named by \(b\) layout bits, read up to \(T\) more, and guess the remainder. The full cost is at most \(\max(1,2^{k-b-T})\). Taking \(b=\min(k,\lfloor\log_2R\rfloor)\) proves the classical assertion including polynomial menus.

## Coherent native row reads

Use the standard reversible oracle that XORs a fixed-length, padded binary encoding of the requested row into a response register. All initial information aside from the selected menu member is common. At address \(i\) the two possible response permutations are known. Their selection by one sign bit makes the block an operator of Fourier degree at most one in the unknown signs. Intervening gates are input-independent. Purify internal randomness and defer measurements, including adaptive control of later queries; branches stopping early can use dummy queries. The final pure state has the form
\[
          |\psi_\sigma\rangle
             =\sum_{|A|\le T}(-1)^{A\cdot\sigma}|v_A\rangle,
          \qquad d_T=\sum_{i=0}^T\binom{k}{i}.
\]
The expansion follows by multiplying signs, with repeated coordinates canceled. The states therefore lie in a fixed subspace of dimension \(d'\le d_T\), even with arbitrarily large work space. Its projector dominates every individual state density. Measuring its normalized projector with the output POVM gives a common law \(q_*\) with \(q_\sigma(x)\le d' q_*(x)\). This proves (1) for the literal row oracle. Protocols must return an unconditional output distribution; discarded retries count toward the stipulated query budget.

Conversely one native call implements the phase \((-1)^{\sigma_i}\) coherently for any addressed sign. Pick a binary coordinate on which its two probe answers differ. Prepare the response register in the corresponding Walsh character. The XOR answer multiplies that state by the requested phase times its known baseline phase. Undo the input-independent preparation and baseline. Controlled choices of sign and a dummy all-positive character work in the same call.

Prepare the uniform superposition over subsets \(A\subseteq[k]\) of size at most \(T\). In \(T\) calls apply the sign of every addressed element of \(A\), padding with dummy phases. Applying \(k\) Hadamards then gives amplitude \(\sqrt{d_T/2^k}\) at the true \(\sigma\). Its success probability attains \(h=d_T/2^k\) for every layout. This is van Dam's oracle interrogation applied to the actual native addresses. At \(T=\lceil k/2\rceil\) its correct branch alone gives full moment at most two. [Wim van Dam, FOCS 1998, arXiv v3](https://arxiv.org/abs/quant-ph/9805006)

The fraction \(d_T/2^k\) is the left tail of \({\rm Bin}(k,1/2)\). A deficit \(\omega(\sqrt{k\log k})\) below \(k/2\) makes that tail smaller than every inverse polynomial by the Chernoff bound. For deficit \(O(\sqrt{k\log k})\) a single bin has inverse-polynomial mass, by \(\binom{k}{T}\ge 2^{k H_2(T/k)}/(k+1)\) and the Taylor bound for binary entropy near \(1/2\). Above the median use the median bin. Equation (1) and the one-member construction yield the claimed polynomial threshold.

## Menu size and coherent queries together

Let \(R'=2^b\le\min(R,2^k)\) and \(m=k-b\). A linear subspace \(L\) of dimension \(m\) partitions all orders into \(R'\) cosets. On one supplied coset \(h+L\), Fourier characters in the Hamming ball that have the same restriction to \(L\) carry the same unknown phase after their \(h\)-phases are removed. Let \(v\) count the different restrictions. Select one representative subset of weight at most \(T\) per restriction. Uniform superposition over the \(v\) restrictions, the same \(T\) native phase queries, and a Fourier transform on the \(m\) coordinates of \(L\) guess every member of this coset with probability \(v/2^m\). Representatives can be computed from the coset design before the data queries.

For uniform \(L\), distinct characters have the same restriction with probability \((2^{k-m}-1)/(2^k-1)\le 2^{-m}\). Some \(L\) has at most \(d_T+d_T(d_T-1)2^{-m}\) ordered colliding pairs, including the diagonal. Cauchy–Schwarz on the fiber sizes gives \(v\ge d_T/[1+(d_T-1)2^{-m}]\). Use this one subspace for every coset. A fixed menu of coset algorithms, selected by the true coset, has
\[
       \max_\sigma C_\sigma\le 1+\frac{2^{k-b}-1}{d_T}.
\]
Together with (1) this prices arbitrary menu sizes and coherent budgets within a constant factor, even across the transition to bounded moment. For \(R=1\) the full-space Fourier construction gives the sharper \(2^k/d_T\). At \(T=0\) the same physical family consequently needs \(\Theta(2^k/B)\) common laws for worst-layout moment at most \(B\), \(1\le B\le2^k\). At nonintegral \(B\) one can use groups of size \(\lfloor B\rfloor\). The known-layout physical draw in these constructions now has expected-polynomial running time. For one member the required Fourier subset superposition can also be prepared in expected polynomial time before the first query. The general coset construction selects its restricted-character representatives by an existence argument. [Exact physical sampling at a guessed layout](full-known-order-sampling-on-frustrated-physical-grid-cells.md)

The checker implements the Walsh phase on two actual signed output-pin rows, compares every finite interrogation probability with an independent subset sum and enumerates small linear advice subspaces. It verifies 256 native phases, 1,792 interrogation outcomes, 90 finite subspace bounds with 10,308 Fourier probabilities and 11,859 outputs of adaptive randomized classical traces. It also forms 256 full reverse moments on finite noisy reports extended by a layout-dependent microscopic bit. The latter tests the transfer using a guessed law in a small exactly computable model. [Executable checks](../experiments/check_interrogating_relative_grid_orders.py)

    python3 -Bu experiments/check_interrogating_relative_grid_orders.py
