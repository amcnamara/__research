# Quantum access to warm clause-loss records

On the connected private-leaf XOR family, one coherent indexed query to the old word of each fresh warm record, together with its complete scalar clause loss, still requires exponentially many records to decide the cold first physical parity. The same bound holds if each fresh record supplies up to two specified old qubits and the entire coherent loss register of the positive-amplitude state. The algorithm may retain entangled memory, choose its next temperature or subsystem from earlier classical outcomes, and perform collective measurements. The lower bound permits individually chosen row weights in \([7/8,1]\).

Two coherent word-bit queries to the **same** record recover a ternary parity exactly. At a fixed warm weight \(7/8\), repeated observations recover every hidden sign with polynomially many records. Measuring three old qubits of each requested scope gives the same positive result. These models grant fresh local source access. They charge each new record and use no global preparation oracle. [Connected public scopes, hidden signs and cold physical separation](warm-scalar-loss-samples-with-local-pins.md)

## Joint control of the score and named packet failures

Write \(D\) for the known \(R\)-by-\(n\) matrix of proper ternary rows, \(b\) for the signing, \(Y=Dx+b\) for the vector of failed packets, and \(V=|Y|\) for total printed loss. All linear operations on bit vectors are binary. Each failed packet contributes one false printed clause. There are \(r\) core rows and \(L=\lfloor r/16\rfloor\) rows with private leaves, with \(R=r+L\) and \(m=4R\) printed clauses. At a chosen profile \(\eta_j\in[7/8,1]\), let \(X\) have mass proportional to \(\prod_j\eta_j^{Y_j}\) on old words. Put \(q_j=\eta_j/(1+\eta_j)\).

There is a fixed \(\kappa>0\) with the following uniform estimate. Choose at most two old sites \(S\) and any prescribed set \(F\) of at most \(\kappa r\) packet indices. The joint law
\[
                (X_S,\ Y_F,\ |Y_{\overline F}|)
\]
has total variation \(e^{-\Omega(r)}\) from independent fair old bits on \(S\), independent Bernoulli \(q_j\) failures on \(F\), and the sum of the other independent Bernoulli \(q_j\) failures.

For a row set \(A\), let \(\partial A\) be its binary sum of old-variable directions. The published counting bound gives, for every \(|S|\le2\),
\[
   \sum_{\varnothing\ne A:\ \partial A\subseteq S} t_*^{|A|}
         \le C e^{-cr},\qquad t_*=67/1000.
\]
Every such \(A\) also has linear size. This includes the private-leaf rows, since a relation using one needs both its leaves pinned and a core subset with boundary equal to its host. [Counting the low-support sums](warm-scalar-loss-samples-with-local-pins.md#making-the-whole-scalar-distribution-insensitive-to-the-signing)

Take \(\kappa\) smaller than the minimum relation-size fraction, \(1/32\), and \(c/(2\log(1/t_*))\). Under the uniform old word conditional on \(X_S=a\), the rows in \(F\) are independent fair bits. Further fixing \(Y_F=y\) selects an affine subspace. On it a character from rows \(A\subseteq\overline F\) survives averaging only when some \(B\subseteq F\) has \(\partial(A\cup B)\subseteq S\). For nonempty \(A\), the sum of its possible absolute expansion weights is therefore bounded by
\[
       t_*^{-|F|}C e^{-cr}\le C e^{-cr/2}.
\]
Here each \(A\) chooses its unique \(B\), and the unions for distinct \(A\) are distinct. The signs of the characters can depend on \(a,y,b\).

For \(|\theta|\le1/4096\) expand each unexposed row factor at \(z_j=\eta_j e^{i\theta}\). The ratio \(|(1-z_j)/(1+z_j)|\le t_*\) holds throughout the interval. The conditional uniform-subcube expectation of \(\prod_{j\notin F} z_j^{Y_j}\) therefore equals \(\prod_{j\notin F}[(1+z_j)/2]\) times \(1+O(e^{-cr/2})\). In particular the true warm probability of \(a,y\) is its independent-model probability times \(1+O(e^{-cr/2})\), by taking \(\theta=0\) in the conditional and unconditioned normalizers.

For larger \(|\theta|\le\pi\), at least \(L-|F|-1=\Omega(r)\) unexposed private-leaf rows retain a free leaf. They give independent Bernoulli \(q_j\) contributions to the conditional warm score and are independent of the rest. Their characteristic factors are bounded in modulus by the same fixed number below one on this region. The comparison sum of independent Bernoulli bits has the same decay. Fourier inversion on at most \(R+1\) score values now bounds the conditional total variation by \(e^{-\Omega(r)}\) uniformly for every \(a,y\). Weighting by their probabilities proves the joint estimate.

## The channel for one coherent indexed query

One oracle use on a fresh classical word acts by \(\lvert i,z\rangle\mapsto\lvert i,z\mathbin{\mathrm{xor}}X_i\rangle\). The scalar \(V\) may be given first. A sign-independent reference produces the sum of independent Bernoulli \(q_j\) failures and an unrelated uniform word for the bit oracle. For every input, including an entangled input and arbitrary score-dependent processing before the query, the trace-norm difference from this reference is \(e^{-\Omega(r)}\).

In the Fourier basis of the one-bit answer register, the oracle phase at address \((i,s)\) is \((-1)^{sX_i}\). At scalar reply \(v\), the block between \((i,s)\) and \((j,t)\) in the averaged output is the corresponding input block times
\[
       \mathbb E\big[{\bf1}_{V=v}(-1)^{sX_i+tX_j}\big].
\]
The input here is the normalized state produced from the common previous memory when told \(v\). The indicator supplies its probability. The sum over \(v\) of absolute coefficient differences from the reference is \(e^{-\Omega(r)}\) by the joint estimate on at most the two sites \(i,j\). Each such input block, even with a reference system, has trace norm at most one by the trace-norm contraction under multiplication by orthogonal projections. Summing over \(4n^2\) blocks preserves the exponential estimate. This directly allows a superposition over all addresses.

## Two local qubits and a coherent loss register

Consider the actual pure source record
\[
    |\Psi_b\rangle=\sum_x\sqrt{\Pr_b(X=x)}\,|x\rangle\,|V_b(x)\rangle .
\]
Retain a specified set \(S\) of at most two old qubits, retain the entire loss register, and trace out all other old qubits. A sign-independent reference state can be prepared by starting those \(|S|\) qubits in uniform superposition and \(R\) qubits in independent positive-amplitude Bernoulli \(q_j\) states. Compute their Hamming weight in a separate register. On old basis word \(a\), add the syndrome \(D_S a\) to the \(R\) qubits and discard them. Here \(D_S\) is \(D\) restricted to the selected columns. This gives an efficient source for the reference density matrix using only the scopes and the chosen weights.

To compare matrix entries fix two local words \(a,a'\), and let \(T\) be the support of \(D_S(a+a')\). At most 50 rows are in \(T\) since each old variable has at most 25 packet incidences. If the old bits on \(S\) change from \(a\) to \(a'\) with all outside bits fixed, then
\[
     V'=V+|T|-2|Y_T|,\qquad
     \sqrt{\frac{\Pr_b(X')}{\Pr_b(X)}}=
                 \prod_{j\in T}\eta_j^{(1-2Y_j)/2}.
\]
The matrix entry between \((a,v)\) and \((a',v')\) is the expectation of this ratio times the indicator of \(X_S=a,V=v,V'=v'\). The reference has the same formula with an independent fair \(a\) and independent failure bits, because its discarded syndrome agrees on the two branches exactly when their failure vectors differ on \(T\). The ratio is bounded by \((8/7)^{25}\). The joint estimate with \(F=T\) bounds the sum of the absolute entry differences over \(v,v'\) by \(e^{-\Omega(r)}\). Summing the at most 16 local pairs bounds the trace norm, since a matrix unit has trace norm one. This comparison includes coherences between different scalar losses.

## Decision, search and an upper bound with two queries

Replacing fresh independent records one by one changes the trace norm of any final state by at most their number times \(e^{-\Omega(r)}\). This uses contraction under arbitrary quantum operations, including those that produce the next classical weight profile or the next specified subsystem. Collective final measurements and entangled intermediate memory are allowed. For procedures of bounded expected record count on both promises, truncate at twelve times the larger mean and use Markov's inequality. A decision correct with probability \(2/3\) on each promise still has constant distinguishing advantage. Thus the expected worst-promise record count is exponential for the cold physical first parity or additive \(6m\)-bit estimation of the cold log partition. The two promised signings, the physical odds, and the active-sector target event are those of the scalar construction.

At polynomial record budgets a measured list of polynomially many old candidate words under the reference is independent of a random consistent signing. The same translation bound as for scalar sampling gives some consistent signing with exponentially small probability that even one candidate passes. The trace-norm comparisons transfer this to either genuine record model. Arbitrary later sign-informed selection and physical completion retaining a listed word have exponentially large full reverse second moment. [Physical event and translation estimate](warm-scalar-loss-samples-with-local-pins.md#cold-precision-native-word-generation-and-the-third-pin)

Conversely, query the first two sites of one ternary row in equal address superposition with a minus-state answer bit. Interference in the sum/difference basis returns their parity exactly. Query the third bit on the same word and add it. Three computational-basis measurements at the specified sites of a fresh quantum state return that same row parity. At constant \(\eta_j=7/8\), the joint estimate for one failure gives probability \(8/15+O(e^{-\Omega(r)})\) that the observed parity equals the hidden sign. With \(O(\log(R/\delta))\) independent records per row, majority recovers all signs with failure probability at most \(\delta\). Gaussian elimination then decides the stated promise and supplies a perfect word on YES. The computation of arbitrary recovered coset weight enumerators is separate.

## Exact hiding of native witnesses at every temperature on a tree

A connected, bounded-occurrence control gives identical observations at every temperature, even with labelled failures supplied. Use any rooted full binary tree with \(r\) internal nodes and one old bit per node. At each internal node print the ternary equation on that node and its two children, again using four clauses. Every signing is consistent since the leaf bits may be chosen freely and the internal bits solved upward. The kernel consists of the words assigning to each node the parity of its descendant leaves. These descendant sets are nonempty and pairwise distinct. Their indicator vectors are therefore linearly independent in every pair, so the kernel projects onto *all* bit patterns at any two specified sites.

Grant any common joint nonnegative weight on the entire failure vector, including hard restrictions of positive total mass. Attach any common quantum state depending on that vector as an additional register. Given two signings and \(S\) with \(|S|\le2\), solve \(Du=b+b'\) and adjust \(u\) by a kernel word so that \(u_S=0\). Translating the full record by \(X^u\) on the old variables takes one signing to the other and acts only on discarded old qubits. Their retained quantum states are exactly equal. For one indexed query to a classical word, each address-pair coefficient is likewise identical even conditional on the full labelled failure vector, since the raw pair is conditionally uniform by the same kernel projection. An arbitrary failure-dependent register in this classical-word model has the same block coefficients after averaging. Unlimited fresh observations in either model give no signing information on this tree.

For a uniform signing and a fixed candidate word the loss is \(\operatorname{Bin}(r,1/2)\). The native passing probability at \(m/16=r/4\) is at most \(2^{-r[1-H_2(1/4)]}\). Polynomial lists and arbitrary microscopic lifts retaining a candidate again give exponential full physical moment on some YES signing. This last result concerns native word generation. All signs in this tree family are YES. If the labelled failure bits are returned, two coherent word queries recover a specified sign exactly by adding its observed failure bit to the measured ternary parity.

The checker constructs the literal partial traces and compares all off-diagonal entries with the failure-flip formula. It verifies 343 reduced matrices, 343 one-query phase coefficients, 1,664 exact two-query parities and 464 all-temperature tree records, including nonproduct weights with hard zeros. [Rational matrix and oracle controls](../experiments/quantum_access_to_warm_loss_records.py)

    python3 -B experiments/quantum_access_to_warm_loss_records.py
