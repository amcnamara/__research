# Warm samples of total clause loss with local pins

There are connected proper ternary CNFs with public scopes and hidden signs on which exponentially many warm **scalar loss samples** are necessary to decide the cold first physical parity. A query fixes any zero, one or two old variables, chooses any \(\eta\in[7/8,1]\), and receives the total clause loss \(V(x)\) of a fresh word with probability proportional to \(\eta^{V(x)}\) on that subcube. The sample reports just this integer. The choice of pins, their values and the temperature can depend on every earlier reply. All pairs of signings on the constructed scopes have one-query total variation \(e^{-\Omega(m)}\), uniformly in the query, where \(m\) counts printed clauses.

On the same scopes a consistent signing and a signing of minimum loss \(>m/16\) have cold \(\log_2 Z\) separated by more than \(12m\) at \(\eta=2^{-256}\). Their first physical parities favor opposite values with exponentially small error. Thus additive \(6m\) cold estimation requires exponentially many such samples in the worst case. At **three** chosen pins, polynomially many scalar samples at \(\eta=1\) recover all signs and decide the promise. The construction has linear character-interface width in every term order. It extends the degree-24 incidence ensemble used for exact low-order packet data. [Original packet construction](uniform-packet-failures-on-redundant-xor-clauses.md) · [Physical first-bit comparison](finite-clause-penalties-on-neutral-path-parities.md)

## Sparse ternary rows that remain independent after two pins

Start with \(M\) labeled equations, a multiple of 24, and three classes of \(M/24\) variables each. Independently in each class distribute the equation labels uniformly into bins of size 24. Each equation uses its three assigned variables. For a set \(A\) of rows, let \(\partial A\) be the support of their binary sum. Put
\[
                  d=\lfloor M/8192\rfloor,\qquad t_*=67/1000.
\]
With probability tending to one the following statements hold.

1. No set of 3 through \(d\) rows has \(|\partial A|\le2\). At most \(O(\log M)\) pairs have this property.
2. For some absolute \(c>0\),
   \[
       \sum_{|A|>d,\ |\partial A|\le2} t_*^{|A|}\ \le\ e^{-cM}.       \tag{1}
   \]

Here are counting details including the small positive radius used in (1). For \(h=|A|\) and \(|\partial A|\le2\), the number of distinct neighbors of \(A\) is at most \(v=\lfloor(3h+2)/2\rfloor\). For a specified union of \(v\) bins, the probability all incidences land there is at most \((v/(M/8))^{3h}\). This uses sampling without replacement in each class and the arithmetic-geometric mean across the three classes. For \(3\le h\le\sqrt M\) the expected number is bounded by
\[
     \binom Mh\binom{M/8}v(8v/M)^{3h}
        \le [C(h/M)^{1/6}]^h .
\]
Indeed \(v\le2h\), and \(2h-v\ge h/2-1\ge h/6\). The sum tends to zero. Two rows have \(|\partial A|\le2\) only if they share at least two bins. Their expected count is at most \(3\binom M2(23/(M-1))^2=O(1)\).

For larger \(h\), put \(\alpha=h/M\). If \(|\partial A|\le2\), all but at most two of the \(3h\) row incidences can be paired within equal bins in their respective classes. Choose the exceptional positions in polynomially many ways. For \(l\) remaining positions in any one class, there are \((l-1)!!\le\operatorname{poly}(M)(l/e)^{l/2}\) pairings when \(l\) is even, by the factorial formula. Reveal the slots of each pair consecutively. The conditional probability the second slot has the specified bin of its mate is at most \(24/(M-h)\). The three classes are independent. Multiplying by \(\binom Mh t^h\), and replacing each \(l=h-O(1)\) by \(h\) at polynomial cost, gives
\[
   \mathbb E\sum_{|A|=h,\ |\partial A|\le2} t^h
       \ \le\ \operatorname{poly}(M)
        \left[t\sqrt{\frac{24^3\alpha}{e(1-\alpha)^3}}\right]^h .    \tag{2}
\]
This estimate is used only through \(\alpha=1/28\). At \(t=1\), \(\alpha\le1/8192\), the bracket is below \(4/5\). Summing from \(\sqrt M\) completes the first claim. At \(t=t_*\), \(\alpha\le1/28\), its square is at most \(3519376/3796875<1\), using \(e>8/3\). This bounds the portion of (1) with \(d<h\le M/28\) exponentially in \(M\).

For \(1/28\le\alpha\le1/2\), put \(y=\alpha/(1-\alpha)\). In one class the even-occupancy generating polynomial per bin is \(E(y)=((1+y)^{24}+(1-y)^{24})/2\). The odd polynomial is at most \(E(y)\). After choosing up to two exceptional bins across the three classes, the probability of the required bin parities in each class is at most \(E(y)^{M/24}y^{-h}/\binom Mh\). The binomial probability of \(h\) under parameter \(\alpha=h/M\) is at least \(1/(M+1)\) since \(h\) is a mode. With \(\binom Mh t^h\le(1+t)^M\), the expected weighted count is at most
\[
  \operatorname{poly}(M)(1+t)^M
       \left[\frac{1+(1-2\alpha)^{24}}{2}\right]^{M/8}.
\]
The exact rational bound \((1+t_*)^8(1+(13/14)^{24})/2<1\) handles this interval. Above \(M/2\), the total weighted count is at most \(2^M t_*^{M/2}\), again exponentially small. Summing and applying Markov's inequality proves (1).

Delete both rows of each exceptional pair. Each singleton has support three. All remaining nonempty sets of at most \(d\) rows have support at least three. Take a connected component with \(r>d\) rows. Such a component exists because otherwise the rows of each component would be independent, and the components together would require at least \(M-O(\log M)\) distinct columns. There are only \(M/8\). The number \(n_0\) of columns in the chosen component satisfies
\[
              r/8\le n_0\le(r+O(\log M))/8\le9r/64
\]
for large \(M\). Every such column had degree 24 in the initial ensemble and has lost only incidences with deleted rows. The component inherits (1), as well as \(r=\Theta(M)\).

## Making the whole scalar distribution insensitive to the signing

Attach \(L=\lfloor r/16\rfloor\) further ternary equations, each with a distinct core variable and two private leaves. There are enough core variables. Write \(R=r+L\). Encode each equation by its four forbidden corners, giving \(m=4R\) proper clauses. A violated equation contributes exactly one unit to native loss. The incidence graph is connected and each old variable has at most 100 printed occurrences. Every individual packet sign may be chosen independently.

Fix any requested pins \(I\), \(|I|\le2\), and their word \(v\). For a complex \(z\) define the uniform-subcube average \(F_b(z)=\mathbb E[z^{V_b(x)}\mid x_I=v]\). Writing \(u=(1-z)/(1+z)\), expansion of one factor per equation gives
\[
 F_b(z)=\left(\frac{1+z}{2}\right)^R
    \sum_{A:\,\partial A\subseteq I}
         (-1)^{\sum_{i\in A} b_i+\langle\partial A,v\rangle}u^{|A|}.
                                                                    \tag{3}
\]
The empty set contributes one. A contributing nonempty set without a new row has \(|\partial A|\le2\) in the core. With a new row it must use both pins on that row's private leaves and can contain no other new row. The core subset must then have boundary equal to that row's host singleton. Thus the absolute correction in (3) for \(|u|\le t_*\) is at most \((1+t_*)e^{-cM}\), uniformly over pins and signs.

At \(\eta\in[7/8,1]\), the characteristic function of the warm scalar reply is \(F_b(\eta e^{i\theta})/F_b(\eta)\). If \(|\theta|\le1/4096\), then
\[
    |u|\le\frac{1/8+1/4096}{15/8-1/4096}=\frac{513}{7679}<t_* .
\]
Both numerator and denominator in (3) have exponentially small relative correction to the displayed prefactor. Since \(|1+\eta e^{i\theta}|\le1+\eta\), the characteristic functions of any two signings differ by \(e^{-\Omega(r)}\) on this interval.

For \(1/4096\le|\theta|\le\pi\), at least \(L-1\) new rows retain a free private leaf. Under the uniform subcube their failure bits are independent fair bits jointly independent of the remaining loss. This follows by summing one private leaf in each row conditional on all other variables. Multiplication by \(\eta^V\) makes these independent Bernoulli bits of parameter \(\eta/(1+\eta)\). Each therefore contributes a characteristic factor of squared modulus
\[
           1-\frac{4\eta}{(1+\eta)^2}\sin^2(\theta/2)
\]
bounded uniformly below one in absolute modulus on the indicated closed region. Each full characteristic function has modulus \(e^{-\Omega(r)}\) there. Fourier inversion on the integers now bounds every loss-probability difference by \(e^{-\Omega(r)}\). There are only \(R+1\) values, proving the total-variation claim for the *entire* scalar reply, including its extreme bins and its parity.

## Cold precision, native word generation and the third pin

The component's binary image has at most \(2^{9r/64}\) words. A Hamming ball of radius \(9r/32\) occupies at most \(2^{H_2(9/32)r}\) words, where \(H_2(9/32)<55/64\) follows from \(9^{18}23^{46}>2^{265}\). There is a signing of core distance \(>9r/32>(r+L)/4=m/16\). The zero signing is consistent. The new rows can always be satisfied for fixed core variables. At cold penalty \(2^{-256}\) the unnormalized partition \(Z\) is at least one on YES and at most \(2^{n-16m}\le2^{-13m}\) on NO, where \(n=n_0+2L\le3m\). These intervals separate additive \(6m\)-bit estimates of \(\log_2 Z\).

The direct neutral construction has \(p=5m+4\), \(K<36p\) and reference first-bit odds \(2^{-p}+2^p Z\). Its physical odds differ by at most the factor \(B=2^{K/200}\) in either direction. Thus the wrong parity has odds below \(2^{-4p/5}\) on both promises for all large \(m\). The full-cube character directions of the loss are precisely the distinct ternary rows. In any order of the core directions, partition the order into consecutive groups of at most \(d\) rows. These groups are independent internally. The sum of their ranks exceeds the rank of their union by at least \(r-n_0\). Each rank loss on adding a group is at most the prefix/suffix intersection dimension at its preceding cut. There are at most \(\lceil r/d\rceil=O(1)\) groups. Some cut therefore has dimension \(\Omega(r)\). Inserting the private-leaf rows keeps both core spans at that cut. [Meaning of the character-interface width](sampling-verified-words-across-residual-character-cuts.md)

Couple two adaptive procedures with the same private randomness while their replies agree. At each such prefix the next disagreement probability is at most \(e^{-c' r}\), uniformly in the chosen pins and temperature. Even with random stopping, the probability of disagreement by the stopping time on the first signing is at most \(e^{-c'r}\) times its expected number of queries, by summing over the prefixes at which a query is made. A decision correct with probability \(2/3\) on each of the two promised inputs needs disagreement probability at least \(1/3\). This gives the stated exponential work bound.

There is also a full physical sampler obstruction. Choose a uniform core word \(u\) and the consistent signing \(b_{\mathrm{core}}=D u\), with fixed new-row signs. For any proposed old word independent of \(u\), its expected core loss is \(r/2\). Changing the \(j\)-th independent bit of \(u\) changes that loss by at most its degree \(d_j\), and \(\sum d_j^2\le24\sum d_j=72r\). Bounded differences give probability \(e^{-\Omega(r)}\) of total loss below \(m/16\). Generate polynomially many candidates using the scalar replies of the zero signing as reference, then couple the replies of the chosen consistent signing. The preceding transcript bound and a union bound give some consistent signing with probability \(e^{-\Omega(r)}\) that even one candidate passes. Subsequent use of the full signs to select a candidate and complete its microscopic variables is allowed if its old word is retained. The physical target puts probability \(1-e^{-\Omega(m)}\) on an active switch-one word with loss below \(m/16\). The opposite mass relative to a perfect active word is at most \(B(2^{-p}+2^{-2p}+2^{n-16m})\) by the same pointwise physical comparison. Cauchy–Schwarz on this event gives full reverse second moment \(e^{\Omega(m)}\). [Related translation argument for exact joint failure summaries](uniform-packet-failures-on-redundant-xor-clauses.md)

With three pins at \(\eta=1\), fix exactly the three variables of row \(j\) to zero. Every other row has at least one free variable because all scopes are distinct. The conditional scalar mean is \((R-1)/2+b_j\). Only this scalar is needed. The loss lies in \([0,R]\), so \(O(R^2\log(R/\delta))\) independent replies per row estimate all signs to error probability \(\delta\) by Hoeffding's inequality. Solving the recovered linear equations decides the promise and supplies a perfect old word on YES. On this family even \(O(R\log(R/\delta))\) samples per row suffice by bounded differences on all free variables of the independent draws, since the sum of squared variable degrees is \(O(R)\). This positive result concerns the promise decision and native witness. Counting an arbitrary recovered coset weight enumerator is a separate computation.

The finite control uses the 35 triples \(\{a,b,a\mathbin{\mathrm{xor}}b\}\) on the nonzero four-bit vectors, in increasing lexicographic order, and two private-leaf rows. The nonzero core signing \(\mathtt{0x7AEA7B96F}\) has minimum loss 10 against 148 printed clauses. The floor of the cold log-partition separation is 2,555 bits. The checker verifies the physical odds signs, 1,161 pinned Fourier identities, 2,169 exact warm laws and 592 three-pin means. Its maximum finite total variation at \(\eta=7/8\) is about 0.2683. The exponential estimate above uses the growing ensemble. [Exact histogram checker](../experiments/scalar_loss_samples_with_local_pins.py)

    python3 -B experiments/scalar_loss_samples_with_local_pins.py

## The regular instance without private leaves

On the original degree-24 tripartite matrix, with all \(M\) equations retained, the same warm interval and two-pin lower bound hold for a class of signings of codimension \(O(\log M)\). It contains both a consistent signing and a signing at distance \(>9M/32\) from the image. This version needs the signs to agree on their total parity. Every column has even degree, so the parity of a *single scalar reply* gives the total sign parity exactly, at any temperature or pinning.

Choose an ensemble member satisfying the two counting bounds above, connected, and having no identical triple. Identical triples have expected count \(O(1/M)\). For connectivity, a union of components on \(h\) rows must use \(h/24\) variables in each part. Its expected number is
\[
    \binom{M/24}{h/24}^{3}\binom Mh^{-2}
       \le\binom Mh^{-15/8}.
\]
The inequality follows by choosing equal numbers from 24 disjoint sets of \(M/24\) labels. Summing over positive multiples of 24 through \(M/2\) gives \(o(1)\).

Impose even total signing and \(b_i=b_j\) for each of the \(O(\log M)\) exceptional row pairs with boundary of size two. For any specified pins of size at most two, at most one exceptional pair contributes to (3). Two disjoint pairs with the same boundary would give four rows of boundary zero. Two overlapping ones would give two identical triples. Thus the low-degree part of (3) is \(1+\sigma u^2\) with \(\sigma\in\{-1,0,1\}\) fixed by the chosen pins throughout the class. All other terms have exponentially small absolute sum for \(|u|\le t_*\) by (1). At real \(z=\eta\) the low-degree factor is at least \(1-t_*^2\). Comparing normalized characteristic functions near zero now gives an exponentially small difference as in the private-leaf proof. Even total signing gives \(\phi(\theta+\pi)=\phi(\theta)\), so the estimate covers the neighborhoods of both endpoints of \([-\pi,\pi]\).

To control the remaining angles, use stars centered on the first variable class. Except for \(O(\log M)\) centers, the 24 rows at a center have 24 distinct neighbors in each of the two other classes. Each exception supplies an exceptional pair. A greedy packing yields \(\Omega(M)\) such stars with disjoint sets of 48 neighbors, since each neighbor belongs to at most 24 centers. Remove the at most two packed stars meeting a pin. Conditional on all variables in the other two classes, first-class centers are independent under the warmed law, including the remaining hard pins. At a free center its possible loss contributions are \(j\) and \(24-j\). Call the star good if these are 11 and 13 in some order. The probability of the less likely choice at a good star is \(\eta^2/(1+\eta^2)\). Its conditional characteristic factor has squared modulus
\[
              1-\frac{4\eta^2}{(1+\eta^2)^2}\sin^2\theta .
\]
On \(1/4096\le|\theta|\le\pi-1/4096\), its modulus is at most a fixed \(\alpha<1\) uniformly for \(\eta\in[7/8,1]\).

Fix all other second- and third-class variables. In the warm marginal on the 48 neighbors at a packed center, every specific assignment has probability at least \(s=2^{-48}(7/8)^{48\cdot24}>0\). For fixed first-class bits the ratio of the smallest to largest weight is at least \((7/8)^{48\cdot24}\), since at most \(48\cdot24\) incident row weights can change. Summing first-class bits with their pins preserves the same pointwise ratio. For every signing some assignment makes this star good, by using its 24 distinct third-class variables to set its \(j\) to 11. The good probability therefore stays at least \(s\) conditional on earlier good flags for disjoint neighbor sets. If \(G\) counts good packed stars, then \(\mathbb E[\alpha^G]\le(1-s(1-\alpha))^{\Omega(M)}\). Taking conditional characteristic functions first and then averaging proves exponential decay throughout the remaining angles. This estimate retains the selected temperature in the actual law on the neighbors.

The allowed sign subspace has size \(2^{M-O(\log M)}\). The same volume calculation supplies its far signing since the image has dimension at most \(M/8\). For the retained-word conclusion choose a uniform old word subject to the at most \(O(\log M)\) parity constraints that make its image obey the exceptional-pair conditions. Conditioning costs at most \(2^{O(\log M)}\) in the bounded-differences tail, and even total parity is automatic. Thus the adaptive-query, physical first-bit and full moment bounds also apply to the unpadded degree-96 CNF. Here \(m=4M\). The all-signs result above uses the added private-leaf equations.

The regular checker verifies deterministic reply parity on 1,353 pinned subcubes of the 120-row fixture from the packet construction. Its even NO signing has minimum 40 and changing one sign gives odd minimum 41. On two intersecting degree-four stars it sums 6,144 conditional centers and checks 3,072 attained squared moduli under three rational temperatures. [Unpadded checker](../experiments/unpadded_scalar_loss_parity.py)

    python3 -B experiments/unpadded_scalar_loss_parity.py
