# Hidden population symmetry and the ordinary literal majority

Let \(V\) count failures in \(m\) proper signed ternary clauses, with multiplicity, and let \(v=\min_x V(x)\). Suppose some partition of the used sites has minimum class size \(L\). In some sitewise sign gauge let \(\bar V\) average \(V\) over independent, uniform within-class permutations. Put \(E=\|V-\bar V\|_\infty\). The algorithms receive just the signed input or its registered reprint. They use neither the partition nor the gauges.

For fixed powers \(L\ge m^\alpha,\ E/m\le\kappa m^{-\nu}\), with \(0\le\alpha\le1,\ \nu\ge0,\ \kappa>0\), the following results hold.

| Task | Deterministic polynomial algorithm | SAT reduction |
| --- | --- | --- |
| Return a named word of loss strictly below \(3m/32\) on every YES | \(\alpha>1/3,\ \alpha+2\nu>1\) | \(\alpha<1/3\) or \(\alpha+2\nu<1\) |
| Estimate the unpinned wrong-parity-row mean within \(2^{-22}\) on either registered side-thirteen print, on every proper input | \(\alpha>1/2,\ \alpha+2\nu>1\) | \(\alpha<1/2\) or \(\alpha+2\nu<1\) |

Below the vertical thresholds the reductions are deterministic with \(E=0\). Below the sloped line a uniform randomized reduction retains the original old YES and NO gaps, even with all class labels and signs supplied. For all-input physical estimation a deterministic sparse lift now covers the entire strict lower region. Its NO loss is sufficient for the physical readout. For fixed positive fractional error there is also a deterministic full-gap reduction for every \(\alpha<1\). These strict-power bounds leave equality cases. Small enough constants on the sloped line suffice above the respective orbit-size threshold. A three-class example there defeats both the direct majority word and the cubic-mass certificate for larger constants. The complexity of the entire equality line does not follow from this example. A uniform bounded-error quantum solver on a hard region puts SAT in BQP, which would give \(P=NP\) under the external premise \(P=\mathrm{BQP}\). [Deterministic shrinking-error physical reduction](deterministic-shrinking-error-clone-tables-for-the-unpinned-mean.md) · [Exact-symmetry reductions](two-class-size-thresholds-for-signed-ternary-loss.md) · [Physical calibration](positive-wire-contraction-for-the-unpinned-robust-row-mean.md)

## A coefficient estimate from pointwise error

Use spins \(s_i=(-1)^{x_i}\) and write \(8V=m+\sum_{I\ne\varnothing}a_I s_I\). Define \(P=8(V-\bar V)=\sum e_I s_I\) and \(R_i^2=\sum_{I\ni i}e_I^2\). Then
\[
                        \sum_i R_i\le216\|P\|_\infty\le1728E.          \tag{1}
\]
To prove it, include each site independently in \(U\) with probability \(1/2\). For fixed signs \(x\) on \(U\) and \(y\) off \(U\), evaluate \(F(t)=P(tx,y)\). Multilinear interpolation bounds its absolute value on \([-1,1]\) by the Boolean sup norm. Its odd part \(o(t)=(F(t)-F(-t))/2\) obeys \(F'(0)=(8o(1/2)-o(1))/3\), since its only possible powers are one and three. This derivative is \(\sum_{i\in U}x_i h_i(y)\), with \(h_i\) consisting of the terms whose intersection with \(U\) is exactly \(\{i\}\), after stripping off \(s_i\). Maximizing over \(x\) gives \(\sum_{i\in U}|h_i(y)|\le3\|P\|_\infty\).

For a multilinear polynomial \(f\) of degree \(k\) on independent fair signs, \(\|f\|_4\le 3^{k/2}\|f\|_2\). Indeed split \(f=A+xB\), average its fourth power over \(x\), and apply Cauchy to the mixed term. Induction bounds the three terms by \(3^{2k}\) times \(\|A\|_2^4,\ 2\|A\|_2^2\|B\|_2^2,\ \|B\|_2^4/9\), respectively. Hölder interpolation for \(k\le2\) gives \(\mathbb E|h_i|\ge\|h_i\|_2/9\). Its squared norm is \(W_i=\sum_{I\cap U=\{i\}}e_I^2\) for \(i\in U\), and take \(W_i=0\) otherwise. Each term survives with probability \(2^{-|I|}\ge1/8\). Thus \(\mathbb E\sqrt{W_i}\ge\mathbb E W_i/R_i\ge R_i/8\) when \(R_i>0\). This proves (1). The degree-two fourth-moment estimate is the classical Bonami inequality. [O'Donnell, *Analysis of Boolean Functions*, chapter 9](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf)

## Few sites can change little total loss

If two words differ only on a set \(H\) of \(h\) names, their losses differ by at most
\[
 A_H=\min\{m,\,2E+3mh/L\},\qquad A_\varnothing=0.                 \tag{2}
\]
Couple their signed permutations using the same permutation of each class. A row can change only when at least one of its three preimages hits \(H\). Each has probability at most \(h/L\). More precisely \(h/L\) may be replaced by \(\max_C |H\cap C|/|C|\). Apply the pointwise approximation at the two words.

Choose \(H\) as the sites occurring in more than \(\Delta\) rows. Then \(h\le3m/\Delta\). For a cubic scope the signed coefficient of \(\bar V\), in the normalization \(8\bar V\), is a signed average of the original coefficients on its orbit. The orbit contains at least \(\binom L3\) scopes for \(L\ge5\). The other two patterns have sizes at least \(L\binom L2\) and \(L^3\). As the total absolute cubic mass is at most \(m\), if \(\binom L3\ge2m\) every averaged cubic coefficient has magnitude at most \(1/2\). Each nonzero integer original coefficient therefore has \(|a_I|\le2|e_I|\). For quadratic scopes the same conclusion follows from \(\binom L2\ge6m\) and total absolute mass at most \(3m\).

Let \(T_3\) be the absolute cubic mass touching at least one site outside \(H\). Write \(T_{\ge2}\) for its nonlinear analogue, including quadratic terms. A low-occurrence site meets at most \(\Delta\) original cubics and at most \(3\Delta\) original nonlinear terms. Cauchy and (1) give, under the respective orbit conditions,
\[
             T_3\le3456E\sqrt{\Delta},\qquad
             T_{\ge2}\le3456E\sqrt{3\Delta}.                         \tag{3}
\]
A term with only one low-occurrence name is charged once. Its other names can have arbitrarily high degree.

Let \(D=\sum_{|I|=3}|a_I|\). Randomize the bits in \(H\) uniformly in a minimizing word. Its expected loss is at most \(v+A_H\), and every original row contained in \(H\) fails with probability \(1/8\) because its three names are distinct. The number of contained rows bounds all their absolute cubic mass. Hence
\[
                        D\le T_3+8(v+A_H).                            \tag{4}
\]
Let \(w\) set each named bit to one when its positive occurrences outnumber its negative occurrences, and to zero otherwise. Start with a minimizing word, set its \(H\) bits to \(w\) at cost at most \(A_H\), then set all low bits to \(w\). Every unary term decreases or stays equal. Only nonlinear terms touching a low bit can increase, by at most \(2|a_I|/8\) each. Thus on **every** input
\[
                        0\le V(w)-v\le A_H+T_{\ge2}/4.               \tag{5}
\]
Equations (2), (4), (5) also work with directly measured low-touch masses for any chosen set \(H\), including all incidence-sorted prefixes. This gives a computable interval for \(v\) from numerical bounds \(L,E\), without learning the partition.

Choose \(1-\alpha<\zeta<\min(1,2\nu)\), allowing an interior positive choice in the stated strict regions, and \(\Delta\) of order \(m^\zeta\). Equations (2) and (3) give \(o(m)\). On YES equation (4) forces \(D/m=o(1)\). Pairing the opposite-parity false corners and using the finite mixed not-all-equal constructor returns a verified strict pass for \(D/m\le0.6148161360\ldots\). The new criterion can conservatively stop at \(D/m\le1/2\). In the second region (5) eventually gives \(V(w)-v\le2^{-18}m\). With the actual row count \(s\) and gate count \(G\), return
\[
           (4G+2V(w))/s+(m+4V(w)/3)/(497s)+2^{-124}.
\]
The established calibration gives the requested \(2^{-22}\) accuracy. Both constructors read the real signed input. The numbered reprint has a direct inverse, and the unsigned microscopic inverse can supply the same old formula up to a renaming. [Mixed constructor](uncanceled-cubic-mass-at-the-original-signed-clause-verifier.md) · [Calibration and numbered inverse](positive-wire-contraction-for-the-unpinned-robust-row-mean.md) · [Unsigned inverse](reading-the-old-signed-formula-from-unsigned-robust-clauses.md)

The finite-size wrapper tests (2)–(5) with \(L=\lfloor m^\alpha\rfloor,\ E=\kappa m/\lfloor m^\nu\rfloor\) and dyadic \(\Delta\le2m\). If the size test fails, an exact finite search is available after cheaper scored candidates. For each fixed admissible triple of rational parameters this fallback is confined to a finite, computable initial range, so runtime is polynomial even off promise. Each finite-size inequality uses integer arithmetic. Fixed real exponents in an open sufficient region can be weakened to fixed rational ones. On the sloped equality line choose \(\Delta\) a large fixed multiple of \(m/L\), then take \((E/m)\sqrt{m/L}\) sufficiently small, also bounding \(E/m\) itself if \(L>m\). The same estimates give the respective fixed accuracy. [Finite constructors](../experiments/hidden_population_symmetry_and_literal_majority.py)

## The converse with approximate symmetry

Start with the proper ternary perfect-completeness E3SAT gap. Take its NO loss at least \((1/8-1/128)m\), allowing a further \(1/128\) slack for obtaining a connected source when desired. Repeat each original clause a fixed number of times before joining components with one always-extendible clause per link. [Håstad, Theorem 6.5, JACM 2001](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf) · [Proper factor-graph source](one-common-physical-coefficient-table-for-each-sat-input-size.md)

Replace each logical site by \(L\) clones. For each source row print its three positions on the same table of \(h\) independent uniform matchings \((i,\sigma_r(i),\tau_r(i))\), appending an identity matching and one cyclic matching \((i,i+1,i)\) if connectivity is required. The identity layers copy the entire connected source and the cyclic row in any one original clause connects consecutive layers. Every clone has its logical site's two signed occurrence counts multiplied by the same factor. For every named word, its exact orbit-averaged loss is the table size times the expected logical loss obtained by choosing one uniform clone per logical site, independently. Properness makes this true for mixed assignments, repeated signs and shared variables.

For any three false sets \(A,B,C\subseteq[L]\), count matching triples in \(A\times B\times C\). Its mean before the two connecting rows is \(hL\,|A||B||C|/L^3\). Expose both permutations of each round one image at a time. Two possible revealed values have completions coupled by transposing the two images, changing the total count by at most two. Azuma on at most \(2hL\) reveals bounds a deviation of \(\eta hL\) by \(2\exp(-\eta^2 hL/16)\). A union over the \(2^{3L}\) boxes controls every signing and every logical row of every logical formula using that table. Connecting rows add at most \(2/(h+2)\) fractional discrepancy. Thus for \(h\) a sufficiently large multiple of \(1/\epsilon^2\) the table has box discrepancy at most \(\epsilon\) with probability \(1-\exp(-\Omega(L))\). This yields \(E\le\epsilon M\) for the printed count \(M\). On YES a uniform clone assignment attains zero. On NO every word loses at least the original fractional gap minus \(\epsilon\), hence at least \(3/32\) for \(\epsilon\le1/128\). The ordinary verifier itself checks the output. The same gap separates the calibrated physical means on the original prints. [Physical gap readout](two-class-size-thresholds-for-signed-ternary-loss.md)

When \(\alpha+2\nu<1\), choose integers \(a,b>0\) with \(b/(1+a+b)>\alpha,\ a/(1+a+b)>2\nu\). Such choices follow by approximating two interior fractions of sum less than one and scaling toward sum one. Take \(L=m^b,\ h=m^a,\ M=mL(h+2)\) and \(\epsilon=\min(1/128,\kappa M^{-\nu})\). For all large inputs \(h\epsilon^2\) exceeds any prescribed constant and \(L\ge M^\alpha\). Small sizes are finite. The reduction is polynomial, uses public independent randomness, and a fixed good table works for all base inputs of a given size. Its uniform randomized guarantee suffices for the BQP implication by amplification. A deterministic polynomial solver here would put SAT in BPP through this reduction. The exact-symmetry reductions below the separate vertical thresholds already give deterministic hardness there. [Exact reductions](two-class-size-thresholds-for-signed-ternary-loss.md)

For any **fixed** positive discrepancy tolerance one can use an explicit table. Use a square torus of \(L\) clones, take a uniform center \(v\), and take two independent \(k\)-step lazy Margulis–Gabber–Galil walks out of \(v\). Print the two endpoints and center in their corresponding positions with all walk multiplicities. The lazy kernel's nonconstant \(L^2\) norm is at most \(\lambda=(1+5\sqrt2/8)/2<0.943\). For a box, telescope
\(\mathbb E[(P^k1_A)(v)1_B(v)(P^k1_C)(v)]-\mu_A\mu_B\mu_C\)
on its two outer factors. Cauchy–Schwarz and bounded indicators give magnitude at most \(2\lambda^k\). Fix \(k\) for the required error. The \(16^{2k}L\) triples per logical clause preserve uniform marginals. The lazy walks include identity layers and all generating edges, so a connected source lifts to a connected print for \(k\ge1\). With \(L\) a sufficiently large fixed power of the source size squared, every \(\alpha<1\) is attained. The fixed table constant can be very large. [Gabber and Galil, JCSS 1981](https://doi.org/10.1016/0022-0000%2881%2990040-4) · [Explicit generators and formal spectral bound](https://devel.isa-afp.org/thys/Expander_Graphs/Expander_Graphs_MGG.html)

## A passing boundary and a failing literal rule

Use the triple \((a,b,c)\) once and two copies of each of \((a,\neg b,\neg c),(\neg a,b,\neg c),(\neg a,\neg b,c)\). All forbidden corners have even parity. Each site has three positive and four negative occurrences. The all-one word is perfect, and the literal-majority word loses exactly one of seven rows. On any regular matching lift the facts persist with \(D=M\), minimum zero and majority loss \(M/7>3M/32\). The approximate table above gives \(E/M\le C/\sqrt h=O(\sqrt{L/M})\) at a fixed constant. Vary \(h,L\) to realize the critical slope at each \(0<\alpha<1\), with \(L\) at least \(M^\alpha\) by choosing its constant. For \(\alpha=1\) this three-class example cannot meet \(L\ge M\). At minimum zero the majority plug-in physical mean overestimates the true mean by at least \((2M/7-2M/497)/s-2^{-123}>2^{-22}\) using \(s\le39920M\). This example has a trivial known perfect word. It identifies exactly which two procedures fail there.

The independent replay exhausts 3,024 signed words over 27 sources and all 189 of their incidence prefixes, checks 576 linear extractions, optimizes the discrepancy of six sparse tables over every box, and scores 114,000 literal parity rows on the numbered controls. It also checks power rounding, connected lifts, the finite-size wrappers and high-occurrence polynomial controls. The discrepancy and spectral lemmas supply the asymptotic results. The unrestricted physical estimator and both conditional implications remain open. [Executable replay](../experiments/check_hidden_population_symmetry_and_literal_majority.py)

~~~sh
python3 -B experiments/check_hidden_population_symmetry_and_literal_majority.py
~~~
