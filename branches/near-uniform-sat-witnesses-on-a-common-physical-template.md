# Near-uniform SAT witnesses on a common physical template

There is a polynomial transformation from arbitrary raw 3-CNF to the same ordered 24-copy physical path for which **every satisfying assignment gets asymptotically the same raw readout probability**. On every satisfiable input the total probability of reading a nonsolution is at most \(e^{-16m}\), with \(m\) the compiled program length. At the registered strengths the pointwise relative error on all witnesses tends uniformly to zero with input size. A precision-controlled version achieves relative error \(\epsilon\) in printed size polynomial in the original size and \(1/\epsilon\). For a fixed retained degree, input variable count and requested accuracy, all instances use one public physical template with identical lower spacer coefficients at every Boolean word. [Physical flatness on maximizing orientations](which-native-witness-the-common-physical-template-returns.md) · [Common physical path and raw compiler](one-common-physical-coefficient-table-for-each-sat-input-size.md)

## Seven window clauses per enabled raw corner

Let \(H\) be the positive-on-seven-corners table in equation (1) of the witness calculation, with \(H(000)=0\). After division by the common all-disabled factor, a true assignment to the input of the direct printer contributes the product of \(H\) over its enabled signed triple clauses. Its arguments are in increasing absolute-name order. The following transformation makes that product exactly constant on all solutions.

Normalize the user's \(n\) raw variables and clauses to enabled forbidden corners on \(n_0=\max(3,n+2)\) named bits by the original proper-3-CNF conversion. Short clauses receive all sign extensions on fresh names. Tautologies disappear, duplicates are combined, and an empty clause enables all eight corners on one triple. Every satisfying original word has exactly \(2^{n_0-n}\) padded extensions. For each unsigned triple, in increasing variable order, introduce nine consecutive new names \(w_0,\ldots,w_8\). One additional global pad is free. Impose the affine constraints
\[
 (w_0,w_1,w_2)=(x_i,x_j,x_k),\qquad
 w_{a+3}=w_a\oplus w_{a+1}\quad(0\le a<6).
\]
Each two-name copy equation prints its four forbidden triples with both signs of the global pad. Each three-name XOR prints its four forbidden corners. For any affine equation on its sorted three-bit scope, the product of \(H(w\oplus f)\) over its forbidden corners \(f\) is constant on its solution coset. Translation by the difference of two solutions permutes the forbidden set. Every factor on the solution coset is strictly positive. This proof covers the padded copy equations with their actual name order.

Write \(T(a,b,c)=(b,c,a\oplus b)\). Its orbit through \(001\) is
\[
               001,010,101,011,111,110,100 .
\]
It fixes zero and permutes all seven other words in one cycle. For each enabled forbidden corner \(f\) of the unsigned raw triple, print seven ordinary clauses. Clause \(j\) forbids \(T^j f\) on \((w_j,w_{j+1},w_{j+2})\), for \(0\le j<7\). These names are already sorted. At raw word \(x\) on this triple, the seven literal truth vectors are precisely \(T^j(x\oplus f)\). Each admissible word contributes the product of all seven nonzero values of \(H\), which is \(1/1815\). The forbidden word fails the clauses. Invertibility gives distinct signed clauses for distinct enabled corners on a triple. The consecutive window scopes differ from the nonconsecutive recurrence scopes, the copy scopes and all scopes of other registers. Thus the direct printer's deduplication preserves every factor used in this calculation.

Allocate the nine names even on a triple with zero enabled corners. The new variable count \(n'=n_0+1+9\binom{n_0}{3}\) is common to every raw formula on the declared variables. A satisfying assignment and the one free global pad fix every register uniquely. The extra raw padding of the next direct printer and its unused cut cycles give further common multiplicities. Its program has \(m=48\binom{n'+2}{3}\) rows. The guarded maximizing orientations projecting to each original witness therefore have exactly the same count. The construction accepts any original signs, repeated names, unused variables and clauses of length zero to three. [Literal orbit printer and named extension](../experiments/balanced_native_witnesses_from_seven_windows.py)

In each canonical phase the ratio of any two such orientation masses is within \(e^{\pm\varepsilon_m}\), with the certified \(\varepsilon_m=o(1)\) at the registered raw strengths. The weight of *all* nonmaximal orientations is bounded by \(e^{-16m}\) times any one maximal orientation. These bounds pass to phase sums. With \(W>0\) satisfying assignments, each individual witness therefore has physical probability in
\[
 \frac1W\left[\frac{e^{-\varepsilon_m}}{1+e^{-16m}},
                   e^{\varepsilon_m}(1+e^{-16m})\right].
\]
The argument includes the physical work, colors and selector minorities. It uses a single transformation of the raw formula and requires no knowledge of a satisfying word. [Registered all-order comparison](which-native-witness-the-common-physical-template-returns.md#the-remaining-mass-at-the-registered-strengths)

## Controlling the accuracy at polynomial printed size

Fix a rational \(0<\epsilon\le1/4\). Before running the direct printer, increase its declared variable count if necessary to at least \(\lceil\log_2(64/\epsilon)\rceil\) with unconstrained variables. These multiply all raw witness counts equally. Thus \(m\ge\log_2(64/\epsilon)\). Starting with the registered strengths, increase \(J\) in multiples of five and recompute the original \(R=\lceil128m/(g_\ell\theta^\ell)\rceil\), \(\ell=r+1\). Retain the color-tail test and require
\[
     100mR[2^{19}\xi+16\delta(16\zeta)^\ell]\le\epsilon/32 .
\]
At this precision the earlier degree-\(\ell\) comparison alone suffices, since its score is exactly equal at all maximal orientations. The canonical correction \(4\,4^{-N}\le2^{-m}\le\epsilon/64\), and the nonmaximal bound is smaller still. The physical odds for any two nonempty groups of raw witnesses differ from their count ratio by a factor between \(e^{-\epsilon/8}\) and \(e^{\epsilon/8}\), including any nonmaximal leakage in the two reported sectors. Total failure probability and the pointwise relative error on individual witnesses are both below \(\epsilon\).

At fixed \(\ell\) the left-hand side is \(O_\ell(m^2[J^\ell\theta+\xi/\theta^\ell])\). The positive exponents of inverse activity in \(R\) are fixed, and \(\xi/\theta^\ell\) decreases exponentially in \(J\). Hence \(J=O_\ell(1+\log(m/\epsilon))\) suffices. All the rational tests terminate in polynomial bit time and the explicit full path has polynomial size in the source and \(1/\epsilon\). The same \(n,\epsilon,r\) give the same sizes, row multiset, matchings and lower-order word tables on all signings.

## Reading a witness count from one ordinary physical bit

For any input \(F\), let \(W\) be its number of satisfying assignments. For any \(0\le j\le n\) construct a reference switch \(B\). At \(B=1\) require the given clauses. At \(B=0\) constrain the last \(n-j\) bits to zero. Each ternary clause \((a,b,c)\) gets a uniquely determined helper \(d=a\lor b\) on both branches by its three defining clauses. Add \((\neg B,d,c)\). Shorter clauses can receive the guard directly. The reference-bit constraints are \((B,\neg x_i)\) for \(i>j\). Consequently there are exactly \(W\) switch-one words and \(2^j\) switch-zero words, including all helpers. This enlarged formula is always satisfiable.

Apply the balanced compiler to it. For \(W>0\), the true physical odds of the named ordinary old bit \(B\) are within \(e^{\pm\epsilon/8}\) of \(W/2^j\). The absolute physical parity or the relative raw readout agrees at all maximizing orientations. For \(W=0\) the switch-one probability is at most \(e^{-16m}\). In particular a device estimating each requested physical bit to additive \(\epsilon/64\) with bounded error and cost polynomial in the supplied length and \(1/\epsilon\) would give a randomized relative approximation scheme for the number of 3-SAT witnesses with a classical device, or its quantum counterpart with a quantum device. Use \(j=0\) to recognize zero at threshold \(1/4\). Otherwise try \(j=0,\ldots,n\) and use an estimate \(p\in[3/8,3/4]\). Such an index exists because \(j=\lfloor\log_2 W\rfloor\) puts the reference odds in \([1,2)\). The output \(2^jp/(1-p)\) has relative error below \(\epsilon\). On this interval enlarged by \(\epsilon/64\), the derivative of log odds is below six, so the total log error is less than \(\epsilon/4\). Independent repetitions can bound the chance of any failed bit estimate across all queries. This gives an approximation-preserving reduction. The required general physical bit estimator and the general physical sampler remain open.

The checker verifies the orbit identity on all 2,048 word-and-subset combinations. It enumerates 57,344 complete raw affine assignments and checks the 64 passing lifts, including empty, tautological and contradictory inputs. An additional 224 larger signed lifts and 860 reference-switch words check the projection and exact counts. The tests also cover 1,040 calibrated count outputs, 16 precision certificates and 14 actual row and sign queries on the composed 21,840-program-clause path. Its native row count has 3,910 bits. [Reproduction](../experiments/check_balanced_native_witnesses_from_seven_windows.py)

    python3 -Bu experiments/check_balanced_native_witnesses_from_seven_windows.py
    echo '[[-1]]' | python3 -B experiments/balanced_native_witnesses_from_seven_windows.py --vars 1 --retain 1 --tolerance 1/8 --row 0
