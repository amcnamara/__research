# A deterministic adverse private-edge order at the least legal spacer

On the connected zero-sign equality cycle with \(n\) raw sites, a deterministic linear-time algorithm at fixed strengths prints a single legal order of the private body edges. It uses the **least compiler-permitted spacer length** for the chosen fixed repetition and selector multiplicity. On that specified order every law uniform conditional on the number of walls and ones has full relative importance second moment at least \(e^{c n}/4\) for a known \(c>0\) and all sufficiently large \(n\). The law may know the entire layout and use arbitrary histogram weights and exact physical completion. The parameters can be chosen so that the earlier sufficient all-order bulk transfer bound fails even with its best uniform isolated affinity exponent.

The certificate consists of the labeled ordering rule, a threshold on the orientation of opposite-valued source pairs, and the scalar inequalities below. The earlier probabilistic generator covers every permitted fixed set of strengths. The deterministic construction here covers a specified short-spacer regime with sufficiently large fixed selector multiplicity. [Random-order theorem](generating-adverse-orders-on-the-physical-cycle.md) · [Earlier bulk and weighted-average bounds](permuted-private-edges-on-the-physical-cycle.md) · [Grouped private copies on diamonds](unequal-wings-in-the-physical-diamond.md)

A subsequent construction may choose the selector roles as well as the private-edge order. It covers every fixed strength for wall/ones, every fixed cyclic-pattern length, and a small logarithmic range. [Two-patch covariance certificate](a-deterministic-cycle-layout-at-every-original-strength.md)

## The order uses existing selector equality copies as buffers

Write \(A=341,\ W=1024,\ \Delta=8\), and take a fixed rational selector expansion bound \(h>0\). Use the standard two equality implications into each trailing site \(i\), with literal pairs \((\neg x_{i-1},x_i)\) and \((x_{i-1},\neg x_i)\) and the trailing literal repeated. Their allotted selector sites may be any distinct legal locations. Form \(\lfloor n/8\rfloor\) disjoint consecutive eight-site cells, indexing sites from zero. Mark \(v=8j+2\) in each complete cell and pair it with the ordinary site \(w=8j+5\).

Take the \(10an\) private copies from all raw implication gates in trailing-site, direction, gate-row and repetition order. At each marked \(v\), keep together the first two repeated copies of the trailing gate clause of the positive-tail implication \((\neg x_{v-1},x_v,x_v)\). Treat this pair as a unit. Every other gate copy is a single unit. Include the read-only probe as one unit with its shifted outgoing bridge. There are \(U\le11an\) units.

After each unit insert \(B=\lfloor hJ/8\rfloor\) distinct private copies from selector equalities, in the fixed lexicographic order of their endpoints, occurrences, directions and repetitions. The selector graph has at least \(hN/2\) nonloop edges and \(N\ge3n\), giving at least \(aJhN\ge3aJhn\) available equality labels. This covers \(UB\). A fixed number of counting-sort passes on the integer label coordinates produces this ordering in linear time at fixed strengths. Append all remaining equality, pin and reward copies in a fixed order to the last buffer. Rotating this list can place the probe at the last labeled position. Every original label is used exactly once. In the homogeneous active chart all buffer controls are true for every raw and private Boolean word. The pin and reward copies also have this property. Their common physical normalization and the fair reward multiplicity cancel.

## What a run of true transfers measures

Use the unscaled ordinary body transfers \(P_c=D T_c T_1^K\), with \(D=\operatorname{diag}(1,2,2)\). Conjugating by \(D^{-1/2}\) makes the true matrix \(S=b\,vv^\top+D\), where \(b=(W^{K+1}-1)/3\) and \(v=D^{1/2}{\bf1}\). In the orthonormal plane symmetric in colors 1 and 2, \(v=(1,2)\) and \(D=\operatorname{diag}(1,2)\). The conjugated false matrix is \(W^K f v^\top\), with \(f=A v+e_0\). Let \(\Lambda\) be the true top eigenvalue and its unit vector in that plane be \(p=(1,R)/\sqrt{1+R^2}\). The two eigenvalue equations give
\[
     R=2(\Lambda-1)/(\Lambda-2),\quad 2<R<3,\quad
     \Lambda\le5b+2 .
\]
The other eigenvalues of the full three-state true matrix are at most two by the rank-one representation and the variational principle. In full coordinates the top vector is proportional to \((1,R/\sqrt2,R/\sqrt2)\), so every product of two normalized entries is at least \(1/10\). Let \(\Pi\) denote its rank-one projection conjugated back to raw coordinates. For each ordinary true run of length \(m\ge B\),
\[
 (1-e_B)\Lambda^m\Pi \ \le_{\rm entry}\ P_1^m\
          \le_{\rm entry}(1+e_B)\Lambda^m\Pi,\qquad
              e_B=10(2/\Lambda)^B\le10\,2^{-B}.                 \tag{1}
\]
The spectral remainder in the symmetric coordinates has norm at most \((2/\Lambda)^m\). Positive diagonal conjugation leaves the relative entry bounds unchanged.

Let \(F\) be the false scalar paired with this projector, \(F=W^K(p^\top f)(v^\top p)\), and put \(r=(F/\Lambda)^a\). The original one-pair activity comparison gives \(\lambda/2\le r\le2\lambda\), \(\lambda=((15A+3)/(15A+5))^a\). Two successive false copies have scalar \(F^2(1+g)\), while two successive true copies have scalar exactly \(\Lambda^2\). Multiplying the raw rank-one false matrix twice and writing \((R,-1)/\sqrt{1+R^2}\) for the other unit vector in the plane gives
\[
  g=\frac{(R-2)[A(R-2)+R]}{(1+2R)[A(1+2R)+1]},
  \qquad 1>g\ge d_K=\frac{12}{35(7A+1)W^{K+1}}>0 .            \tag{2}
\]
Indeed \(R-2=2/(\Lambda-2)\ge6/(5W^{K+1})\). This explicit lower bound tracks the marked-copy signal as the *fixed* strength parameters are selected. [Literal scalar activity comparison](permuted-private-edges-on-the-physical-cycle.md#polynomial-comparison-with-isolated-activities)

Replace each buffer by its central value \(\Lambda^m\Pi\) in (1). The trace around the rank-one projections is exactly the product of all unit scalars, including the scalar of the true shifted probe. All matrices in physical coordinates are nonnegative. With \(e_B\le1/2\), normalized probabilities in the actual homogeneous active chart are bounded above by their scalar-law probabilities times \(\exp(4Ue_B)\). This holds after integrating private bits as well as at complete Boolean words.

## A marked trailing clause biases an eligible pair

After summing the private gate bits, an ordinary raw edge in the scalar model contributes the common \((1+r)(1+r^2)\) times \(t^{[x_{i-1}\ne x_i]}\), where \(t=2r/(1+r^2)\). A marked trailing clause gains an extra \(1+g\) precisely on its false term. In the scalar source law this gives an additional factor
\[
 d_v(x_{v-1},x_v)=
 \begin{cases}
  1,&x_v=1,\\
  1+g/2,&(x_{v-1},x_v)=(1,0),\\
  1+g r^2/(1+r^2),&(x_{v-1},x_v)=(0,0).
 \end{cases}
\]
For the wall \(10\), one gate choice violates its truth table and the other violates the trailing clause. Each has ordinary mass \(r\). For \(00\), the trailing-clause failure also violates the gate table and has ordinary mass \(r^2\). This identifies both biases without any unknown partition.

A cell is eligible when all four neighbors of \(v,w\) are one and the two centers differ. Record which cells are eligible, the unordered center bits in each eligible cell, and every bit outside those eligible pairs. Swapping those centers leaves the wall and ones counts fixed. Thus under every allowed histogram proposal the eligible orientations are independent fair bits given any positive-probability record. Under the scalar target they are independent with probability
\[
        \frac{1+g/2}{2+g/2}=\frac12+\frac{g}{2(4+g)}
               \ \ge\ \frac12+\frac{d_K}{10}
\]
of placing zero at the marked site. The ordinary two-wall factors are identical in the two orientations and only the marked \(d_v\) changes.

Every conditional single-site probability in the scalar source has floor \(\epsilon=(1+16/\lambda^2)^{-1}\). At most two wall factors and two marked factors can change, giving ratio at most \(4t^{-2}\le16/\lambda^2\). This floor persists after leaving additional sites unspecified. In each cell a specified eligible pattern on its six distinct bits has conditional probability at least \(\xi=\epsilon^6\) after observations in preceding cells. Consequently the eligible count dominates \(\operatorname{Bin}(\lfloor n/8\rfloor,\xi)\).

Let \(E\) require at least \(\xi\lfloor n/8\rfloor/2\) eligible cells and a fraction at least \(1/2+d_K/20\) of their zeros at the marked sites. For \(n\ge72\), use \(\lfloor n/8\rfloor\ge n/9\) and define \(c=\xi d_K^2/4000\). The binomial lower tail for eligibility and the conditional Bernoulli tails for orientations give
\[
                   P_{\rm scalar}(E^c)\le2e^{-cn},\qquad
                   Q(E)\le e^{-cn}                               \tag{3}
\]
for every allowed proposal \(Q\), including arbitrary histogram mixtures. For example the conditional orientation tail is at most \(\exp[-2(d_K/20)^2\,\xi\lfloor n/8\rfloor/2]\). [Hoeffding's bounded-sum inequality](https://www.tandfonline.com/doi/abs/10.1080/01621459.1963.10500830)

## Fixing the constants and certifying the full physical order

Use the standard \(D_0=a(7+8J)+1,\ D_1=a(5+16J)+1\). Choose \(a\) to meet both original penalty conditions and \(8\lambda<9h/(8\cdot10^6 W)\). For each \(J\) with \(Jh-5\ge1\), let \(K(J)\) be the least permitted spacer. The original three inequalities all hold if \(\rho-1\le1/(10^6 aJ)\), since \(D_0\le16aJ,\ 2D_1\le44aJ\). Therefore
\[
                     W^{K(J)}\le 4\cdot10^6 W aJ.
\]
In particular \(d_K^2\) is bounded below by a positive constant times \(J^{-2}\) at fixed \(a\). The selector comparison in the actual ring bounds the active-majority mass of any bad source event by its homogeneous-active mass times \((1+\zeta)^N\) after chart normalization, where \(\zeta\le2\lambda^{Jh-5}\). The proof fixes nonselectors, compares the minority selectors with the all-active word, and then sums. The full target gives active majority probability at least \(31/32\). [Physical selector comparison](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

Fix the first \(J\) meeting these conditions, \(10\,2^{-B}\le1/2\), and
\[
            8\lambda^{Jh-5}+440a\,2^{-B}\le \xi d_{K(J)}^2/8000.
                                                                    \tag{4}
\]
Such \(J\) exists because both terms on the left decay exponentially with \(J\) while the right is at least inverse quadratic. Fixed rational expansion and gap lower bounds make these tests computable by integer powers and rational comparisons. All larger \(J\) also meet them eventually. For sufficiently large \(n\), \(N\le4n\). Equations (1), (3), (4) show that \(E^c\) has probability at most \(2e^{-cn/2}\) in the full active-majority chart. Hence \(\pi_X(E)\ge(31/32)(1-2e^{-cn/2})>1/2\) for large \(n\). Cauchy–Schwarz on \(E\) gives \(C_{\rm full}\ge\pi_X(E)^2/Q(E)\ge e^{cn}/4\) at the displayed deterministic order.

The shortness claim can be checked separately. The number \(M\) of private edges is at least \(aJhN\), and \(\ln\rho\ge 3/(2W^{K(J)})\). Thus \((M/n)\ln\rho\ge9h/(8\cdot10^6 W)\). On the other hand the isolated point mass test at the all-zero word bounds even the best uniform isolated cut-affinity exponent by
\[
       c_0\le \tfrac12[\ln(1+2\lambda)+(N/n)\ln(1+\lambda^{Jh-5})]+o(1)
              \le 3\lambda+o(1).
\]
The choice of \(a\) leaves \((M/(2n))\ln\rho>c_0\) for large \(n\). This verifies directly that the earlier all-order global bridge comparison cannot certify the specified parameters. The repeated-clause certificate instead pays only for the error of the long runs in (1). [Isolated point mass and bulk condition](permuted-private-edges-on-the-physical-cycle.md#why-the-bulk-spacer-bound-leaves-a-gap)

The exact layout control uses every labeled private edge of three small native cycles, including the shifted probe, and sums all private gate states in the homogeneous active chart. All nine measured marked-to-ordinary orientation ratios exceed one. The matrix calculation gives \(g=2.6837826703\cdot10^{-10}\) at \(K=1\) and \(2.6203688236\cdot10^{-13}\) at \(K=2\). Further checks cover 144 full matrix entries across four spacers and 2,036 equal-histogram comparisons. The asymptotic selector bound uses the original strengths selected in (4). [Deterministic labeled layout and reproducer](../experiments/certified_cycle_private_order.py)

    python3 -B experiments/certified_cycle_private_order.py
