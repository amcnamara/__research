# Passive and gap-NO sampling at every private-edge order

Consider the unaugmented positive IS ring for a width-three source on \(p\) raw variables with \(m\) clauses and its original Margulis square of \(N\) selectors. Suppose each raw variable occurs in at most **8,900 source clauses**, counting clause multiplicity and counting a repeated literal within one clause once. At every original fixed choice of \(a,J,K\), every allocation of work selectors and every cyclic order of the individual private labels, the following hold.

- The law conditional on passive selector majority has an exact expected-polynomial-bit-time sampler and a deterministic fully polynomial relative partition approximation. Every raw bit can be free. Arbitrary given raw pins also work, with a uniform cost bound even at rare pins.
- On the unpinned gap image a single algorithm has expected polynomial bit cost on every input and gives the **exact unconditioned full physical law on every NO**. The full partition on NO admits the same deterministic relative approximation guarantee.
- If the true active probability on an input is \(w\), this last algorithm returns the true conditional law in each sector with active probability \(\min(w,2^{-H})\), where \(H=p+m+2N\). On YES its full relative second moment is at least \(2^H(1-0.52^N)^2\).

The original degree-three occurrence frontend and its incidence image have degrees well within the bound. In particular this gives a complete SAT reduction at the original strengths with the stated guarantees on every ordering. Earlier all-order passive generation used sufficiently strong fixed constants. Earlier original-strength generation kept individual work packets contiguous. [Complete incidence frontend](half-conditionals-at-original-packet-strengths.md) · [Earlier arbitrary-order result](preparing-the-passive-physical-source.md) · [Earlier packet-order result](passive-sampling-on-the-packet-ordered-complete-image.md)

## Joint changes of raw bits, selectors and spacers

Set \(x^0\) equal to the given raw pins and zero elsewhere. With all selectors zero and all spacers closed in the expansion, the isolated mass at raw word \(x\), after common true-edge factors are removed, is
\[
 F_0(x)=(1+\lambda)^N\lambda^{|x|}\prod_C h_C(x),\qquad
 h_C(x)=\begin{cases}
 1+\lambda^2 &\text{both trailing literals of }C\text{ are false},\\
 1+\lambda &\text{otherwise}.
 \end{cases}
\]
At selector zero the private gate value zero satisfies its four guards and tail. Gate value one fails one guard and may also fail its tail. If \(D\) is the set of free bits changed to one, at most \(d|D|\) factors can change, where \(d\) is the raw clause incidence bound. Consequently
\[
 F_0(x^0\oplus D)/F_0(x^0)\le
 \left[\lambda\left((1+\lambda)/(1+\lambda^2)\right)^d\right]^{|D|}
 \le(2\lambda)^{|D|}.
\]
The last inequality uses \(d\le8900\) and \(\lambda\le2^{-96}\). At the resulting raw word hold all private Booleans fixed and flip selectors in \(S\), with \(|S|\le N/2\). Their equality boundary costs \(J|\partial S|\) violations and at most \(5|S|\) work violations can be recovered. The original expansion bound \(Jh-5\ge1\) gives a ratio at most \(\lambda^{|S|}\). Summing the private Booleans at the actual raw word preserves this comparison. [Compiler and endpoint tables](interior-selector-marginal.md)

Integrate each private right endpoint with its following spacer. Write \(\theta=3/(1024^{K+1}-1)<\kappa/1024\) and \(\kappa=3/(1024^K-1)\). After removing the known scalar, the factor at letter \(j\) is \(H_c(z)[1+\theta f_j(c,z,z')]\). Here \(H_c\) is the private left row sum, \(f_j=1/3\) on a false control, and on a true control \(f_j\) tests the printed shift between left colors. The neutral probe is included. Let \(T\) be the set of spacers at which the second term is selected. [Exact right-endpoint identity](obtaining-the-physical-parents-on-the-printed-xor-path.md)

Group the \(5a\) labels controlled by each old clause and its private gate, and group the \(a\) labels of each reward. Give each raw-pin repetition, equality repetition and the probe its own group. Make a clique of the raw readers, selectors and all incident spacers of each group. Thus different components of \(D\cup S\cup T\) affect disjoint groups. Different components also have disjoint marked left-color readers, since two spacers incident to the same private letter lie in its group. Relative to the exact reference at \(x^0\), all weights factor over the connected components. Give a component zero weight if it marks a pinned raw bit or contains more than \(N/2\) selectors. Every other component has
\[
 0\le w(C)\le (2\lambda)^{|D_C|}\lambda^{|S_C|}\theta^{|T_C|}.                    \tag{1}
\]
This follows from the two isolated ratios and \(0\le f_j\le1\). The homogeneous reference contains the actual factors of the pinned word, including its \(\lambda^{|x^0|}\).

## Weighted closed neighborhoods

The original square has side \(q\ge4\). Its rewards and \(4q^2-4q\) nonloop edges give at least \(a[1+8J(1-1/q)]N\) physical letters. If \(P\) is the actual letter count, the compiler requires \((1+\kappa)^{D_0}\le1.01\) with \(D_0\ge P/N\). Thus \(a\kappa\le1/[100(1+6J)]\). Using the individual labels in the supplied order gives the following closed-neighborhood bounds.

| Root | Raw bits | Selectors | Spacers |
| --- | ---: | ---: | ---: |
| Raw bit | \(2d+1\) | \(d+1\) | \((10d+2)a\) |
| Selector | \(3\) | \(9\) | \((32J+12)a+2\) |
| Spacer | \(6\) | \(4\) | \(20a\) |

A raw bit appears in at most \(d\) five-row gates and its pin labels. A selector has at most one source work slot, one reward, at most eight equality neighbors and possibly the probe. A spacer is incident to two groups. Multiplying columns by \(2\lambda,\lambda,\theta\) respectively gives maximum row sum below \(1/8\). For the raw row, the upper bound at \(d=8900,\ J=1\) is less than \(0.124166\). For the selector row use \(a>96\) in its last two positions. The remaining rows stay strictly smaller. The ordinary maximum degree is a fixed compiler constant. This calculation leaves the original \(K\) unchanged. It also gives a checkable extension to other degrees or layouts whenever the measured row sums, using the actual raw rate in the previous section, are at most \(1/8\).

There is a finite-degree limit to this particular zero-reference argument. On a cycle print \(d\) positive unit clauses at each raw site and connect neighboring sites by \((x_i,x_{i+1},\neg x_{i+1})\). The connecting tail is always true. At a single changed raw bit with all selectors passive and all marks closed the exact activity is \(\lambda[(1+\lambda)/(1+\lambda^2)]^d\). It exceeds one as soon as \(d>\log(1/\lambda)/\log[(1+\lambda)/(1+\lambda^2)]\). This family is connected, satisfiable and has a fixed finite occurrence bound for any chosen \(d\). It rules out a dilute singleton envelope for that reference at such reuse.

## Drawing the complete physical word

For a component of size \(r\), fix its raw and selector changes. Enumerate the at most \(2|T_C|\) left colors read by its marks. Within every touched group sum its one or two possible work words, including all its separated repetitions. This evaluates \(w(C)\) in \(9^r\operatorname{poly}(L)\) bit time for printed length \(L\). For an exact birth test first thin by the isolated ratio at those raw and selector values divided by \((2\lambda)^{|D_C|}\lambda^{|S_C|}\). Draw touched group Booleans and the required left colors under their independent isolated weights. Accept the marked factors by their \(f_j\) probabilities. The resulting acceptance is the activity divided by its product-rate envelope and costs polynomial time even for a large proposed component.

The weighted connected-set insertion recursion and coupled birth/deletion maps apply by (1) and the \(1/8\) row bound. They give relative evaluation of the enlarged gas and an exact gas draw. Reject a draw whose full selector set belongs to the active sector, using the chosen convention for ties. The rejected weight in units of the empty gas term is at most
\[
 (1+2\lambda)^p\,2^N\lambda^{N/2}(1+\theta)^P < 2^{-N}.
\]
Here \(p\le N,\ P\theta\le0.01N/1024\). After the majority test the retained distribution has exactly the passive marked weights. For deterministic counting bracket the true mass using this error, the computed reference and the common endpoint/spacer scales. For requested error below \(8\,2^{-N}\), enumeration of \(2^{p+m+2N}\le2^{3N}\) Boolean words followed by ternary transfer costs polynomial time in the inverse error. The same estimates hold with any additional compatible raw pins. [Recursion, exact gas maps and bit complexity](physical-xor-tables-with-the-parents-supplied.md#deterministic-relative-evaluation)

Given an occupied component, redraw its touched work Booleans and left colors under their isolated law until its marked tests pass. Its occupancy probability in the gas is at most its activity, by deletion. Dividing that activity by the mark success probability leaves at most its product-rate envelope. Summing these bounds over components costs at most \(2\sum_v r_v\) expected trials by the weighted rooted-tree bound. The outer majority filter costs a bounded factor. Draw all untouched groups from their isolated laws. This gives the true joint marginal of the named Booleans after forgetting the marks. Conditional on these Booleans, all private controls are known. An ordinary cyclic three-state transfer now draws every microscopic color with the original shift at its printed spacer step. The algorithm never has to contract a long dispersed ring with its shared private gate bits still unknown. [Implementation](../experiments/dispersed_passive_sat.py)

## The unconditioned law on negative instances

With all raw sites free there are exactly \(H=p+m+2N\le3N\) named Boolean bits, including the gates, selectors and rewards. At a fully fixed Boolean word its integer mass is a trace of a product of three-state matrices, computable in polynomial bit time. On gap-NO the active-to-passive mass ratio obeys
\[
 \frac{Z_1}{Z_0}
 \le [1.01(1+\zeta)4]^N\lambda^{\gamma m}
 \le [1.01(1+\zeta)/16]^N<2^{-3.9N}.
\]
The homogeneous active sector has at most \(2^{2N}\) nonselector completions, each paying at least \(\gamma m\) source failures. The all-zero passive word supplies the denominator. The local minority and bridge comparison costs \(1.01^N(1+\zeta)^N\), where \(\zeta\le2^{-95}\). Finally \(m\ge N/16\) and \(4\lambda^{\gamma/16}\le1/16\). [Original gap comparison](interior-selector-marginal.md)

Toss a coin of probability \(\epsilon=2^{-H}\) before enumeration. On tails use the passive sampler. On heads enumerate the exact two sector weights, keeping one active Boolean word in a weighted reservoir. Write \(w=Z_1/(Z_0+Z_1)\). Output that active word with its exact microscopic completion with probability \(\min(1,w/\epsilon)\), and use an independent passive draw otherwise. Enumeration therefore costs only polynomial expected time on both promises. On gap-NO, \(w\le\epsilon\), giving the exact full law. A deterministic passive count also brackets the full NO mass after dividing its upper endpoint by \(1-\epsilon\). The exponentially fine-precision rule above covers the remaining accuracies. This unconditioned NO claim uses the unpinned source. [Earlier clipped construction on a different augmented layout](passive-and-no-sampling-on-the-augmented-port-window.md)

For any input put \(z=\min(w,\epsilon)\). Since both phase conditionals are exact and their supports are disjoint, total variation is \((w-\epsilon)_+\) and the full relative second moment is
\[
                      \frac{w^2}{z}+\frac{(1-w)^2}{1-z}.
\]
Marginalization to the phase shows that this is the minimum possible moment among proposals of active probability at most \(\epsilon\). On YES a perfect witness gives \(w\ge1-0.52^N\), hence the stated exponential cost. Generating an active passing word on the unrestricted YES image remains open. [YES passive mass](completing-raw-words-on-the-full-spin-reduction.md#a-low-loss-word-from-a-sampler-on-the-complete-image)

The program reads signed cyclic private controls and recovers the source names from their pins and work occurrences. The term forbidden at selector one and false head recovers the signed first literal. The printed tail gives the other literals, including repetitions. The checker compares 38,160 literal controls, 1,012 closed neighborhoods, 18 complete marked coefficients, 128 marked private-word atoms and 1,024 full physical Boolean masses. It tests both tie conventions, two raw pin counts, sixteen marked decorations and both branches of the clipped routine. At test penalties \(1/8,1/16,1/32\), the first positive-unit multiplicities yielding singleton activity above one are \(21,49,117\). The finite transfer runs use short repetitions. The weighted bounds establish the original-strength runtime guarantee. [Reproducer](../experiments/check_dispersed_passive_sat.py)

    python3 -B experiments/check_dispersed_passive_sat.py
