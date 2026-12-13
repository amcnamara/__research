# Three numerical estimates for the complete promised Gibbs mean

From the received clauses of either original side-thirteen printer, a deterministic polynomial-time procedure returns three rational numbers. On every perfect or far old source, at least one estimates the unconditioned microscopic mean failed-clause fraction to additive accuracy \(\epsilon=2^{-26}\) at activity \(2^{-256}\). Two nonadaptive ordinary SAT questions select a valid estimate. A deterministic polynomial-time enumerator with only two candidates, or a deterministic estimator allowed one arbitrary yes/no oracle answer, would imply \(P=NP\). Under \(P=NP\) one candidate and zero queries suffice. These are worst-input guarantees for the numerical value, including inputs throughout the far promise.

On clean prints the result permits every routing and scrambling covered by the unsigned inverse. Up to \(d=\lfloor N/2^{32}\rfloor\) arbitrary microscopic clause replacements are allowed on canonical numbered lists with the old input, printer type and clean inventory all unknown. With the two clean inventory counts supplied, the edit result holds in every legal layout and numbering. The two queries always concern the **received** clauses and the reported value estimates their actual Gibbs mean. [Implementation](../experiments/three_estimates_for_the_registered_gibbs_mean.py) · [Finite controls](../experiments/check_three_estimates_for_the_registered_gibbs_mean.py)

## Entropy of the old loss

Let \(m\ge1\) be the number of proper signed old clauses, \(P\) the number of positive literal occurrences, \(V\) the old loss, and \(v=\min V\). Set \(L=3m/32\). The promise is \(v=0\) or \(v\ge L\). The gate count, forced microscopic baseline and total number of printed clauses are
\[
 G=2m+P,\qquad O=4G,\qquad N=16a(124G+156H),\qquad a\in\{19,25\}.
\]
Here \(H\) is the square-padded hub count. Old variables have \(3m+P\) occurrences in the gate wires, the reference has \(2G+2m\), and each of the \(m+P\) derived wires has three uses and four hubs. Hence
\[
 H\ge13m+7P,\qquad 16a(2276m+1216P)\le N\le3\,992\,000m.
 \tag{1}
\]
For \(\theta=2387/5000\) use independent bits of mean \(\theta\). A clause with \(j\) positive literals fails with probability \(\theta^{3-j}(1-\theta)^j\). This sequence is convex in \(j\). Its endpoint secant gives
\[
 v\le U=\theta^3m+\lambda P,\qquad
 \lambda=((1-\theta)^3-\theta^3)/3 .
 \tag{2}
\]
Combining the lower row count in (1) with the signed upper bound in (2) will cover both sparse-positive and dense-positive inputs. [Literal inventories](three-values-of-one-physical-mean-on-adjacent-sat-restrictions.md#pricing-the-actual-two-printers) · [Upper size bound and microscopic minimum](the-received-gibbs-mean-after-adversarial-microscopic-clause-edits.md#uniform-comparison-on-a-common-word)

Expand \(8V=m+\sum_{S\ne\varnothing}c_S\chi_S\) in the \(\pm1\) characters of the old bits. All coefficients are integers and the surviving supports have size at most three. Write \(r\) for their binary rank. We use
```math
              r\le3(m-8v),\qquad \#\{x:V(x)=v\}\ge 2^{n-r}
 \tag{3}
```
on \(n\) old bits. For the first inequality, keep \(r\) independent columns of the support matrix. Restriction to these columns is injective on the row space, so the nonzero rows remain distinct, still have weight at most three, and span the whole \(r\)-space. Fix omitted bits to zero. Express the all-ones vector as a shortest sum of surviving rows. Its \(k\ge r/3\) summands are independent and their span contains no other surviving row. Otherwise one row would replace two or more summands. Prescribe their characters to maximize the corresponding terms of \(m-8V\); conditional uniform bits cancel every other term. The maximum is at least \(k\). The case \(r=0\) is immediate. The second inequality follows by adding the common kernel to any minimizer. This is the bounded-width MaxLin excess argument specialized to ternary loss. [Crowston et al., *Simultaneously Satisfying Linear Equations Over \(\mathbb F_2\)*, version 3, May 2011](https://arxiv.org/abs/1104.1135v3)

In the positive wire comparison the old entropy charge before estimating exponentially small terms is
```math
       n-\log_2\#\{x:V(x)=v\}+v\log_2 5 .
```
The first term is also at most \(m-v\) by fixing one true literal of every satisfied clause of a minimizer. In particular the perfect charge is at most \(m\). On the far promise, (3) gives the charge \(h=3m-65v/3\) as an upper bound, using \(\log_2 5<7/3\). Near \(v=m/8\) the improvement matters at the original accuracy. The other terms in the positive wire comparison use pointwise gate bounds independent of the number of minimizers. [Derivation of the entropy charge](positive-wire-contraction-for-the-unpinned-robust-row-mean.md#controlling-the-derivative-without-a-phase-assumption)

## Three intervals for the received numerical value

Write \(F,F'\) for the clean and received microscopic losses on their union of names, \(M=\min F'\), and \(\mu'=N^{-1}\mathbb E_{-256}F'\) for the received Gibbs mean. Any \(d\) substitutions give \(|F-F'|\le d\) pointwise, so \(|M-O-2v|\le d\). Set
\[
 c=\tfrac13(2/433+2/369+2/305),\quad A=2-65c/3,\quad
 \zeta=1/(76\cdot2^{76})+8192/2^{160}.
\]
The clean warm bound at reciprocal temperature \(w\) in powers of two is
\[
 \mathbb E_{-w}F\le O+2v+\frac{2h}{2w-15}
            +N\left(\frac{2^{4-w/2}}{4a}+8192\,2^{-w}\right),
\]
where \(h=m\) on perfect and \(h=3m-65v/3\) on far. Indeed (3) replaces only the displayed entropy charge in the cited gate estimate. For \(\phi(u)=\log_2\mathbb E_{\rm fair}2^{uF}\), perturbing \(F\) changes \(\phi(u)\) by at most \(|u|d\). Upper bound the received derivative at \(-256\) by its secant to \(-160\). Split the corresponding clean increment into three intervals of length 32 and use their upper endpoint derivatives at \(w=224,192,160\). The endpoint pressure charge is \((256+160)d/96=13d/3\). Thus on perfect
\[
 M\le N\mu'\le O+cm+13d/3+\zeta N
\]
and on far
\[
 M\le N\mu'\le O+Av+3cm+13d/3+\zeta N .
 \tag{4}
\]
These bounds sum the gates and microscopic helper clauses at their actual strengths. They apply even if an edited variable touches distant blocks. [Warm estimate for both microscopic printers, equation (2)](the-received-gibbs-mean-after-adversarial-microscopic-clause-edits.md#six-warmer-estimates-on-the-genuine-law)

Suppose we have estimates satisfying \(16|\widehat G-G|+8|\widehat P-P|\le d\). Exact counts suffice. Define
\[
 \widehat O=4\widehat G,\quad \widehat m=(\widehat G-\widehat P)/2,\quad
 \ell=3\widehat m/32-2d/3,\quad
 u=\theta^3\widehat m+\lambda\widehat P+2d/3,\quad
 b=(2\ell+Au)/(2+A),\quad K=3c\widehat m+6d+\zeta N .
\]
Then \(|\widehat O-O|\le d/4\) and \(|\widehat m-m|\le d/16\). On far, \(x=(M-\widehat O)/2\) satisfies \(|x-v|\le5d/8\) and \(\ell\le x\le u\), using (2) and \(\theta^3/16+\lambda/8+5/8<2/3\). Equation (4) gives \(N\mu'\le\widehat O+Ax+K\) because \(13/3+1/4+5A/8+3c/16<6\).

Ask, in parallel, whether an assignment on the **received microscopic names** attains loss at most each of
\[
          \lfloor\widehat O+3\widehat m/32\rfloor,\qquad
          \lfloor\widehat O+2b\rfloor .
 \tag{5}
\]
The first answer is yes precisely on perfect. Indeed \(d/m\le3\,992\,000/2^{32}<1/1000\); the perfect maximum is \(O+d\), and the far minimum is \(O+3m/16-d\). Both \(u\) and \(\ell\) exceed \(3\widehat m/64\), so the second threshold is at least the first. Integer floors preserve comparison with \(M\). On far the second answer selects \(x\le b\) or \(x>b\). The corresponding three intervals for \(N\mu'\) are
\[
\begin{array}{c|c|c}
 \text{answers in (5)}&\text{lower endpoint}&\text{upper endpoint}\\ \hline
 (1,1)&\widehat O-5d/4&\widehat O+c\widehat m+5d+\zeta N\\
 (0,1)&\widehat O+2\ell&\widehat O+Ab+K\\
 (0,0)&\widehat O+2b&\widehat O+Au+K .
\end{array}
\tag{6}
\]
Output all three midpoints divided by \(N\) for the list, or the indicated one when (5) is available. In (5) one may attach a Boolean failure flag to each clause and sum the flags with binary full and half adders until a single word remains. There are \(O(N)\) gates, with shared counter and two final order comparisons. The tests are ordinary SAT formulas with polynomial encoding length.

Here is the numerical coverage certificate. With \(\alpha=A^2/(2+A)\) and \(\beta=4/(2+A)\), both far widths equal \(\alpha u-\beta\ell+K\). Replacing the hatted counts with the clean ones upper bounds this by
\[
 \alpha U-\beta L+3cm+\zeta N+
 \left[6+\alpha(2/3+\theta^3/16+\lambda/8)
           +\beta(2/3+3/512)+3c/16\right]d .
\]
The bracket is below 7.310 and \(3992000\zeta<2^{-54}\). Using \(15/2\) for the bracket, the slack below \(2\epsilon N\), per old clause, is bounded below by the affine function of \(p=P/m\)
\[
 (2\epsilon-(15/2)2^{-32})16a(2276+1216p)
       -\alpha(\theta^3+\lambda p)+3\beta/32-3c-2^{-54}.
 \tag{7}
\]
At \(p=0,3\) its respective values exceed 0.0003377 and 0.0005467 for \(a=19\), and 0.0064678 and 0.0165023 for \(a=25\). Hence throughout the interval its value exceeds \(1/3000\). The perfect width is at most \(cm+7d+\zeta N<2\epsilon N\) by (1). Every limit uses rationals in the checker. Even when the far intervals overlap, their indices are selected by \(M\); testing a guessed location of \(\mu'\) in that overlap is unnecessary.

## Reading the two counts from the clauses

On a clean anonymous layout the established polynomial inverse of the unsigned scopes recovers \(G\), \(m\), and \(N\). Put \(P=G-2m\). It allows coincident old clauses, arbitrary legal wire routings and unknown microscopic names, site complements, row order and literal order. The FPC interpretation of that inverse also defines the hatted counts and the rational list on clean inputs; rational computations here use integers of \(O(\log N)\) bits on the ordered number sort. The SAT decisions use the actual signed clauses. [Unsigned inverse](reading-the-old-signed-formula-from-unsigned-robust-clauses.md) · [Ordered interpretation](an-ordered-old-formula-from-the-anonymous-physical-reference.md)

For a corrupted canonical ordered list, first try both \(a=19,25\) dividing \(N/16\). At each candidate block start compare its first two rows. Their first two literal positions should have opposite signs on the same names and the third literals should agree. For the true stride this holds at every clean start. For a wrong stride the starts visit every residue of a true block equally often, because 19 and 25 are coprime and the length is a common multiple. Offsets 3 and 4 of a true block fail this test in the literal templates. A substitution changes at most two tested pairs for either stride. Thus the true fraction passing exceeds \(49/50\) and the wrong fraction is at most \(1-1/25+50d/N<49/50\).

Each group has 16 ordinary clauses, indexed by the four even addresses \(t=0,3,5,6\) in that order and four forbidden corners at each address. The original three signed literals are the third entries of rows \(0,5,10\) or \(0,7,14\) of their respective private block. An even number of negative signs means the addressed right-hand side is one. Count these indicators at each address over the entire received print to obtain \(C_t\). In the clean print a gate's last three crossing groups have right-hand mask 1, and its first has mask \(32\) or \(32\mathbin{\mathsf{xor}}105\) according to its inversion bit. All other groups have mask zero. In both cases the contribution to \(C_0+C_5\) is 16. The contribution to \(C_3+C_6\) is eight for an inverting gate and zero otherwise. There are exactly \(P\) inverting gates. One substituted microscopic row affects at most one indicator, so
\[
        \widehat G=(C_0+C_5)/16,\qquad
        \widehat P=(C_3+C_6)/8
\]
have the joint error claimed above. This is a linear scan. The address argument uses the canonical row and literal positions and the signs of the received old literals. If the clean counts are supplied, (4)–(7) also hold for arbitrarily scrambled corrupted lists. [Indexed literal templates and masks](../experiments/arithmetic_routing_and_numbered_native_rows.py)

## Optimality and the shared-reply question

On each edge joining a SAT restriction to one of its children, the established uniform three-band writer supplies two explicit matching tapes with the same complete clean promised print \(W\). Its private polynomial decoders give the correct endpoint bits for **every** numerical estimate within \(\epsilon\) of the genuine mean. Apply a hypothetical deterministic polynomial two-estimate list to \(W\). Evaluating both endpoint decoders on both candidates yields a relation of size at most two containing the true parent/child bits. The parent OR recursion then finds a verified satisfying assignment or decides UNSAT in polynomial time. Thus a two-list implies \(P=NP\). A deterministic one-query estimator for any binary oracle also yields a two-list by simulating its two possible answers. Conversely, if \(P=NP\) the two tests (5) can be evaluated in deterministic polynomial time. The same necessity applies to a class containing the clean instances, including the specified bounded edits. The proof does not presuppose a numerical oracle. [Explicit common parent/child prints](three-values-of-one-physical-mean-on-adjacent-sat-restrictions.md) · [Witness recursion](sat-restrictions-with-uncalibrated-matching-energy-queries.md#the-exact-recursion)

The public three-list now permits arbitrary polynomial-time private decoders of **real estimates** in the opposite-sibling comparison. If they are honest for every \(\epsilon\)-accurate estimate, define the hidden trit of \(W\) to be the first valid public list index, in order. A matched pair gives at most three candidate sibling answer pairs containing the truth, without computing that hidden index. On every proper switch, existential checkable matches give \(NP=coNP\); a uniform deterministic finder gives \(P=NP\); a checkable expected-polynomial exact finder gives \(SAT\in ZPP\). For noisy operational matched sampling one needs the earlier accuracy bound conditional on the matched law with the **same** valid selector on both roles. Uniform error control over valid numerical replies suffices; at endpoint error strictly below \(1/8\) the verified-word algorithm puts SAT in RP for classical sampling or in BQP for quantum sampling. The converse existence constructions of the sibling theorem use constant decoders. An efficient quantum method supplying such a sampler on every input would complete the external conditional objective, and remains open. [Switch pruning, exact matches and conditional noise](one-ternary-energy-query-for-two-sibling-sat-restrictions.md)

## Four distinguishable sibling values outside the gap promise

There is an unconditional polynomial writer for an unrestricted pair of SAT siblings if a connected old print with loss **inside** the promise gap is permitted. Apply the same established proper perfect-completeness gap compiler independently to the two sibling restrictions. Each NO block loses between \(q=1/8-1/4096\) and \(1/8\) of its clauses. Weight their disjoint lengths in ratio \(43:85\). Use the earlier fresh-variable joins, polarity gauge and square-padding bound. They give weighted body length \(B\), \(1\le m/B\le257/256\), and \(N/m\le1\,671\,200\) on either printer. The construction operates on the public switched input, with a fixed tape and the same complete output in both roles. [Polynomial writer, including the proper gap reduction](three-values-of-one-physical-mean-on-adjacent-sat-restrictions.md#one-weighted-source-for-the-two-endpoints)

In order of truth pairs \(11,01,10,00\), let \(j=0,43,85,128\). Then \(jq/128\le v/B\le j/1024\). For each pair use the public score \((Ne-O)/B\) of an estimate \(e\) with \(|e-\mu'|\le\epsilon\). Its successive cuts are \(43/1024,128/1024,213/1024\). In the presence of up to \(2^{-32}N\) microscopic edits, put \(\delta=2^{-32}\), \(D=(257/256)1\,671\,200\), and \(\bar v=j/1024\). The established two-endpoint edit pressure bound gives the enclosure
\[
 \left[2jq/128-(\epsilon+\delta)D,\quad
       2\bar v+\frac{2(257/256+4\bar v/3)}{369}
       +(257/256)2^{-65}+(\epsilon+7\delta)D\right] .
\]
The cuts are inside the successive gaps by more than \(3/400\) in body units. Each role reads its coordinate from the decoded pair at the original \(2^{-26}\) tolerance. On both mixed truth pairs the old minimum lies strictly between zero and \(3m/32\). On \(00\) it exceeds the far threshold, and \(11\) is perfect. [Warm bound for a single secant and all microscopic edits](three-values-of-one-physical-mean-on-adjacent-sat-restrictions.md#pricing-the-actual-two-printers)

Consequently a uniform three-estimate list for **every** unpromised old source would yield \(P=NP\) by the same four-prefix pruning, now with these explicit identical tapes. On the four-level constructed image, four estimates do suffice: with the writer's public \(B,G\) and clean or registered edited data, center each of the four enclosures for the *mean* (remove the \(\epsilon D\) estimation allowance at both ends and use the actual \(N/B\) for converting units). The intrinsic width in body units is at most
\[
 1/2048 + 2(257/256+1/6)/369+(257/256)2^{-65}
                  +8\delta D < 0.0101 .
\]
By (1), \(2\epsilon N/B\ge 2\epsilon\,16\cdot19\cdot2276>0.0206\). Thus on this public construction the four-list is sharp unless \(P=NP\). The general upper bound in (6) concerns the promised family.

The checker tests (3) against 13,680 literal losses on 670 signed formulas, including 256 far cases, and projects both ordinary SAT queries at 752 pinned assignments and bounds. On the full clean anonymous and numbered inputs it reads 834,176 and 1,097,600 rows. On six indexed prints of over ten billion rows it recounts the affected signs of actual substitutions, checks independent minimizer counts and tests all 72 received-minimum interval endpoints. It also exercises the four-level writer on 765 actual sibling restrictions, 3,060 extreme readouts and 880 independent literal-row comparisons; both printer choices realize all four pairs. Indexed controls inspect selected clauses and use proved partition bounds for the thermal mean. [Exact reproducer](../experiments/check_three_estimates_for_the_registered_gibbs_mean.py)

    python3.13 -B experiments/check_three_estimates_for_the_registered_gibbs_mean.py
    python3.13 -B experiments/check_three_gibbs_levels_on_adjacent_sat_restrictions.py
    python3.13 -B experiments/check_printed_row_substitutions_and_the_gibbs_mean.py
    python3.13 -B experiments/check_matching_energy_queries_on_sibling_restrictions.py
