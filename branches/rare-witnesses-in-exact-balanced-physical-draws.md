# Rare witness reports in exact balanced physical draws

An explicit, scoreable witness guide gives an expected-polynomial-time proposal for the seven-window physical law with relative second moment \(1+o(1)\) while every exact sampler retaining one of its proposed original words needs exponentially many proposals in expectation. The examples are connected affine 3-CNFs with \(M=2^d\) witnesses. The algorithms may read every clause, choose adaptively between independent guide and fair raw samples, save past proposals, and use exact microscopic conditionals. The bound prices the requirement that the final named original report be within a specified edit radius of at least one sampled word.

On the original XOR path, with one witness suppressed by a factor \(2^{\lfloor d/2\rfloor}\), the optimal expected number of proposals at radii zero, one, two and three is asymptotic to
\[
           2^{\lfloor d/2\rfloor},\qquad 2^{\lfloor d/2\rfloor},
           \qquad 4/3,\qquad 1.                                               \tag{1}
\]
These are sharp proposal counts with unrestricted scoring and conditional completion. The executable balanced-template correction uses at most a constant factor more calls and polynomial expected work per call at fixed retained degree. On a second connected bounded-occurrence family with \(N\) actual raw names, the exponential bound survives \(\lfloor N/16384\rfloor\) informed edits. A single affine combination of two proposals, chosen with the probability below, supplies the missing mass and gives an exact polynomial sampler. The two constructions concern a particular guide and a particular constraint on the reported bits. [Balanced uniform-witness equivalence and registered calibration](completing-uniform-witnesses-on-the-balanced-physical-template.md)

## How much a second moment can hide

For a uniform target \(U\) on \(M\ge2\) witnesses put \(u=1/M\). Give one specified witness \(w_*\) probability \(p=u/2^j\), and each other witness mass \(b=(1-p)/(M-1)\). Write \(\mu\) for this guide. Then
\[
 C(U\Vert\mu)-1=\frac{(u-p)^2}{p(1-p)}
                =\frac{(D-1)^2}{MD-1},\qquad D=\frac up=2^j.                \tag{2}
\]
This is also the **sharp lower bound** on excess cost of any guide with worst ratio \(\max_w U(w)/\mu(w)=D\). Keep its least-probable atom and apply Cauchy–Schwarz on the other \(M-1\) atoms. Equality holds for the stated guide. In particular \(C\le1+\epsilon\) implies
\[
             D\le1+\frac{M\epsilon+\sqrt{M^2\epsilon^2+4(M-1)\epsilon}}2 .
\]
Taking \(j=\lfloor d/2\rfloor\) gives vanishing excess with exponential \(D\). Taking \(j=d-\lceil\log_2(8d)\rceil\) for large \(d\) gives excess \(O(1/d)\) and \(D=\Theta(M/d)\). On the affine families all weights are rational with polynomial bit length. To implement the guide, return the named witness with probability \(p\), otherwise draw a uniform nonzero message and add its linear codeword to \(w_*\). Membership and the two possible positive scores follow from the printed parity equations by elimination.

Use the registered physical calibration with fixed retained degree. Let \(m\) be the six-row program length, \(a=6m+2\) the orientation dimension, \(A\) the set of maximizers and \(B=|A|/M\) their common fiber size. The fixed-orientation physical weights on \(A\) have ratio at most \(e^\eta\), where \(\eta=o(1)\). The total weight outside \(A\) is at most \(\delta=e^{-16m}\) times the least weight on \(A\). Both bounds include both selector majorities under the specified matching observations. Generate a maximizing orientation uniformly over a draw from \(\mu\) with probability \(1-\nu\), and fair values of all orientation bits with probability \(\nu=2^{-m}\). Complete the resulting orientation by the actual named conditional law. On \(A\), compare pointwise with the uniform orientation of mass \(1/(MB)\), and on \(A^c\) use \(\sum_x\pi(x)^2\le\pi(A^c)^2\). This gives
\[
       1\le C(\pi\Vert Q_\mu)
          \le \frac{e^{2\eta}}{1-\nu}C(U\Vert\mu)
                         +\frac{2^a\delta^2}{\nu}=1+o(1).                  \tag{3}
\]
The fixed-orientation completion and maximizing-fiber generator are polynomial in the explicit printed size at this calibration. [Full-law comparison and executable conditional](completing-uniform-witnesses-on-the-balanced-physical-template.md#a-positive-proposal-for-every-physical-word)

## Exact transport through a bounded number of changed coordinates

Write the raw witness set as an affine translate of a binary linear code \(C\). For edit radius \(r\), let \(H\) be the span of **all actual raw difference words of weight at most \(r\)**, \(L=|H|\), \(S=w_*+H\), and \(a_S=p+(L-1)b\). Every two witnesses within \(r\) sites belong to the same \(H\)-coset. An algorithm keeping an edited guide word can output a member of \(S\) only after seeing one there. Its probability for a uniform target must be \(L/M\).

In general, for a stopping algorithm let \(T\) be the number of independent proposals obtained. If a specified report event requires at least one eligible proposal, and the conditional eligibility probability of each new proposal given its entire pre-draw history is at most \(a_0\), its output event probability is at most \(a_0\,E T\). Indeed sum the indicator of a successful proposal over the calls, using that the decision to make call \(i\) is known before the draw. This permits arbitrary selection among earlier words, stopping and postprocessing. For guide calls alone the bound is \(E T\ge L/(Ma_S)\).

The bound is attained exactly. Fix a basis \(g_0,\ldots,g_{h-1}\) of \(H\) consisting of legal moves. In \(S\) join each nonroot word to the one obtained by clearing its highest nonzero basis coordinate. A vertex with last coordinate \(j\) has subtree size \(t=2^{h-1-j}\), including itself. Each nonroot starts with mass \(b\), with desired mass \(a_S/L\), and its individual excess is \((b-p)/L\). Move the sampled word to its parent with probability
\[
                          \frac{t(b-p)}{Lb}.
\]
This lies in \([0,1]\). A vertex receives its children's subtree excesses and sends its own subtree excess, so after this single move every word in \(S\) has mass \(a_S/L\), including the root. Outside \(S\) accept unchanged with probability \(a_S/(Lb)\). All output atoms now have the same unnormalized mass. Repeating the whole trial gives an exactly uniform witness at the optimal expected cost
\[
                            T_r=\frac{L}{M[p+(L-1)b]}.                      \tag{4}
\]
Every accepted output differs from its sampled proposal in at most \(r\) original bits. The move describes one randomized output operation even for a vertex deep in the tree. The algorithm uses polynomial work per trial given the short basis. The path and the positive-distance family below supply bases for the claimed radii. For \(r=0\) the accept probability on any supplied word is the certified minimum score \(p\) divided by its actual score. More generally a certified floor \(c\le\min\mu\) gives exact uniformity by accepting with \(c/\mu(x)\) and mean cost \(1/(Mc)\).

## Fair proposals, nonmaximal reports and exact physical draws

Let \(X\) be the absolute original report obtained from the 24 named outputs at the first parity site of each original cycle. On every maximizing orientation it equals the original witness. For a set \(S\) of \(L\) witnesses, including its possibly nonmaximal physical reports gives
\[
 \frac{L/M}{e^\eta+\delta/(MB)}
    \ \le\ \pi(X\in S)\
    \le\ e^\eta L/M+\delta/(MB).                                             \tag{5}
\]
Use the least maximizing weight to bound the numerator and denominator in opposite directions. Any nonwitness report has mass at most \(\delta/(MB)\). Thus a rare single witness has physical probability \((1+o(1))/M\), even if its maximizing mass is distributed over very many guard and padding choices.

Allow the algorithm to choose each fresh proposal either from \(\mu\) or from the uniform \(N\)-bit raw cube. A fresh fair orientation from the physical comparator has this fair raw marginal. If the final report must be within \(r\) bits of one proposal, the preceding stopping argument gives the full physical lower bound
\[
 E T\ \ge\
 \frac{(L/M)/(e^\eta+\delta/(MB))}
      {\max\{a_S,\ |S+\mathcal B_r|/2^N\}},\qquad
 |S+\mathcal B_r|\le L\sum_{i=0}^r {N\choose i},                            \tag{6}
\]
where \(\mathcal B_r\) is the raw Hamming ball. It applies to any randomized computation with classical independent sample access, including quantum processing of those samples. A total-variation allowance \(\tau\) subtracts at most \(\tau\) from the numerator before taking its positive part. With a hard cap \(t\) the event probability is at most \(t\) times the displayed one-call eligibility bound.

For a matching upper bound on **proposal count**, mix one trial of the edited guide correction with a fair raw report of probability \(\nu=2^{-m}\). Including the possible guide rejection, the subprobability output at \(x\) is
\[
                g(x)=(1-\nu)\frac{\mathbf1_{x\in w_*+C}}{MT_r}
                                    +\nu 2^{-N}.
\]
Here \(C\) denotes the difference code. By (5) each ratio \(\pi_X(x)/g(x)\) is at most
\[
 D_{\rm raw}=\max\left\{\frac{(e^\eta+\delta/B)T_r}{1-\nu},
                              \frac{2^N\delta}{MB\nu}\right\}
                         =(1+o(1))T_r .
\]
One may thin a proposed \(x\) with probability \(\pi_X(x)/(D_{\rm raw} g(x))\) and then draw its true conditional microscopic coordinates. This is a proposal-count comparison with exact scores, obtainable by finite enumeration. Equivalently any rational upper envelope with the same asymptotics suffices. The calibrated program has \(m\ge N\). When fair eligibility is at most \(a_S\), (6) and this correction give an asymptotic optimum \((1+o(1))T_r\) for the physical law.

An executable alternative avoids enumeration of \(\pi_X\). Use (4) to supply independent uniform witnesses to the published balanced-template acceptance race. That race uses a bounded expected number of uniform maximizers and fair orientations, and includes all nonmaximal physical states. Its nonmaximizing acceptance branch retains its fair orientation. Thus the expected number of raw proposals is \(O(T_r)\), with polynomial expected operation cost per raw proposal plus polynomial overhead in the explicit print. Without edits, pure fair raw rejection also gives a uniform witness in \(2^N/M\) expected samples. The optimum for the logical target when both sources are available and \(r=0\) is exactly \(\min\{1/(Mp),2^N/M\}\) by the single-witness event. [Exact physical race and inverse correction](completing-uniform-witnesses-on-the-balanced-physical-template.md#correcting-the-proposal-without-knowing-the-number-of-maximizers)

## Two and three edits on the original path

On the connected raw path of \(k\) triples, the \(d=k+1\) path vertices \(x_0,\ldots,x_k\) are arbitrary and the \(k\) increments are their neighboring XORs. Here \(N=2d-1,\ M=2^d\), and each parity is printed with four proper clauses. A difference has full raw weight equal to the number of changed path vertices plus the number of transitions in their binary change pattern. For \(k\ge3\), there is no weight-one difference, and a word of weight two must be one endpoint and its single incident increment. The two independent endpoint choices therefore generate a group of size four. Every interior vertex together with its two increments has weight three, giving a basis of the full code at radius three. Thus \(L=1,1,4,M\) at the four radii in (1).

For \(j=\lfloor d/2\rfloor\), fair eligibility at radius at most one is at most \(2d/2^{2d-1}<p\) eventually. At radius two it is at most \(4(1+N+\binom N2)/2^N\ll a_S\), and at radius three \(a_S=1\). Equations (4)–(6) give (1), including the original microscopic law. For the stronger suppression \(j=d-\lceil\log_2(8d)\rceil\), the fair bound through one edit is at most \(4d/M^2\le p\). The cost at zero or one edit is then \(\Theta(M/d)\) while (3) still tends to one. At two edits the mean still tends to \(4/3\). At three edits one guide draw suffices for an exactly uniform witness. [Original connected input and direct generator](completing-uniform-witnesses-on-the-balanced-physical-template.md#a-connected-source-with-an-implemented-witness-generator)

## Linear edit budgets on a connected proper source

Let \(n\) be divisible by six. Draw three independent uniform partitions of the primary sites into sets of six. Impose even parity on each set. There are at most \(n/2\) independent equations, so the dimension \(d\) satisfies \(n/2\le d\le n\).

For a fixed support of size \(t\), every block in one partition can contain an even number of its sites only if they can be paired within their blocks. Odd \(t\) is impossible. There are at most \(t^{t/2}\) pairings. For one specified pairing, expose the two random positions of each pair in turn. Once the first position is known, at most five positions in its block remain eligible, out of at least \(n-t+1\). The three partitions are independent. A union bound over supports of size \(t\le n/4096\) gives
\[
 {n\choose t}\left(\frac{5t}{n-t+1}\right)^{3t/2}
 \le \left[\frac{e5^{3/2}\sqrt{t/n}}{(1-t/n)^{3/2}}\right]^t.
\]
The bracket is below \(1/2\) throughout this range, and tends to zero for fixed \(t\). Summing shows that with probability tending to one the primary code has minimum distance greater than \(n/4096\).

For each six-site check on \(a,b,c,d',e,f\), create three fresh helpers \(u,v,w\) and use the four proper triples imposing
\[
         u=a\oplus b,\quad v=u\oplus c,\quad w=v\oplus d',\quad w=e\oplus f .
\]
For every successive pair of primary sites add a fresh helper equal to their XOR to connect all primary sites. Print all equations by their four forbidden ternary corners. The source has \(N=7n/2-1\) raw names and \(12n-4\) distinct signed clauses. Each site occurs in at most five equations. Every helper is unique for a fixed primary word, so the full solution space has the original dimension and its raw distance is at least its primary distance. Hence \(H=\{0\}\) at \(r=\lfloor N/16384\rfloor\). Even the looser fair Hamming fraction through \(N/64\) is at most \(2^{-N(1-H_2(1/64))}<2^{-3N/4}\), using binary entropy \(H_2\). Since \(N\ge3n\), this is smaller than \(M^{-2}\). For either suppression schedule above, (6) gives \((1-o(1))2^j\) expected proposals, and the upper estimate gives \((1+o(1))2^j\). This is exponential in actual raw names and superpolynomial in the polynomially enlarged physical print. The random construction gives growing inputs with the distance certificate. The direct affine generator works on every choice of the partitions, independently of its distance.

## How two guide words restore the rare mass

There is an exact positive control that needs no reliable supply of the special witness. Translate by the known \(w_*\). Every nontrivial character of the code has Fourier expectation \(p-b=-c\) under the translated guide, where \(c=b-p\ge0\). The XOR of two independent such draws has expectation \(c^2\) on each nontrivial character. With probability \(c/(1+c)\) use the first guide word. Otherwise emit \(X_1\oplus X_2\oplus w_*\). Each nontrivial expectation of the translated output is zero, giving an exactly uniform witness. When \(c=0\) the first draw already suffices. A collision \(X_1=X_2\) supplies the rare word on the second branch. This construction would also work if \(p=0\). It uses at most two independent guide words, their known two masses and the affine closure. On the positive-distance family a change of the output witness costs a linear number of raw edits. Composing this uniform source with the exact physical generator accounts for all named outputs.

Alternatively, group the four original clauses of each signed parity scope, recover the parity right side, solve the linear system and draw a uniform coefficient vector in its nullspace. This input-only algorithm supplies the same native generator without any guide. The general SAT sampling and conditional complexity objectives remain open. [Implemented guide, edit transport and exact-sampler adapter](../experiments/retained_witnesses_for_exact_balanced_completion.py)

The checker compares 3,240 target-set cut constraints, 12,108 edit transitions, 16,368 two-witness combinations and 1,165,088 literal path row scores. Three connected partition fixtures have full distances \(8,9,10\) at \(41,62,83\) raw names. It checks all witnesses, including every determined helper, and 9,840 adaptive source choices on finite positive microscopic laws. Eight maximizing orientations in the actual 131,042-bit format pass 174,720 program rows in total, with 192 individually indexed output names tested. Sixteen complete microscopic draws on a dispersed miniature exercised both branches of the guide proposal. At \(d=42\) the logical excess moment is \(4.7683670\cdot10^{-7}\) and the zero-edit mean is \(2,097,152\). [Literal and transport checks](../experiments/check_retained_witnesses_for_exact_balanced_completion.py)

    python3 -Bu experiments/check_retained_witnesses_for_exact_balanced_completion.py
