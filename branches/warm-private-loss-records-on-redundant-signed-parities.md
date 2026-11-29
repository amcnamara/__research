# Warm private-loss records on redundant signed parities

An observer receives the **whole vector** of counts of failed microscopic clauses, one count for every original parity row, from a fresh full Gibbs draw. Each row has its own four private ordinary-clause blocks. The observer knows the row addresses and may select the activity anywhere in \([3/4,1]\). For each printer there are connected bounded-occurrence parity systems of \(r\) rows on which the law of this entire record is, uniformly over every signing and every allowed activity, within \(\exp[-\Omega(r)]\) in total variation of a common product law at that activity. On the very same scopes one signing satisfies every ordinary source clause, and another forces more than \(3/32\) of the \(4r\) ordinary source clauses to fail. The two charge vectors may both be balanced.

This concerns an unrepeated draw with the signing hidden from the observer. Reading the equations themselves permits binary elimination. Repeating each row with fresh private names can change the raw law enough to separate the promises using the scalar ordinary mean. [Temperature response and repetition](the-temperature-response-of-a-received-ordinary-clause.md)

## The signed projection onto the complete loss record

Write \(a_j,b_j\) for the coefficients of the correct and failed single-orbit private polynomials \(A,B\), respectively. At activity \(t\), set
\[
 M_j=\frac{(a_j+b_j)t^j}{A(t)+B(t)},\quad
 R_j=\frac{(a_j-b_j)t^j}{A(t)+B(t)},\quad
 \theta(t)=\sum_j |R_j|.
\]
For \(3/4\le t\le1\), both printers have \(\theta(t)<1/320\). The certificate for the polynomial \(S(t)=A(t)+B(t)-320\sum_j|a_j-b_j|t^j\) expands \((4+4y)^{\deg S}S((3+4y)/(4+4y))\). All coefficients are positive. The degrees are 24 and 28. The smallest coefficients for the two printers are 1315195367451897906210816 and 4514640608223527100995422126080. At \(t=1\) the assertion follows either by evaluating \(S(1)\) or by its strictly positive leading transformed coefficient. [Literal coefficient checks](../experiments/check_warm_private_loss_records.py)

Let \(D\) be the binary row matrix, \(b\) the row charges and \(K=\ker D^\mathsf{T}\). Before normalizing, the law on vectors of observed counts is
\[
 U_b=M^{\otimes r}+
 \sum_{0\ne h\in K}(-1)^{b\cdot h}
 \bigotimes_{i=1}^r \begin{cases}R,&h_i=1,\\M,&h_i=0.\end{cases}
\]
Indeed, at row \(i\) the factor at a uniform raw word \(x\) is \(M+(-1)^{(Dx+b)_i}R\). The private names are disjoint at fixed raw word and common anchor, and the two anchor sections agree. Averaging the product over \(x\) selects exactly the displayed dual vectors. Thus, for \(\epsilon=\sum_{0\ne h\in K}(1/320)^{|h|}<1\), the normalizer lies in \([1-\epsilon,1+\epsilon]\). The normalized record is within \(\epsilon/(1-\epsilon)\) of \(M^{\otimes r}\) in total variation. This uses the true warm Gibbs distribution of the raw word.

## A connected family exceeding the ordinary gap

Take three disjoint classes of \(r/72\) variables and assign the \(r\) row labels uniformly to 72 slots per variable, independently in each class. Selecting \(j\) prescribed rows picks \(j\) distinct slots in each class. For their row sum to vanish, each occupied variable must be visited an even number of times. Odd \(j\) is impossible. For even \(j\), there must be a pairing of the selected rows such that each pair lands on two slots of the same variable. For any given pairing, consecutive pair exposures have success probability at most \(72/(r-j)\) for each second slot. There are at most \(j^{j/2}\) pairings per class. Therefore
\[
 \mathbb E\,|\{h\in K:|h|=j\}|
 \ \le\ \binom rj \left(\frac{72j}{r-j}\right)^{3j/2}
 \ \le\ [1710\sqrt{j/r}]^j\quad(2\le j\le r/100).
\]
The last inequality uses \(e<11/4\). Put \(d=\lfloor r/2^{24}\rfloor\). With probability tending to one the dual has no nonzero word through weight \(d\). Sum the displayed unweighted bound through \(\sqrt r\), where its base tends uniformly to zero, and then through \(d\), where the base is at most \(1710/4096<1/2\).

For \(d<j\le r/100\) multiply the bound by \(320^{-j}\). The resulting base is at most \(1710/3200<7/8\). For \(j>r/100\) the unrestricted bound \(\binom rj 320^{-j}\le(100e/320)^j<(7/8)^j\) suffices. By Markov's inequality the sum of these weighted terms is at most \((7/8)^{d/2}\) with probability tending to one. This proves the required exponential bound on a common family for the entire temperature interval. The choice of degree 72 allows the ordinary source promise while keeping the weighted tail small. [Earlier degree-24 uniform-raw construction](uniform-packet-failures-on-redundant-xor-clauses.md)

Two rows coincide as triples with total probability over all pairs at most \(\binom r2[71/(r-1)]^3=o(1)\). A component with \(k\) variables in any class must contain \(k\) in each, and its \(72k\) row labels must agree across the three classes. With \(s=r/72\), the probability of disconnection is at most \(\sum_{k=1}^{\lfloor s/2\rfloor}\binom{s}{k}^3/\binom{r}{72k}^2=o(1)\), since \(\binom r{72k}\ge\binom sk^{72}\). Thus one may take connected simple parity scopes.

The image of \(D\) has at most \(2^{r/24}\) words. The union of the radius-\(3r/8\) Hamming balls around that image has size at most \(2^{r(1/24+H_2(3/8))}\), where \(1/24+H_2(3/8)<1\) follows from \(3^9 5^{15}>2^{49}\). In particular there is a far signing even in the balanced slice. For even \(s\), setting half of the first class to one gives a balanced consistent signing. Each wrong parity forces exactly one failed ordinary source clause. The claim follows for every signing pair chosen this way. For \(T\) independent fresh records, even with past-dependent activities and printer choice, successive maximal couplings give total variation at most \(2T\epsilon/(1-\epsilon)\).

A finite control has nine variables in each class and keeps every triple \((i,j,k)\) with \(i+j+k\ne0\bmod9\), for 648 rows. A balanced signing has exact minimum 252, above the target 243. The code contains 6,978,348 balanced words. Enumerating all \(2^{25}\) assignments modulo the two even class flips gives 36 distinct third-class loss profiles. Averaging \(\prod_i(1+(-1)^{(Dx)_i}/320)\) over those assignments computes \(1+\epsilon\) exactly. Every pair of signings on these scopes has record total variation below \(0.00004827\) for either printer throughout the certified interval. This is a finite example of the probability bound. The asymptotic family above is an existence result. [Finite native and code controls](../experiments/check_warm_private_loss_records.py)

## The first differing physical loss moment

For a raw loss \(H\) of \(r\) parity rows, write \(G_H(z)=\mathbb E z^H\). Conditional private completion at activity \(t\) transforms its generating function to
\[
 G_F(z)=\left(\frac{A(tz)}{A(t)}\right)^r
        G_H\!\left(\frac{\rho(tz)}{\rho(t)}\right).
\]
For equal row counts, if two raw laws first differ in factorial moment \(\ell\), the order of the first differing received factorial moment equals \(\ell\) at \(0<t<1\) and \(4\ell\) at \(t=1\). This follows by composition at \(z=1\). The inner argument has a nonzero first derivative at \(t<1\), while at \(t=1\), \(\rho(z)-1=-(z-1)^4/16+O((z-1)^5)\).

For example, put an independent fair raw variable on every edge of a connected simple cubic graph with \(r\) vertices, and one proper parity check at each vertex. Its incidence matrix has image exactly the even vertex subsets, as is seen by solving on a spanning tree. At unit activity, the two signing parities give raw counts distributed as even and odd binomials. The difference of the received count generating functions equals \(2^{1-r}[(A(z)-B(z))/A(1)]^r\). The first unequal factorial moment is at order \(4r\), with exact difference \(2^{1-5r}(4r)!\). Direct enumeration on the four-vertex complete graph gives \(638512875/16\) at order 16 for both printers. [Complete projection check](../experiments/check_warm_private_loss_records.py)

    python3 -B experiments/check_warm_private_loss_records.py
