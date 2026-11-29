# The importance cost of an unverified witness tag

On a connected 30,715-clause source with 1,344 hidden signs, a reporter using 336 coherent indexed reads, zero guide draws and zero tag checks gives **full physical reverse second moment below \(1+2^{-61}\)** after completing its frozen raw report. The corresponding classical raw reporter with the same budgets has full moment above \(2^{623}\). Even with one classical tag check added, an exactly uniform witness from the coherent reporter still costs more than \(2^{184}\) independent guide draws in expectation. The proposal can output an invalid tag. Its full physical law includes that possibility, every named auxiliary and all microscopic colors. [Literal source and the exact checked-witness price](certifying-one-hidden-witness-after-coherent-sign-reads.md)

## Optimal moment with a mean guide budget

The input indexed by \(J\in\{0,1\}^k\) has public common witnesses \(H\) and one further witness \(v_J\). Put \(p=(|H|+1)^{-1}\) and let \(U_J\) be uniform on these witnesses. Each independent guide draw returns \(v_J\) with probability \(e\) and otherwise an independent uniform word in \(H\). Permit no tag checks in selecting the raw report, at most \(b\) coherent indexed reads on every run and at most \(A\) guide draws in expectation on each input. Any original bit string may be returned. Define
\[
 h=2^{-k}\sum_{i\le b}\binom ki,\qquad z=\min(eA,p),\qquad
 z_0=\frac{p\sqrt h}{1-p+p\sqrt h}.
\]
Here and below the sum starts at zero. For \(h<1\) the optimal worst-input reverse moment is exactly
\[
 \inf_Q\max_J C(U_J,Q_J)=
 \begin{cases}
 \displaystyle\frac{((1-p)\sqrt h+p)^2}{h+(1-h)z},&0\le z<z_0,\\[6pt]
 \displaystyle\frac{(1-p)^2}{1-z}+\frac{p^2}{z},&z_0\le z\le p .
 \end{cases}                                                   \tag{1}
\]
At \(h=1\) an exact uniform report requires zero guide calls. In particular the optimal no-guide cost for every \(h\) is \((1-p+p/\sqrt h)^2\). The classical result has exactly the same formula with \(h=2^{b-k}\).

For the lower bound take a uniform hidden input. Split histories by whether an outlier guide word has appeared. Its arrival probability is at most \(eA\) by summing conditional expectations over calls. On histories without an arrival, let \(g\) be the unconditional probability that an active tag is proposed. Its contribution to the correct-tag probability is at most \(hg\). Indeed each refined terminal amplitude from the common-only, abort-on-arrival simulation is band-limited to weights through \(b\). Thus its squared value at its single reported tag is at most \(h\) times its total squared mass over inputs. Sum over output transcripts. This inequality holds for weighted, adaptively stopped histories and for selective reporting after observing the measurement. For classical reads each such transcript has at least \(2^{k-b}\) equally likely consistent tags. In both cases an interrogation attaining the bound gives hit probability \(h\) on every input. [Fourier evaluation bound and attaining circuit](certifying-one-hidden-witness-after-coherent-sign-reads.md)

Let \(a\) be the averaged mass of tagged reports on histories with an arrival, including incorrect ones. Then \(a\le eA\), the mean correct mass is at most \(a+hg\), and the mean common mass is at most \(1-a-g\). Applying Cauchy–Schwarz within the common sector and Jensen's inequality to the reciprocal sector masses bounds the worst moment below by
\[
     \frac{(1-p)^2}{1-a-g}+\frac{p^2}{a+hg}.
\]
For \(eA<p\) a minimizing allocation can use \(a=eA\). Increasing \(a\) at the expense of \(g\) preserves the common mass and increases the correct mass until \(g=0\) or \(a=eA\). If guesses have run out, the two-sector expression at \(g=0\) decreases as \(a\) increases toward \(p\). For \(eA\ge p\) the universal lower bound one applies. At \(a=z\), differentiation on \(0\le g\le1-z\) gives
\[
       g=\frac{\big[p\sqrt h(1-z)-(1-p)z\big]_+}{(1-p)h+p\sqrt h}.
\]
When this is positive the relation \(q_{\rm correct}+h q_{\rm common}=h+(1-h)z\) yields the first line of (1). At \(g=0\) substitution gives the second line.

To attain equality, choose a branch of probability \(z\) on which the guide is drawn until the first active word, then report it. On the remaining branch, use the unverified interrogation with probability \(g/(1-z)\), otherwise sample the public common code. The cost is \(z/e\) expected guide draws. Each common atom, correct-tag probability and total guessed mass have the values used in the lower bound, separately on every input. The mixed coin can be implemented exactly for rational input budgets. Compare successive dyadic intervals for a uniform \(u\in[0,1]\) with the condition
\[
 p^2(1-u)^2h>(1-p)^2\left(hu+\frac z{1-z}\right)^2 .
\]
It holds exactly below the desired probability. At most one interval at each bit depth straddles the boundary, so the expected bit and arithmetic costs are polynomial. The implementation also produces certified rational enclosures for (1) by integer square root. [Exact coins and proposal](../experiments/importance_of_unverified_hidden_witnesses.py)

## Completing the actual balanced orientation

Let \(R\) be the right hand side of (1). In the registered physical law write \(m\) for the program length, \(q=6m+2\), \(F\) for the equal maximizing fiber size, \(\delta=e^{-16m}\), \(\zeta=\delta/(MF)\) and \(\eta=o(1)\) for the registered maximizing log-weight oscillation. Write \(C_{\rm full}^*\) for the best worst-input full moment under the raw budgets above with arbitrary subsequent completion preserving the chosen report. Then
\[
 \frac{R}{(e^\eta+\zeta)^2}
 \ \le\ C_{\rm full}^*\
 \le\ \frac{e^{2\eta} R}{1-\nu}+\frac{2^q\delta^2}{\nu},
 \qquad \nu=2^{-m}.
\]
For the lower bound, the true common and correct-tag masses are bounded below respectively by \((1-p)/(e^\eta+\zeta)\) and \(p/(e^\eta+\zeta)\). The same two-sector calculation applies.

For the upper bound use a fair orientation with probability \(\nu\). Otherwise first freeze the prescribed raw report. If it satisfies the input, draw the original uniform maximizing orientation in its fiber. If it fails, choose an orientation whose raw positions equal that report, with every other bit zero. Complete the chosen orientation using the exact microscopic conditional law. The signed print is available to this filling stage, which always preserves the raw bits and never retries a report based on its validity. On each maximizing fiber the valid raw component provides the required lower proposal mass, giving the first term of the upper bound. The fair branch supplies at least \(\nu/2^q\) everywhere in orientation space, and the total target mass outside the maximizing set is at most \(\delta\). Exact microscopic conditioning cancels its likelihood ratio. [Named orientation and conditional completion](completing-uniform-witnesses-on-the-balanced-physical-template.md)

## Two different query thresholds on the same print

For \(d/k\to\gamma\in(0,1/2)\), put \(|H|=2^d\). With zero guide draws and no checks the cost tends to one at any fixed query fraction above \(H_2^{-1}(1-2\gamma)\), taking the inverse on \([0,1/2]\). At a fixed fraction below it the cost is exponential in \(k\). Indeed \(R=(1-p+p/\sqrt h)^2\) and \(h=2^{-k(1-H_2(b/k))+O(\log k)}\) for \(b/k\le1/2\). For exact witness output with a tag check, the zero-guide threshold is the larger fraction \(H_2^{-1}(1-\gamma)\). Without the check and with exact support, all \(k\) queries are needed for zero guide cost. These are fixed-margin assertions. Formula (1) and the finite checked price give the actual integer endpoints.

For a literal comparison take an affine chain of \(d-1\) cells on \(2d-1\) original variables, the connected active-tag printer on \(k=7d\) cells and \(b=\lfloor k/4\rfloor\). Set \(e=(d+1)p^2\). Here \(1/7<1-H_2(1/4)<2/7\), so \(p^2\ll h\ll p\). Unverified coherent reports with zero guides give full moment \(1+o(1)\), while even checked exact witness output requires \((1-o(1))M/(d+1)\) guides. With classical bit queries and no guides or checks the physical moment grows at least as \(2^{(13/28-o(1))k}\).

For \(d=192\), the checker used exact rational bounds at the actual indexed program length to enclose coherent full cost below \(1+2^{-61}\), classical full cost above \(2^{623}\), and checked exact guide cost above \(2^{184}\). There are 30,715 literal proper clauses. Five printed sizes gave certified full excess exponents \(1,5,13,29,61\), meaning upper bounds of \(2^{-j}\) on the excess. This separation uses efficient manipulation of a structured source and a counted sign oracle in the raw stage. The general conditional complexity objective remains open.

The checker compared the optimal value with 84,150 feasible rational allocations, 378 interior optima and 216 endpoint optima. It exercised the exact sampler on 672 raw proposals including 49 invalid guesses. It tested both sides of the physical transfer on 49,920 finite microscopic atoms. On the registered one-site proper normalization it verified eight 131,042-bit orientations for retained valid and invalid reports. A separate parity fixture produced sixteen complete microscopic draws with both named bits and colors checked. [Finite and literal reproducer](../experiments/check_importance_of_unverified_hidden_witnesses.py)

    python3 -B experiments/check_importance_of_unverified_hidden_witnesses.py
