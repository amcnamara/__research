# Equal native losses have different physical weights on the Fano chain

Take the original connected chain of \(k\) blocks of 228 signed NAE rows, with its four private exterior sites per Fano packet. At **every original fixed compiler strength** \(a,J,K\) there is a legal private-edge order on the unmodified source for which the following holds. Let \(X\) be the \(137k+1\) raw bits and let \(f(X)\) be the entire vector of failed ordinary clauses, including both complementary OR clauses of each NAE row. Every proposal giving equal raw atom weights at equal \(f(X)\) has full relative second moment
\[
                    C(\pi,Q_{\rm full})\ \ge\ \tfrac14 e^{c_a k}
                     \qquad(k\ \text{sufficiently large}).             \tag{1}
\]
This covers arbitrary mixtures of native Gibbs laws \(Q_\tau(x)\propto\tau^{V_{\rm NAE}(x)}\) at arbitrary size-dependent temperatures \(0<\tau\le1\), with any independent fair fallback and any physical completion given \(X\). The proof sums all selector sectors. The native sampler can nevertheless produce a perfect word with probability \(1-2^{-(137k+1)}\) or higher by an explicit rational temperature choice.

The distinction occurs *within* the native zero-loss fillings of one packet. At a positive density of locations the full physical law favors setting a free exterior bit to zero, although both of its values give exactly the same truth values for every printed source clause. [Linear NAE chain and packet polynomials](a-strict-gram-obstruction-on-a-linear-nae-core.md#recognition-contraction-and-the-exact-packet-weights) · [Physical compiler](interior-selector-marginal.md)

## The native fillings and the private-edge order

For each of the six types of a block the printed source has four type copies. Each choice of three of them as ports has a private four-site exterior \(v_0,v_1,v_2,v_3\). Its six rows are \(\operatorname{NAE}(p_i,v_s,v_t)\), with \(p_i\) matched to one of the three perfect matchings \(01|23,02|13,03|12\). Use the printed order with the port first on both complementary OR clauses, exactly as in the source construction. The exterior bits have native degree three and occur in no other packet. Summing the sixteen private words gives the native loss generators
\[
 A(\tau)=5+6\tau+4\tau^3+\tau^6,\qquad
 B(\tau)=10\tau+5\tau^2+\tau^4
\]
on equal and unequal ports respectively. Conditional on three zero ports, both \(0111\) and \(1111\) are among the five zero-loss exterior words. In both cases all twelve source OR clauses in the packet are true.

Choose the packet on copies \(0,1,2\) of the first \(z_e\) type in every block. None of these ports participates in a block join. Set aside \(x=v_0\) as the test bit, and choose 32 distinct donor raw sites from the 92 private Fano exteriors outside its packet in that block. Each donor's variable pin is controlled by \(T\lor\neg v\), so all its \(a\) private letters are true when \(v=0\), at either selector value. An eligible block has all its three ports zero, its three companions \(v_1,v_2,v_3\) one and its 32 donors zero. All 38 prescribed sites are distinct across blocks.

Put into one list the variable-pin clause of \(x\) and the five guarded compiler clauses of each of its six incident ordinary OR clauses. These 31 units contain every occurrence of \(x\) and all six associated private gate bits. In each unit place all \(a\) copies of the clause consecutively. Put one of the 32 entire donor pins before the list, between each two successive units and after the list. Place the block lists consecutively in source order and put the remaining body letters and the twisted probe outside the lists. Use any legal bijection of selector slots to the original roles. This realizes the layout using only original edges and repetitions, for all \(k\). Fix lexicographic order wherever the construction allows a choice.

Hold all other Boolean variables and all ternary spins fixed. A companion or donor flip changes at most \(7a\) actual factors, from its variable pin and its six trailing OR clauses. A port flip changes at most \(105a\), since it has degree thirteen and each signed NAE occurrence contributes two OR clauses with at most four guards depending on a given literal. Each changed weight lies in \(\{341,342\}\). Write
\[
     e_d=[1+(342/341)^{da}]^{-1},\qquad b=e_{105}^3 e_7^{35}.
\]
Each prescribed bit has conditional probability at least its corresponding floor, also after any other exterior observations are summed out. Reveal the 38 bits of each block in succession. Its eligibility probability given the preceding reveals is at least \(b>0\). Thus under the **full physical law** the number \(M\) of eligible blocks satisfies \(\Pr_\pi(M<bk/2)\le e^{-bk/8}\).

## The physical odds with all six private gates summed

Write \(T,F\) for the positive transfer letters of a true or false private edge with its undemanded outgoing bridge. Use the same scaling for both letters. Write \(\Lambda,u,v\) for the Perron eigenvalue and right and left eigenvectors of \(T\), with \(v^\top u=1\), and let \(\Pi=uv^\top\). A whole false unit between Perron projectors has the scalar weight
\[
    \theta=\frac{v^\top F^a u}{\Lambda^a},\qquad
    \lambda\rho^{-2a}\le\theta\le\lambda\rho^{2a},
    \qquad \tfrac12\lambda\le\theta\le 2\lambda<1/2.                  \tag{2}
\]
Here \(\lambda=((15\cdot341+3)/(15\cdot341+5))^a\le2^{-96}\) and \(\rho=(1024^K+2)/(1024^K-1)\). To check (2), compare an \(a\)-letter false run with an \(a\)-letter true run in a closed trace with a further \(j\) true letters. Changing \(a\) private controls changes their isolated normalizer by \(\lambda\) and the connector correction by factors at most \(\rho^{2a}\) in either direction. Let \(j\to\infty\). The compiler gives \(\rho^{2D_1}\le2\) with \(D_1\ge a\). [Local bridge comparison](interior-selector-marginal.md#is-bridge-controlled-edges-on-a-single-positive-ring)

At an eligible bit, first replace its 32 true donor runs by \(\Lambda^a\Pi\). For one printed triple with port zero and other exterior one, the two literal triples of its complementary ORs are \((0,x,1)\) and \((1,1-x,0)\). In a guarded OR the gate demand is \(g=S\land\neg\ell_1\), where \(S\) denotes that clause's selector. A wrong demand costs one failed guard. The tail costs one more failure when \(g=1\) and both trailing literals are zero. For \(x=0\) both tails contain a true literal, so the two gate sums are \(1+\theta\) each. For \(x=1\) the positive clause still contributes \(1+\theta\). In the negative clause the first literal is true, so the demand is zero at **either** selector value. Gate zero contributes one and gate one contributes \(\theta^2\). This gives \(1+\theta^2\). None of these four sums depends on the clause selectors. The raw bit is free and the six incident gates are integrated in this comparison.

Multiply over the three incident NAE rows. The additional variable-pin factor is \(\theta^{(1-T_x)x}\), where \(T_x\) denotes the pin selector. Therefore at every fixed setting of all remaining Boolean variables the projected zero-to-one odds are
\[
       R_{\Pi}=\left(\frac{1+\theta}{1+\theta^2}\right)^3
                         \theta^{-(1-T_x)},\qquad \log R_{\Pi}\ge\theta. \tag{3}
\]
Indeed \(\log(1+\theta)-\log(1+\theta^2)\ge(\theta-\theta^2)/(1+\theta)\ge\theta/3\). The physical pin favors the same value as the gate sums at both possible pin settings.

The original \(a\) donor letters per gap already give adequate precision, uniformly in \(K\). Put \(W=1024,\ s=W^{-K},\,D=\operatorname{diag}(1,2,2)\) and \(d=(1,\sqrt2,\sqrt2)^\top\). The true letter is diagonally similar under \(D^{1/2}\) to
\[
       (W-s)dd^\top+3sD.
\]
Its top eigenvalue is at least \(5(W-s)>5000\) and at most \(5(W-s)+6s\). Its other eigenvalues belong to \([0,6s]\). For its positive unit Perron vector \(\phi\), \(d^\top\phi\ge1\), so the eigenvalue equation gives \(\phi_i\ge(W-s)/\Lambda>1/6\). The diagonal conjugation cancels from the relative entrywise error. Consequently
\[
       \left|\frac{(T^a)_{ij}}{\Lambda^a\Pi_{ij}}-1\right|
            \le36(6s/\Lambda)^a\le36\cdot500^{-a}=v_a .
\]
In a nonnegative trace the 32 replacements cost factors \(e^{\pm64v_a}\), also after summing the six private gates. Since \(\lambda>2^{-a}\) and \(a\ge3\), \(128v_a=4608\cdot500^{-a}\le\lambda/4\). Only the chosen eligible block's 32 runs have been replaced. The entire other physical ring, including the exceptional bridge, may be kept in the trace. [Literal true transfer](three-rates-in-a-physical-xor-block.md#an-existing-tail-clause-records-the-parent-pair)

Combining (2) and (3) gives actual conditional log odds at least \(\lambda/4\). In particular the physical zero probability is at least \(1/2+\delta\), where \(\delta=\lambda/32\). This follows from \((1-e^{-y})/[2(1+e^{-y})]\ge y/8\) at \(0\le y\le1\). The inequality holds after any subset of the other raw bits or auxiliary variables is summed out as long as this block's eligibility conditions remain fixed. Both selector majorities are included with their full physical weights.

## Reverse moment and passing probability

Let \(E\) be the raw word outside the \(k\) test bits. More generally than in (1), allow any normalized raw proposal \(Q_X(x)=F(E(x),f(x))\), with an arbitrary nonnegative function \(F\). Given \(E\) and even all ineligible test bits, the remaining eligible bits under \(Q_X\) are jointly uniform at every positive-mass record. Switching their values changes none of the original OR flags. This assertion persists under any mixture of such proposals.

Consider the raw event \(A_*\) that \(M\ge bk/2\) and at least a proportion \(1/2+\delta/2\) of its eligible test bits are zero. At a fixed exterior, the physical conditional lower bias applies successively to every eligible bit with the earlier values retained. Conditional binomial domination and Hoeffding's inequality give
\[
       \pi(A_*)\ge1-e^{-bk/8}-e^{-\delta^2bk/4},\qquad
       Q_X(A_*)\le e^{-\delta^2bk/4}.
\]
Projection to this event and Cauchy–Schwarz prove (1) with \(c_a=b\lambda^2/4096\). In fact if the largest raw weight ratio among words with the same \((E,f)\) is at most \(e^{u_k}\), the uniform conditional estimate loses at most that factor, giving \(C\ge \tfrac14 e^{c_a k-u_k}\). Thus sublinear log-weight variations on the fibers still give exponential cost.

The native models themselves are evaluable. The \(A,B\) factors sum the disjoint packet exteriors. Consecutive blocks share just one core bit, so a two-state transfer after a constant-size block enumeration normalizes and samples each native law, with polynomial bit complexity for a rational tuning of polynomial bit length. There is at least one zero-loss source word. At \(\tau=2^{-2(137k+1)}\), the combined native weight of all positive-loss words is at most \(2^{137k+1}\tau=2^{-(137k+1)}\). This gives the claimed perfect-word probability even though (1) holds for the same law and an exact physical completion. The printed contraction procedure also returns a perfect word deterministically. [Constructive source recovery](a-strict-gram-obstruction-on-a-linear-nae-core.md#recognition-contraction-and-the-exact-packet-weights)

As a positive control on one homogeneous scalar layer, with every selector equal to one and penalty \(\theta\), a complementary OR pair gives an additional factor \((1+\theta^2)/(1+\theta)\) each time its *last two* literal values agree, and a factor \(2\theta/(1+\theta^2)\) for a native failure. These multiply a common \((1+\theta)^2\) per row. The first statistic distinguishes the two eligible fillings. Computing its homogeneous transfer on the printed chain preserves the bounded width. The full physical odds in (3) required restoring the ternary ring.

The checker enumerates the 128 native packet inputs and compares complete vectors of \(456k\) ordinary flags on 414 one-, three- and seven-block words. At 384 scalar selector settings it independently sums the six literal private gates. It also sums all gates in each full 31-unit local matrix, retains both ternary boundary indices and compares all 4,608 resulting entrywise odds for four small repetition/spacer choices. Their zero-to-one minima range from \(1.000586166747\) to \(1.001758154436\). The small repetitions exercise the literal comparison. The uniform bound (1) uses the original strength inequalities. [Exact reproducer](../experiments/native_loss_on_the_physical_fano_chain.py)

    python3 -B experiments/native_loss_on_the_physical_fano_chain.py
