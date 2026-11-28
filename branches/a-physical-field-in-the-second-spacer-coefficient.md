# A physical field in the second spacer coefficient

Moving two repeats of the same native work control one true buffer closer can favor an odd physical parity while preserving its entire first-order spacer score. With \(a\) work repeats, use the first two repeats of each of the 504 distinct copy controls of a chosen parity site. Write \(c\) for one such Boolean control and \(1\) for an existing selector-equality letter, true in the homogeneous chart. Replace the six-letter list \(c,1,1,c,1,1\) by \(c,1,c,1,1,1\). Give each block at least two true buffers on its left and right, with the final two in the displayed lists serving as right buffers. The change in the quadratic coefficient of the log color mass is exactly
\[
                    g\,{\bf1}[c=0],\qquad g=12/533125.
\]
The preceding first-order model assigns zero field to this operation. After all work and all path parents are averaged at fixed homogeneous phase \(b\), its quadratic contribution at a marked parity \(z\) is \(g\,v_b(z)\). In particular its odd-minus-even difference is \(g\gamma_b>g/2\). All letters can come from the original inventory. This calculation also has a local error estimate for the actual physical log mass at finite strengths. [Native control loss and homogeneous work measures](signed-pair-interactions-from-physical-row-order.md#two-distinct-controls)

## Two consecutive open spacers

After right-color elimination the adjacent spacer \(j\) has multiplier \(1+\theta f_j\), where \(\theta=3/(1024^{k_s+1}-1)\). Away from the demand, \(f_j=1/3\) after a false control and \(f_j={\bf1}[u_j=u_{j+1}]\) after a true control. Conditional on the homogeneous phase and a complete Boolean work word, the closed left colors \(u_j\) are independent. Their laws on ordinary letters are \(q_0=(171,341,341)/853\) and \(q_1=(1,2,2)/5\). Let \(h(a,b)=\mathbb Ef_j\) for successive controls \(a,b\), and write
\[
            k(a,b,c)=\mathbb E[f_j f_{j+1}]-h(a,b)h(b,c).
\]
This covariance vanishes when \(a=0\) or \(b=0\). At \(a=b=1\) it is
\(\sum_l q_1(l)^2q_c(l)-h(1,1)h(1,c)\).
For any fixed truth word the first two log coefficients are
\[
 A=\sum_j h_j,\qquad D=\sum_j k_j-\tfrac12\sum_j h_j^2 .
\]
All pairs of distinct, nonadjacent spacers factor on the independent colors. The demanded step and probe use their own \(h,k\) in this formula. Isolate them with the surplus equality buffers. [Literal color laws and exact reduced spacer](obtaining-the-physical-parents-on-the-printed-xor-path.md#the-right-endpoint-gives-an-extra-spacer-step)

For a block \(a,1,1,b,1,1\), moving \(b\) behind just one true letter leaves the entire multiset of singleton types unchanged. All affected triples that could charge both controls now meet one common true center. Thus the quadratic difference is zero unless both work controls are false, in which case it is
\[
        k(1,1,1)-k(1,1,0)=4/625-136/21325=12/533125 .
\]
Putting the two work letters directly together instead gives the following constants from the same three-state tables. The four true buffers follow them.

| Change from distance three | Change in \(A\) when both false | Change in \(D\) when both false |
| --- | ---: | ---: |
| Distance one | \(d=2/21325\) | \(d_2=581064/90951125\) |
| Distance two | \(0\) | \(g=12/533125\) |

All other truth combinations give zero in both columns. Two buffers on each side make the differences independent of every other Boolean control. Summing over work words changes the quadratic coefficient to \(\mathbb E D+\operatorname{Var}(A)/2\), by expanding a positive mixture with common constant term after normalizing the closed work measure. A distance-two change keeps \(A\) identical separately on each word, so it gains exactly \(g\) times the expected number of doubly false control pairs. With two repeats of each distinct control that expectation is \(v_b(z)\), including at any shared-parent assignment.

## A quadratic approximation localized to changed parities

For a fixed-syndrome chart use the established positive gas on minority selectors and opened spacers. It retains the cap of half the selectors in each occupied connected component. Each site \(v\) has envelope \(r_v\), equal to \(\xi=\lambda^{2J/5-5}\) on a selector and \(\theta\) on a spacer at the stated multiples of five. Let \(\zeta\le1/16\) bound the maximum closed-neighborhood rate. For an induced host \(H\) write \(w_v=w(\{v\})\), \(w_{vu}=w(\{v,u\})\) for adjacent sites. The deletion increment has the uniform expansion
\[
 \left|\log\frac{Z(H)}{Z(H-v)}
       -\left(w_v-\tfrac12 w_v^2+
           \sum_{u\in H,\ u\sim v}(w_{vu}-w_v w_u)\right)\right|
                 \le 64 r_v\zeta^2 .                                             \tag{1}
\]

Indeed write \(1+B=Z(H)/Z(H-v)\). Its increment \(B\) sums the possible occupied components through \(v\), each times its vacancy ratio. Products of site envelopes through \(v\) of size \(j\) sum to at most \(r_v(4\zeta)^{j-1}\). In particular \(B\le2r_v\). For the singleton term the vacancy ratio is \(e^{-s}\), where the deleted neighbors have total log cost \(s\le2\zeta\). The first-order deletion bound gives \(|s-\sum_{u\sim v}w_u|\le6\zeta^2\). Thus the error replacing the vacancy by \(1-\sum w_u\) is at most \(8\zeta^2\). For a pair \(\{v,u\}\) the deleted closed neighborhoods have total rate at most \(2\zeta\), so its vacancy differs from one by at most \(4\zeta\). These pair errors sum to at most \(4r_v\zeta^2\). Components of size at least three sum to less than \(22r_v\zeta^2\). These estimates also give \(|B-w_v|\le8r_v\zeta\) directly from the vacancy bound and the size-two-and-larger sum. Expanding \(\log(1+B)\) gives at most \(12r_v\zeta^2\) from replacing \(B^2/2\) by \(w_v^2/2\), and at most \(3r_v\zeta^2\) from the remaining scalar series. Their sum fits (1). [First-order increment and canonical majority bound](planar-joins-on-the-physical-xor-path.md#uniform-error-after-the-other-parities-are-fixed)

Compare equal-weight parity words differing on \(s\) sites. Delete the union of the corresponding physical work zones in both gases. Each zone has at most 120 selectors and \(1008a\) spacers. The remaining normalized gases agree. Summing (1) in the same order counts each pair touching a deleted zone once. Its spacer-only part is exactly the difference in the two homogeneous log coefficients, including the variance over work words. Indeed summing the displayed singleton and pair terms over the entire host gives the degree-one and degree-two log coefficients under common fugacity scaling. Nonadjacent marks factor and their covariance vanishes. The same pure-spacer polynomial can therefore be computed from the color expression and the work variance above.

We bound all terms involving selectors directly. The singleton selector differences cost at most \(120s\xi\), and their quadratic self terms at most \(120s\xi^2\). A selector in a deleted zone touches total neighboring rate at most \(\zeta\). A spacer there has neighboring selector rate at most \(1204\xi\). Hence across the two ensembles the mixed and selector-pair contributions cost at most \(2s[120\xi\zeta+1008a\theta\cdot1204\xi]\). Here \(|w_{vu}-w_v w_u|\le r_v r_u\). Using \(1008a\theta\le\zeta\le1/16\), all selector charges fit \(512s\xi\). Including the remainders in (1) and the restriction to actual majority yields the absolute log-ratio error
\[
               s\,e_2+4\,2^{-N},\qquad
        e_2=512\xi+128(120\xi+1008a\theta)\zeta^2 .                              \tag{2}
\]
Here \(N\) is the number of physical selectors. At fixed admissible \(a\), with \(J=k_s\) increasing through multiples of five, \(e_2/\theta^2\to0\). Indeed \(\lambda\le2^{-96}\) gives \(\xi/\theta^2\to0\), and \(\zeta=O_a(J\theta+\xi)\). Thus a quadratic difference can survive at actual fixed strengths uniformly in the path length. [Neighborhood counts and local deletion](sampling-short-neutral-opposition-cycles.md#site-rates-at-the-printed-strengths)

The checker multiplies the cyclic color matrices through degree two on all 248 binary words of lengths three through seven. It evaluates 2,292 exact positive-gas deletion ratios and tests the truncation bound. At \(a=200000,\ J=k_s=190\) the certified \(6e_2/(g\theta^2)\) is below \(2^{-1000}\). A separate miniature sums two free selectors, both parities, all three parents, native gate and reward bits and the cyclic three-state colors. Marking the positive or negative rail changes the physical orientation odds relative to the common unmarked order by approximately \(+3.7193\cdot10^{-20}\) or \(-3.7193\cdot10^{-20}\). Both signs were compared by exact integer masses. [Coefficient and error evaluation](../experiments/second_order_spacer_fields.py) · [Literal transfers and induced hosts](../experiments/check_second_order_spacer_fields.py)

    python3 -Bu experiments/check_second_order_spacer_fields.py
