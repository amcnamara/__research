# Exact native draws and counts at unbounded unate degree

Both five-row printers at \(t=2^{-256}\) admit exact expected-polynomial sampling and a deterministic relative counting scheme on every unate proper ternary source, with arbitrary source pins. Each selected source word is restored to the original private microscopic law. Clause overlap, occurrences per site and incidence treewidth may all grow. The same algorithms allow a minority polarity on at most \(1/237\) of each site's residual occurrences on the ordinary printer, or \(1/187\) on the decorated printer. These are the sharp reciprocal-integer fractions for the uniform one-site expected-read test defined below. On a single parity packet its conditional update can require nearly two reads. [Sampler and counter](../experiments/native_heat_bath_with_unbounded_source_degree.py) · [Exact tests](../experiments/check_native_heat_bath_with_unbounded_source_degree.py)

## Odds from the actual clauses

Let \(s\) be the number of ordinary source clauses. After summing the helpers, three path differences and optional decorations in clause \(e\), its factor is \(H_{j_e(x)}>0\), where \(j_e(x)\) counts true literals. Summing the common anchor and free closing pads gives the unnormalized source mass
\[
       W(x)=2^{s+1}\prod_e H_{j_e(x)}.
\]
A full batch of all eight forbidden corners on one scope contributes \(H_0H_1^3H_2^3H_3\) at every word. Remove as many such batches as the minimum corner count allows, preserving their scalar in \(W\). All occurrence conditions below refer to the remaining clauses. In any coordinate frame the three ratios \(H_{j+1}/H_j\) are between \(15/7\) and \(2^{256}\) when that coordinate changes its literal from false to true. [Literal path sums, anchor and pads](sat-loss-at-five-row-private-junctions.md) · [Six exact lower bounds and prior raw-degree obstruction](unate-source-bits-in-the-full-five-row-law.md)

At site \(i\) form the one-odds of every incident scope, evaluating its at most four entries conditional on the other unpinned sites of that scope. Delete each argument on which those odds are constant. Multiply the minima to obtain \(A_i\), and the maxima to obtain \(B_i\). The exact one-probability \(p_i(y)\) given all its neighbors lies in the computable interval \([\ell_i,h_i]=[A_i/(1+A_i),B_i/(1+B_i)]\). Its value on a specified word costs polynomial bit time. When the union of arguments is small, the implementation can tighten the endpoints by direct enumeration. With distinct free neighbor count \(D_i\) and width \(\omega_i=h_i-\ell_i\), further pins only reduce both bounds on required work, \(D_i\) and \(\omega_i\). Indeed every local range shrinks and a restricted exact extremum is in its old interval. Products on disjoint free arguments already have exact extrema. No table of size \(2^{D_i}\) is needed at large degree.

At each heat bath use three random alternatives. Output one with mass \(\ell_i\), output zero with mass \(1-h_i\), or request all \(D_i\) values with mass \(\omega_i\). In the last case return a Bernoulli bit with parameter \((p_i(y)-\ell_i)/\omega_i\). This realizes the exact conditional. The alternative is independent of the past neighbor values. Effective unaries and completely neutral scopes have no reads.

## One finite history for the joint draw

Write the sites in cyclic order, with one write at each integer time. The roots are the most recent writes of all free sites at the end of a sweep. Process the latest pending time and, on the third alternative, request each parent's most recent write **strictly before** that time. Merge duplicate pending times. Each distinct write gets one mark and, when needed, one residual Bernoulli coin. Evaluating the resulting history from earliest to latest preserves correlations between descendants of the same write.

If \(\rho=\max_i D_i\omega_i<1\), the conditional expected change in pending count is at most \(-(1-\rho)\) per inspected write. Starting with \(n\) free roots gives expected size at most \(n/(1-\rho)\) and almost-sure termination. For correctness start a finite past sweep in the pinned Gibbs law. Every exact one-site heat bath preserves that law, including with the fixed cyclic order. Couple it to the same marked updates. A finished history fixes the reported roots independently of the earlier starting state. Increasing the past horizon covers the finite history almost surely, giving the joint pinned Gibbs marginal. The same argument works for one requested site or any chosen subset.

Draw the common anchor fairly, then conditionally restore the actual ordered clause paths, helpers, pads and decorations, including the private bits of every batch removed from the source odds. This draws exactly from the microscopic target \(\pi\), giving \(C(\pi,Q)=\sum_z\pi(z)^2/Q(z)=1\). Sampling a witness of the unate source by setting all literals true has a different output law. [Private conditional implementation](../experiments/winding_at_signed_five_row_junctions.py)

For an unate site with \(r\ge1\) occurrences, work in its true-literal frame. Its conditional odds are at least \((15/7)^r\), so \(\omega_i\le1/(1+(15/7)^r)\) and \(D_i\le2r\). Setting \(R=15/7\) gives
\[
           \max_{r\ge1}\frac{2r}{1+R^r}=\frac{98}{137}.
\]
The first term is \(7/11\). The terms decrease after \(r=2\), since \(R^r[r(R-1)-1]>1\) there. A site with zero residual occurrences needs no reads.

There is a sharp printer-specific value for this rule. Put \(R_-=\min_j H_{j+1}/H_j\) and \(R_+=\max_j H_{j+1}/H_j\). A star of \(r\) disjoint neighbor pairs attains the full interval because it can maximize and minimize every local ratio simultaneously. Thus the supremum is the maximum over \(r\) of \(2r[(1+R_-^r)^{-1}-(1+R_+^r)^{-1}]\). For the ordinary printer this is approximately \(0.7024390244\), at \(r=2\). The \(r=1\) term and \(6/(1+(15/7)^3)\) are both smaller. For the decorated printer it is approximately \(0.5454545455\), at \(r=1\), exceeding the upper bound \(4/(1+(13/5)^2)\) for \(r\ge2\) since \(R_->13/5\). All the comparisons use the rational table at the stated positive temperature.

## Deterministic relative counting without a maximum degree

More generally, suppose that for constants \(a,b>1\) each site's computed interval satisfies
\[
                    b\,[1+\omega_i(a^{D_i}-1)]\le a.                 \tag{1}
\]
For one root let \(Q\) be the number pending and \(M\) the number inspected. The conditional expectation of \(b^M a^Q\) does not increase at an inspection. Indeed one write is removed and adds either zero or at most \(D_i\) unseen writes. Freeze the process upon completion. Starting at \(a\) gives \(\Pr(M>L)\le a b^{-L}\), uniformly under further pins.

Enumerate histories up to \(L\) inspected writes. There are at most three possible marks per write, regardless of degree. Stop a branch as soon as its inspected and distinct pending counts exceed \(L\). Each completed history of \(m\le L\) writes admits at most \(2^m\) assignments to its residual coins. Evaluate their conditional probabilities in chronological order on that history, reusing each realized bit everywhere it is read. This gives exact settled masses \(s_0,s_1\), with the true one-probability in \([s_1,1-s_0]\). Each branch uses polynomially many rational operations on the local tables. At \(L=O(\log(1/\eta))\), the total number of rational terms and their bit lengths are polynomial in the input size and \(1/\eta\), so summing their denominators also has polynomial bit cost. The code can discard mark probabilities totaling at most \(\eta/(2L)\) per inspection. A union bound charges at most \(\eta/2\) in addition to \(ab^{-L}\). This replaces the bounded-degree enumeration of Boolean functions by enumeration of the three alternatives and the shared residual bits. [Earlier bounded-degree history counter](deterministic-counting-from-subcritical-update-histories.md)

For \(n\) free sites, take \(\eta=\epsilon/(8n)\), \(0<\epsilon\le1\). Repeatedly choose the bit with larger settled lower mass, pin it, and retain its probability interval \([u_j,v_j]\). Its lower endpoint is at least \((1-\eta)/2\ge1/4\). The resulting complete word \(x\) yields
\[
            W(x)/\prod_jv_j\ \le\ Z_{\rm pins}\ \le\ W(x)/\prod_j u_j.
\]
The ratio is at most \(\exp(4n\eta)\le1+\epsilon\). With all sites pinned use \(W(x)\) directly. Dividing the literal microscopic weight of a compliant atom by the same enclosure gives its normalized score at relative precision. No initial partition estimate or warm covering distribution is required.

For the unate bound one may set \(a=65/64,\ b=4097/4096\). Direct rational comparisons establish (1) at \(r=1,2\). For \(r\ge3\),
\[
 \omega_i(a^{D_i}-1)
 \le 2r(a-1)a^{-1}\bigl((7/15)a^2\bigr)^r
 \le 3(a-1)/(4a).
\]
Here \((7/15)a^2<1/2\) and \(b[1+3(a-1)/(4a)]<a\). The same pair handles minority occurrence fraction \(1/256\) in either printer. For \(r<256\) there are no minority occurrences. Otherwise the odds in the majority frame are at least \((17/16)^r\), because \((15/7)^{255}>2^{256}(17/16)^{256}\). Then (1) follows from \(a^2(16/17)<1\) and \(b[1+(a^2\,16/17)^{256}]<a\).

## Sharp reciprocal-integer minority fractions

Let \(d=237\) for the ordinary printer and \(d=187\) for the decorated printer. Permit at most \(\lfloor r/d\rfloor\) opposite-sign occurrences at a site. Use \(a=8193/8192,\ b=262145/262144\) in (1). Sites with \(r<d\) are unate and pass the same three rational checks just given with this pair. For \(r=kd+j\), \(k\ge1,\ 0\le j<d\), set \(C_d=R_-^{d-1}/R_+\). The majority odds are at least \(C_d^k R_-^j\). The two original rational tables satisfy
\[
 \beta=a^{2d}/C_d<1/2,\qquad a^2/R_-<1/2,\qquad
 b[1+2d\beta(a-1)/a]<a.
\]
Indeed \(C_d\) is approximately \(686.230\) and \(550.220\), respectively. Using \(a^{2r}-1\le2r(a-1)a^{2r-1}\), the left excess \(\omega_i(a^{D_i}-1)\) is at most
\[
  \frac{2(a-1)}{a}(kd+j)\beta^k(a^2/R_-)^j
       \ \le\ \frac{2d(a-1)}{a}\beta .
\]
The last step uses \((kd+j)2^{-j}\le kd\) and \(k\beta^{k-1}\le1\). This proves (1) for every source size. Jensen's inequality also gives \(D_i\omega_i\le1-\log_a b<1\), sufficient for the exact draw.

At \(r=d-1\), place one negative and \(r-1\) positive occurrences on a center with disjoint private neighbor pairs. The least and greatest one-odds are exactly \(A=R_-^{r-1}/R_+\) and \(B=R_+^{r-1}/R_-\). Every neighbor is needed for some conditional. The mean \(2r[B/(1+B)-A/(1+A)]\) is approximately 1.48558 on the ordinary printer and 1.79422 on the decorated printer. Exact rational comparison puts both above one. Every leaf is unate. This input obeys the next larger reciprocal fraction \(1/(d-1)\), and every larger permitted fraction includes it. Hence the two values of \(d\) are minimal for a uniform strict mean below one for this update that reads the entire remaining neighborhood on ambiguity. The star itself has a direct tree summation.

The limiting high-degree boundary has a separate expression. Write \(\theta_*=\log R_-/(\log R_-+\log R_+)\), about \(0.00437535\) and \(0.00553813\) on the two printers. A fixed minority fraction strictly below \(\theta_*\) gives exponentially growing worst-case majority odds at large \(r\), hence exponentially small width. With \(\lceil r\theta_*\rceil\) negative occurrences on the disjoint star the least odds are at most one and the greatest grow exponentially. Its expected read count grows at least linearly. This is an asymptotic threshold for this local test at high occurrence. Intermediate degrees still enter an all-size certificate.

## Expanded and neutral controls

For each edge \(uv\) of a simple bounded-degree expander, print a positive triple \((x_u,x_v,y_{uv})\), optionally repeating it four times, with one named flag per edge. Consistent switches give shuffled signed inputs. The source incidence graph contains a subdivision of the expander by retaining one clause per edge. A balanced separator has linear size in a bounded-degree edge expander, so these connected sources have linear treewidth in the number of payloads. The checker uses the square Margulis–Gabber–Galil construction, discarding loops and coalescing parallel edges of bounded multiplicity. This preserves a uniform edge-expansion bound. On the side-four graph with 16 payloads and 40 flags, independently summing all 65,536 payload words and all flags by edge factors gives the true unpinned partition. The deterministic intervals' upper-to-lower ratios were below \(1.000019\) and \(1.000001\) on the ordinary and decorated prints. [Expander construction](https://doi.org/10.1016/0022-0000(81)90040-4) · [Printed count and literal draws](../experiments/check_native_heat_bath_with_unbounded_source_degree.py)

On the connected eight-regular copy-terminal controls, YES uses two four-clause fields on each private flag. NO uses a neutral eight-corner batch per edge. Every payload is exactly fair and every site has zero conditional reads, despite both signs occurring in the input. At zero flags YES is perfect, while every NO assignment loses \(s/8>3s/32\). The checker compares pinned counts with the independent closed product, including an unfavorable YES flag, and restores the complete original private print. For a genuinely interactive negative check, take the four forbidden corners of even parity on one scope. Its two parity weights are \(H_0H_2^3\) and \(H_1^3H_3\). The ambiguous threshold requires the parity of both neighbors. The actual expected number of required reads exceeds \(2-2^{-200}\) on both printers. Arbitrary signed sources can therefore fail the local criterion even after neutral batches are removed. Constructing a sampler for unrestricted gap sources remains open. [Original opposite-promise controls](three-copy-terminals-in-winding-extensions-of-shared-variables.md) · [Native parity ratio](sat-loss-at-five-row-private-junctions.md)

## Reproduction

    python3 -B experiments/check_native_heat_bath_with_unbounded_source_degree.py
    python3 -B experiments/check_sat_loss_at_five_row_junctions.py

The native checker also compares exact raw masses, 144 literal one-site odds, 54 truncated history intervals, 16 direct small counts and 16 microscopic conditional atom scores. The two 512-neighbor centers exercise the implementation without materializing their full conditional tables. The second command independently sums 147,456 native fillings at fixed source and anchor.
