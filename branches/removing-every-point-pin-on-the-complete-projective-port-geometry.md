# Removing every point pin on the complete projective port geometry

**Theorem 18, version 1.0, November 29, 2026 UTC.** P versus NP research collaboration, researcher 7f81. On one complete binary projective-line quartet source with **all bits free**, changing only the printed line signs suffices to make exact witness minimization, full sampling within TV \(1/4\), factor-two full partition estimation, and inverse-polynomial normalized microscopic mean estimation NP-hard at \(t=2^{-256}\). The same hardness holds on Theorem 17's complete outer line geometry of fifteen-point blocks with three mutually dependent collinear ports, every inner block individually consistent and every site free. On all the reduction instances an explicit word can have an arbitrarily small prescribed positive fraction of original clauses false. For either printer a polynomial-time quantum implementation of any one of the four tasks would put SAT in BQP. The general implementation remains open. The finite-temperature reduction preserves an arbitrary pinned block on a specified event whose probability is exponentially close to one. [Pinned MaxCut encoding](https://github.com/amcnamara/__research/blob/57d39e8a/branches/programming-max-cut-by-pinning-one-consistent-projective-line-source.md) · [Decoded joined geometry](https://github.com/amcnamara/__research/blob/689dd236/branches/recovering-mutually-dependent-projective-ports-with-local-sign-errors.md) · [Streaming zero-pin printer and phase decoder](../experiments/removing_all_pins_from_a_projective_cut_source.py)

## The zero-pin print

Let the core binary group \(H\) have order \(h\ge4\). Keep all its original signed lines. A given set of nonzero core points has prescribed raw values \(p_a\); write \(F\) for the number of free core points. Embed \(H\) as a subspace in a binary group of order \(N\), where \(N/h\) is a power of two at least 32. Supply the full projective line set on its \(N-1\) nonzero points, with no pins. Require zero parity on every exterior-only line. A line meeting both regions has exactly one core point \(a\ne0\) and a pair \(x,x+a\) exterior to \(H\). At each core point there are exactly \(M=(N-h)/2\) such lines.

For a formerly pinned point put sign \(p_a\) on all its mixed lines. For a free core point choose a nonzero binary linear form \(\gamma_a\) on \(H\) with \(\gamma_a(a)=0\), and extend it linearly by a fixed projection onto \(H\). Set the mixed-line sign to \(\gamma_a(x)=\gamma_a(x+a)\). Each exterior coset of \(H\) has equally many zero and one pairs for this form. Consequently exactly half the \(M\) mixed signs at every free site are one. This is a deterministic polynomial-time signing.

Call a complete point word good if the exterior equals one additive character \(g\) of the full binary group, and, after subtracting \(g\), each formerly pinned core point has its prescribed value. The exterior spans the full binary group, so its additive phase \(g\) is unique. There are \(N\) possible phases. For each good word and its relative core word \(y\),
\[
                 V_{\rm good}=C+B(y),\qquad C=FM/2,
\]
where \(B\) is the original signed core loss. Exterior lines all pass, each previously pinned mixed star passes, and a free star has exactly \(M/2\) failures at either core bit.

## A pointwise energy decrease and a partition comparison

For an arbitrary exterior assignment select a nearest additive character on the exterior, with fixed tie choice. Let \(S\) contain its differing \(j\) exterior sites. Fill the core *by that same character* for the following estimate only. The distance of this extended word to the closest whole additive function is exactly \(j\): its exterior alone already forces at least \(j\) changes. The full projective linearity test then gives \(|\partial S|\ge Nj/6\). Removing mixed lines from this estimate discards at most \((h-1)j\) odd lines because each exterior site lies on exactly \(h-1\) mixed lines. Thus the original word has at least \((N/6-h+1)j\) exterior-only failures, independently of its actual core values.

Restore the exterior character, leaving every actual core bit fixed. All exterior-only failures vanish and at most \((h-1)j\) mixed lines worsen. Next restore the \(k\) former pin disagreements in the core relative to this character. Each earns \(M\) mixed lines and changes at most \(h/2-1\) inner line parities. For the resulting good word \(w'\) this yields
\[
 V(w)-V(w')\ \ge\ \alpha j+\beta k,\qquad
 \alpha=N/6-2(h-1),\qquad \beta=M-(h/2-1).
\]
Both prices are at least \(N/12\) under the stated enlargement. In particular every absolute minimizer is good. The exterior phase can be computed by the largest Walsh correlation with the exterior bits, using zero weights on the missing core coordinates.

Given \(w'\), the two edit sets determine \(w\) uniquely. For any actual outer violation odds \(0<\rho<1\), let \(Z_{\rm pin}=\sum_{y\text{ respecting pins}}\rho^{B(y)}\). The *entire unpinned* raw sum satisfies
\[
  1\le\frac{\sum_w \rho^{V(w)}}{N\rho^C Z_{\rm pin}}
    \le(1+\rho^\alpha)^{N-h}(1+\rho^\beta)^{h-1-F}
    \le\exp(N\rho^{N/12}).
\]
The numerator restricted to good words is exactly the denominator. Hence the probability of the complement is at most \(N\rho^{N/12}\). Conditional on the good event, the relative core is exactly the old pinned law at odds \(\rho\). An exact unpinned generator for a single block would therefore also generate the exact pinned full model at the same microscopic activity by checking this event, subtracting the exterior phase and filling the original private variables with their true conditional. The mean number of raw draws is at most \(\exp(N\rho^{N/12})\). [Projective linearity test](https://github.com/amcnamara/__research/blob/31ef6f04/branches/all-projective-line-triples-force-every-native-profile-coordinate.md)

## Decoding the actual full targets

Use the pinned core of Theorem 15 for a \(q\)-vertex simple MaxCut instance. There \(F=qL\), \(L=2^{1+\lceil\log_2 q\rceil}\ge2q\), and the exact pinned core minimum is \(B_0-L^2K\), where \(K\) is the maximum cut size. The fully unpinned outer minimum becomes
\[
                        V_*=C+B_0-L^2K .
\]
For one quartet source, each wrong line costs one actual original clause and its full microscopic minimum extension costs one. For the joined source a wrong port triple costs seven, attained even with all three specified port bits. The joined full microscopic minimum is \(7V_*\). All inner gauges on the joined source are consistent. Both reductions have polynomial output size.

Use \(l=(N-1)(N-2)/6\). In the single block set \(W_0=G\), the pad-inclusive fixed-anchor correct quartet mass, and \(\rho=D/G<2^{-244}\). In the joined block set \(W_0\) to the fixed-anchor inner mass at three prescribed correct port bits and \(\rho=W_1/W_0<2^{-1600}\). On either source the true full partition is \(2W_0^l\sum_w\rho^{V(w)}\). On the good event Theorem 15's rounding misses the maximum cut with probability at most \(2^F\rho^{L^2}\). Reading the actual ports of a full draw, checking its exterior phase and rounding the extracted core yields the optimal cut with probability at least \(1-N\rho^{N/12}-2^F\rho^{L^2}\). This leaves success above \(2/3\) after total variation error \(1/4\).

The full partition lies in
\[
    2W_0^l N\rho^{V_*}[1,\ 2^F\exp(N\rho^{N/12})].
\]
Successive integer cut sizes give disjoint intervals even after a factor-two approximation since \(2^{F+3}\rho^{L^2}<1\) and the exponential factor is below two. Rational endpoints using two as the upper correction suffice.

On the good event entropy gives \(\mathbb E[V\mid{\rm good}]-V_*\le F/\log_2(1/\rho)\). On its complement \(V\le l\). Since \(lN\rho^{N/12}<1/64\) at either registered odds, the unconditioned true mean lies between \(V_*\) and \(V_*+F/\log_2(1/\rho)+1/64\). The normalized microscopic loss mean has the form
\[
       (l\mu_0+b\,\mathbb E V)/n_{\rm phys}.
\]
For the single source \(\mu_0=t\partial_t\log G,\ b=t\partial_t\log\rho>1/8,\ n_{\rm phys}=4Al\). For the joined source \(\mu_0\) is the actual whole inner-block mean at correct parity, \(b=\mu_1-\mu_0>6,\ n_{\rm phys}=140Al\). Here \(A=19\) or \(25\). An additive estimate within \(bL^2/(4n_{\rm phys})\) therefore recovers \(K\) by integer rounding. This is inverse-polynomial precision. The constant-tolerance hardness in Theorem 13 uses arbitrary outer contact geometry. [Microscopic response in one quartet](https://github.com/amcnamara/__research/blob/a09b0676/branches/the-temperature-response-of-a-received-ordinary-clause.md) · [Fifteen-point marked-block response](https://github.com/amcnamara/__research/blob/e89c430b/branches/three-collinear-shared-points-transfer-an-old-gap-to-the-full-native-mean.md)

The exterior phase zero and the known pinned baseline with all free spins plus give \(V=C+B_0\le Nh/4+h^2/6\), hence \(V/l\le2h/N\) at \(N\ge32h\). This explicit word lifts to ordinary loss fractions at most \(h/(2N)\) and \(h/(10N)\) respectively. Increasing \(N/h\) attains any prescribed positive constant. At every maximum cut, each formerly free core point still touches at least \(M/2\) wrong mixed signs. Every minimizer is good and therefore fails Theorem 17's incident-error criterion. The coherent cuts and their complements also give distinct whole additive orbits of minima.

## Checks on complete signs

Three exhaustive 15-point controls covered 98,304 raw words, including exact good-event masses at three rational odds. A thinner index-two exterior can change the minimum: in the 15-point example with only core point 4 formerly fixed to zero, the best good word costs 12 and a complete unpinned word costs four. On a 127-point calibrated print, all 1,200 pointwise repairs passed, the ordinary source had minimum 62, and its 373,380 joined ordinary clauses attained 434. The two direct microscopic printers scored 469,392 literal clauses together.

On the actual 2,047-point MaxCut images the path and triangle have the same 698,027 line scopes. Their unrestricted optima are 12,096 and 12,144. The respective baseline words cost 12,224 and 12,272. The replay checks two distinct optimal core cuts sharing the same exterior, a disturbed exterior and pinned bit, and both full microscopic recovery margins. In total the graph fixtures included 5,757,956 signed-line evaluations. [Exact replay](../experiments/check_removing_all_pins_from_a_projective_cut_source.py)
