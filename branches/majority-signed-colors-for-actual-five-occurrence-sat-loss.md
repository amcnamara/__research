# A signed center for the actual clauses of Max-E3SAT-5

On every nonempty proper ternary formula in which each variable occurs exactly five times, a deterministic algorithm finds an assignment failing at most \(7m/65\) of the \(m\) signed clause occurrences. The algorithm tests at most 793 assignments, independently of the number of variables. Multiplicities count. Two clauses on the same unsigned triple contribute separate failures according to their own signs. [Executable center and replay](../experiments/coloring_a_center_for_five_occurrence_sat.py)

Håstad’s bounded-occurrence approximation theorem establishes an improvement in the worst-case performance ratio relative to the optimum. The signed reduction here uses an absolute failed fraction of all presented occurrences, including on NO inputs. A direct calculation gives the constant for this application. [Håstad, *On bounded occurrence constraint satisfaction*](https://www.csc.kth.se/tcs/projects/publications/cspbounded.pdf)

## Eleven colors with three exact moments

Join variables appearing together in a clause. Each has at most ten distinct neighbors, so a greedy coloring uses at most eleven colors. Each clause has three different colors. Give each variable its majority truth value among its five signed occurrences. Let \(X_i=1\) retain that value throughout color \(i\), and \(X_i=-1\) reverse it.

Choose the sum \(S=\sum_{i=1}^{11}X_i\) to be \(1,3,11\) with probabilities \(44/104,55/104,5/104\), respectively. Conditional on the sum, take a uniform sign vector. Direct substitution gives
\[
 \mathbb ES=33/13,\qquad \mathbb ES^2=11,\qquad
 \mathbb ES^3=31\,\mathbb ES .
\]
The sum of the ordered distinct-pair products is \(S^2-11\). The corresponding distinct-triple sum is \(S^3-31S\). Exchangeability gives mean \(3/13\) for one color and zero for products of two or three distinct colors.

Write \(s_\ell=1\) for a literal made true by its variable's majority and \(s_\ell=-1\) for a literal made false. In clause \(C\) its failure indicator is \(2^{-3}\prod_{\ell\in C}(1-s_\ell X_{c(\ell)})\). Taking expectation leaves \(2^{-3}(1-(3/13)\sum_{\ell\in C}s_\ell)\). Each variable contributes at least one to the signed sum, since its degree is odd. There are \(3m/5\) variables. Summing gives
\[
 \mathbb E\,\mathrm{loss}\ \le\ \frac{m}{8}\left(1-\frac{3}{13}\frac35\right)=\frac{7m}{65}.
\]
Test every sign vector of positive probability and return a minimizer. The support size is \(\binom{11}{6}+\binom{11}{7}+1=793\).

## Consequence for the fine signed reduction

Use the original dyadic schedule \(b=25,\ c=1/35\), the signed thirty-slot law and primary mass bounds at \(\epsilon=2^{-40}\), and the registered fine rounding and layout hypotheses of the domain-section theorem. Inside each true signed domain its diagonal word charges only the individually false old occurrences. Shared physical addresses receive one value, with the overlap cost included in the parent estimate. Under these hypotheses the resulting word passes throughout \(uv\le41{,}882{,}900{,}000\), where \(v\) is the failed fraction of the chosen old assignment. The strict upper estimate at the endpoint is \(2.812385P\), below \(45P/16\). The earlier small-repetition bound covers \(u<28\). [Domain reconciliation and precision](identifying-exclusive-folded-sat-names-after-signed-markers-are-erased.md) · [Optimized price and endpoint margin](the-optimized-native-price-of-an-odd-sat-word-on-the-dyadic-noise-schedule.md)

For an exact-five input, \(v\le7/65\) puts every integer
\[
 u\le\left\lfloor 41{,}882{,}900{,}000\cdot65/7\right\rfloor
    =388{,}912{,}642{,}857
\]
in the passing range. Hence **soundness on this schedule requires \(u\ge388{,}912{,}642{,}858\)**. Existence on a negative instance uses the true compiler domains. Obtaining the assignment from the numbered clauses additionally needs the parent theorem’s axis, domain and occurrence inverse hypotheses. On eligible recovered inputs the public domain-section reader accepts the color routine as its old-word callback. Whether a repetition beyond this lower bound suffices is a separate question.

The checker verifies the color moments in exact arithmetic and rescored twelve signed old inputs containing 700 clause occurrences in total. On the two 50-pivot domain-exchange controls, the public reader invoked the color routine on 25 old occurrences and recovered a zero-loss center on each signing. It returned zero on both 28,500- and 37,500-clause formats before and after exchanging the domains. The previous fixed-minority word scored one per orientation after exchange. These selected prints exercise the local two-domain reader. The large-repetition conclusion follows from the proof.
