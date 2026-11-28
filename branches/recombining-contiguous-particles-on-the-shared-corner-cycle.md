# Recombining contiguous particles on the shared-corner cycle

On the connected interleaved shared-corner family, \(N=g^{A+o(1)}\) independent exact early particles, \(A>0\) fixed, need \(\Theta(g/\log g)\) contiguous donor intervals to produce a native-passing descendant with high probability. Below the lower constant even inverse-polynomial success is impossible, with exponential full physical relative second moment. Above the upper constant a fixed partition, actual switch-one particles and a linear scan of the population suffice. The constants in the interval budget multiplied by \(\log_2 N/g\) differ by less than \(5/8\), at every original admissible fixed strength. There is also a threshold of order \(1/q_+\) in the population even when every position can choose its own donor.

## The inherited data and the exact verifier

Take \(48\mid g\). At position \(i\) let \(t_i=1\) mean its terminal takes its preferred literal and \(v_i=1\) mean its bridge literal is true. The three bridge clauses fail at preferred \(i\) once for each false adjacent bridge pair \((v_{i+j},v_{i+j+1})=(0,0)\), \(j=0,1,2\). At disfavored \(i\) the three corner clauses cost \({\bf1}[(z_i,z_{i+1})\ne(0,1)]\). Read all indices cyclically. The \(6g\) distinct proper clauses have connected incidence and degree six. They are satisfiable at all preferred terminals and all true bridges. A change of variable signs preserves these descriptions in literal truth coordinates. The two matching fractions are \(1/60\) and \(3/4\), the padded old count is \(m=1536g\), and the full late law gives probability \(>1-2^{-64m}\) to the event \(E\) of switch one and original loss **strictly below** \(3g/8\). [Native clauses, prefix laws and late event](ordering-a-matching-prefix-with-shared-corner-variables.md)

Each early particle supplies all terminal and bridge values. On each of at most \(s\) cyclic intervals copy the pairs \((t_i,v_i)\) from one particle, allowing a donor to recur. The cuts and donors may depend on the whole population. The lower bounds grant the later switch, shared bits, helpers and microscopic completion freely. The constructive algorithm uses a switch-one pool, chooses the shared word, fills the positive padding and re-encodes the guarded clauses. This inheritance rule transfers the old terminal and bridge values. The shared/private extension is allowed to depend on the assembled word.

Let \(H=\sum_i t_i\). With no preferred sites, adjacent demands conflict on every edge, so the minimum corner loss is \(g/2\). Removing \(H\) requests reduces a minimum vertex cover by at most \(H\). Conversely, any set of \(h\) preferred sites all on one parity class guarantees minimum corner loss at most \(g/2-h\). For \(h>0\), discard the requests at just these \(h\) sites. The remaining disfavored runs have odd lengths summing to \(g-h\), and a path of length \(l\) vertices costs \(\lfloor l/2\rfloor\). Additional preferred sites relax more requests. A minimum cover extends to an actual shared word because all retained requests agree at each shared bit. If \(Z\) bridge literals are false, at most \(3Z\) bridge clauses can fail, by charging both endpoints of each failure to the six appearances of each bridge bit. In particular passing requires \(H>g/8\).

One can compute the **exact optimum** for the actual input population and interval cap, including bridges at seams. At a cyclic transition into position \(i\) store the previous donor, \(t_{i-3},t_{i-2},t_{i-1},v_{i-1},z_{i-1}\). Choose a donor supplying \((t_i,v_i)\) and choose \(z_i\). Charge
\[
 (1-v_{i-1})(1-v_i)(t_{i-3}+t_{i-2}+t_{i-1})
 +(1-t_{i-1}){\bf1}[(z_{i-1},z_i)\ne d_{i-1}],
\]
and increment a separate counter when the donor changes. This formula also works with arbitrary prescribed corners \(d_i\). Minimize total cost over paths returning to their initial state. Zero changes use one interval. Each literal clause is charged once. There are at most \(32N\) boundary states, and at most \(2N\) choices per transition. Trying all initial states with \(s+1\) counter values takes \(O(g(s+1)N^3)\) operations up to an absolute factor. Traceback and the two-state shared-bit transfer return a word. [Implementation on decoded prefix particles](../experiments/recombining_shared_corner_particles.py)

## A lower bound for every adaptive choice of intervals

Write \(q_+,q_-\) for the larger and smaller odd-to-even parity odds in the two closed physical charts. Both are positive constants at fixed strengths, with \(q_+\le2^{-89}\). In each early switch stratum the probability of a preferred terminal conditional on any previously revealed distinct terminals is at most
\[
        p=\frac{e^{49/500}q_+}{1+e^{49/500}q_+}<2^{-88}.
\]
The terminal flip changes 49 physical sites. Its crossing favors the disfavored value and its two matched bridge occurrences weakly favor that same value. The physical log correction changes by at most \(49/500\). The comparison includes free path parents and both selector phases. [Physical flip bound](ordering-a-matching-prefix-with-shared-corner-variables.md#pricing-the-inherited-terminal-values-on-the-physical-path)

For a fixed assignment of donors to positions, a specified \(h\)-set of preferred values has probability at most \(p^h\). Group the positions by donor. Fresh conditional draws also allow each particle's switch to be chosen using the previous particles because the bound holds in both strata. Expanding \(\exp(\lambda H)\) as a product for \(\lambda\ge0\) bounds its mean by \((1-p+pe^\lambda)^g\). Let \(D_2(a\|b)\) denote binary relative entropy in bits and put \(c_-=D_2(1/8\|p)>10\). A fixed arrangement passes with probability at most \(2^{-g c_-}\). There are at most
\[
       L_s=N+\sum_{j=2}^s\binom gj N^j
\]
arrangements for \(1\le s\le g\), by recording the change edges and assigning a donor to each arc. For the full late target and any output rule of the stated form,
\[
       Q(E)\le \min(1,L_s2^{-g c_-}),\qquad
       C_{\rm full}\ge (1-2^{-64m})^2\,2^{g c_-}/L_s .                   \tag{1}
\]
This union prices adaptive cuts and reuse of the same donor. For \(s=O(g/\log g)\), \(\log_2 L_s\le s\log_2 N+o(g)\), by the binomial volume of the boundary positions. Thus \(s\log_2 N/g<c_-\) by fixed slack gives exponential full cost. The elementary estimate \(Q(E)\le 2^{-9g}N^s\) also follows by summing \(2^g p^{g/8}\) over at most \(2^g N^s\) schedules.

## An interval that supplies a good donor

Two local lower bounds pay for the actual physical particles. In the interleaved terminal-first layout a bridge appears positively in at most six matched guard triples and has one positive tail crossing. Flipping a false bridge to true at fixed helpers weakly decreases matched loss and saves one crossing parity. At most \(6\cdot24+1=145\) parities change. The conditional true probability at either switch is therefore at least
\[
               \nu=(1+e^{145/500}q_+)^{-1}>1-2^{-88}.
\]
This holds given the other original bits and helpers, averaged over feasible unmatched tables. The two possible tail fibers are paired by flipping the forced crossing and retaining the other tail entries.

Fix switch one. If all four bridges \(v_i,\ldots,v_{i+3}\) are true, change the terminal from disfavored to preferred and set to one the two helpers of its two matched bridge clauses. Both guard rows of each matched clause are satisfied before and after the map. Only the crossing adds to the odd count, increasing it by one. At most four triples of 24 sites change along with the crossing, and each image has at most four preimages. Other old variables, all other helpers and the other tail entries stay fixed. The conditional preferred probability is consequently at least
\[
      \gamma=\frac{h}{1+h},\qquad h=\tfrac14 e^{-97/500}q_- .
\]
The conditioning here leaves these two private helpers free. Both phase comparisons survive summation. The same proof permits fewer true bridges if both matched bridge pairs are satisfied. These estimates apply inside a block after earlier terminal tests there.

Take a fixed partition into lengths divisible by eight, at most \(L\) per block, starting at zero. A block of length \(n\) qualifies if the donor supplies all its bridges true and at least \(n/8+1\) preferred terminals on the even sublattice. To bound its probability also require that donor's three successor bridges to be true. This costs at most three additional true-bit factors even if the interval wraps. Conditional on those bridges the even terminal count stochastically dominates \({\rm Bin}(n/2,\gamma)\). No successor value from that donor needs to be copied. A single donor qualifies with probability at least
\[
  P_n=\nu^{n+3}\Pr[{\rm Bin}(n/2,\gamma)\ge n/8+1]
  \ \ge\ \frac{\nu^3\gamma}{n/2+1}\,2^{-c_+ n},\qquad
  c_+=\log_2(1/\nu)+\tfrac12D_2(1/4\|\gamma).                         \tag{2}
\]
For \(n=8j\), price the binomial term at \(j+1\) from the term at \(j\). The ratio is \(3j\gamma/[(j+1)(1-\gamma)]\ge\gamma\). Use \(\binom{4j}{j}\ge2^{4jH_2(1/4)}/(4j+1)\). Testing \(N\) independent switch-one particles for every block leaves failure probability at most \(\sum_I e^{-N P_{|I|}}\). Whenever every block finds a donor, all bridges are true and more than \(g/8\) even sites are preferred. The actual minimum corner loss then passes the strict native test.

Thus \(\lceil g/L\rceil\) intervals suffice if
\[
 N\nu^3\gamma\,2^{-c_+L}/(L/2+1)\ \ge\ \log(\lceil g/L\rceil/\delta).
\]
Use the largest multiple of eight below the chosen \(L\). For \(N=g^{A+o(1)}\) and any fixed inverse-polynomial failure target, subtracting \(O(\log\log g)\) from \(\log_2 N\) before dividing by \(c_+\) suffices. This gives \(s\le(c_++o(1))g/\log_2N\). The explicit donor scan takes \(O(Ng)\) operations after decoding the old pairs. Switch one itself has ordinary early probability \(>1-2^{-64m}\); exact stratification can be implemented by rejection at mean cost less than \(1/(1-2^{-64m})\) early draws per switch-one draw. The given exact early sampling cost is separate. The grouped order on the very same source and matching fractions already supplies a passing descendant from one switch-one particle with failure \(<2^{-766g}\). The constructive results concern a verified passing word. Sampling the full late distribution with small moment requires relative weights among its words.

For comparison at the printed strengths, the two reference copy-error probabilities satisfy \(p_1=2p_0(1-p_0)\). Hence the even-minus-odd bias on 24 copies is squared between phases, giving \(q_+=2q_-/(1+q_-^2)\). The definitions above give \(p/\gamma<12\) from \(e^{146/500}\le1/(1-146/500)\) and \(q_+\le2^{-89}\). Expanding the two relative entropies, the difference \(c_+-c_-\) is at most
\[
 \tfrac18\log_2 12+H_2(1/8)-\tfrac12 H_2(1/4)
       +\log_2(1/\nu)+\tfrac38\log_2(1/(1-\gamma))<5/8 .
\]
The first term is below \(9/20\) by \(12^5<2^{18}\), the entropy difference is below \(1/6\) by \(2^{44}3^9<7^{21}\), and the last two terms together are below \(8q_+\). In the low-odds limit the leading coefficient of the necessary and sufficient interval prices is therefore the same, \(\tfrac18\log_2(1/q_+)\). The exact fixed-strength critical constant remains open. [Native homogeneous odds](sat-from-affine-observations-on-the-physical-xor-path.md#physical-weights-of-complete-syndromes)

## Population required even with single-site donors

If \(Np\le1/16\), sum the preferred counts of all \(N\) ancestors. At exponent \(\log 2\) the mean exponential is at most \((1+p)^{gN}\). Every passing mosaic needs more than \(g/8\) available preferred terminals, so even with arbitrary per-site donors its success probability is at most \(e^{g/16}2^{-g/8}<e^{-g/50}\). This also permits switches chosen before each fresh draw.

Conversely \(N\ge 2/(\nu^4\gamma)\) switch-one particles suffice if \(g\) intervals are allowed. At each site choose a donor with true bridge whenever available; on an even site prefer one also supplying a preferred terminal. To price the latter availability, the event that a single donor supplies \(t_i=v_i=\cdots=v_{i+3}=1\) has probability at least \(\nu^4\gamma\) given all its original bits outside these five. Across the independent pool, failure at this site has conditional probability at most \(e^{-2}<1/4\) after all those exteriors are fixed. Treat even positions of residue zero and two modulo four separately. Within either residue class the tested four-site blocks are disjoint, so the same failure bound holds after any earlier tests in that class. A binomial tail gives at least \(g/4\) preferred even sites in total except with probability \(2e^{-g/32}\). A position forced to inherit a false bridge has conditional probability at most \((1-\nu)^N<2^{-88}\), hence \(Z\le g/64\) except with probability \(2^{-3g/8}\). On the intersection the native loss is at most \(g/2-g/4+3g/64<3g/8\). Since \(\gamma>q_+/12\) and \(\nu^4>15/16\), the sufficient budget is at most \(\lceil32/q_+\rceil\). This gives the temperature scale of the required population without conditioning a draw on any bridge or using rare switch-zero particles.

The checker scores 18,240 literal shared-word completions and 1,110 cyclic donor schedules; all 108 optimized results match exhaustive search, including 20 failing and 88 passing controls. On 48 positions two donors each attain the strict threshold 18 while their two-interval recombination attains 12. The helper comparison checks 7,424 signed repairs, attaining the 97-site bound. Two literal late encodings on the small padded layout check 248,164 formula tables, a passing word and a failing word. [Reproduction](../experiments/check_shared_corner_recombination.py)

    python3 -Bu experiments/check_shared_corner_recombination.py
