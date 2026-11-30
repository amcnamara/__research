# A ternary root prediction for the only positive SAT clause

Consider the connected exact-five parents with a sole positive row and three guarded branches. A uniform polynomial-time quantum algorithm that predicts an extendible **root slot** with average success \(1/3+1/{\rm poly}(n)\) on the isolated linear probes below would put SAT in BQP. Fresh independent classical outputs of the quantum algorithm suffice. Conversely SAT in BQP supplies such a predictor by verified search. The input gives the signed clauses and public construction convention. The output consists of one of three positions in an identifiable clause. Construction of a predictor with the stated advantage on every isolated source remains open. The affine subclass has a deterministic exact predictor and an archived pair of named native words. [Signed affine constructor and scored witnesses](choosing-a-retained-horn-head-on-a-signed-one-seed-sat-ring.md)

## A fixed arrangement of scopes for every probe

Let \(F\) be a polynomial-size Boolean verifier with exactly one accepting \(n\)-bit input \(x\). Use a proper ternary CNF for its circuit, reading its original \(n\) designated input variables. Other verifier variables may be existential as long as the accepting projection onto these \(n\) bits is unique. For \(r\in\mathbb F_3^n\), program the three branches by
\[
                   F_j=F\ \land\ \big[r\mathbin{\cdot}x=j\bmod 3\big],
                   \qquad j=0,1,2.
\]
Use one-hot three-bit states at each time \(0,\ldots,n\). A positive triple and three pair exclusions impose each one-hot condition. The initial state is zero. At step \(i\) three named bits \(b_{ik}\) are fixed by signs to the indicators of \(r_i=k\). Introduce \(c_{ik}\leftrightarrow (x_i\land b_{ik})\). For a present state \(a\), send \(x_i=0\) to the same state, and send \(c_{ik}=1\) to state \(a+k\). Every condition here has a ternary CNF of the same scopes for all coefficients. Make a unit or binary row proper by adjoining fresh pads with all possible signs. Fix the final state to \(j\) in branch \(j\). To read its address after arbitrary relabeling, append \(j\) disjoint feasible triples, each repeated three times, to that branch. The split printer turns the repeated work uses into distinct rows.

Gate all the branch clauses, combine their roots and split the work to exact degree five as in the companion construction. The scopes, number of rows and root-cycle lengths of this parent are independent of \(r\). Within a fixed template only signs change. From its signed clauses the positive root and the directed copy cycles are readable. The three root cycles have lengths \(1+|F_j|\), in increasing steps of three, so their lengths identify \(j\) even under anonymous renaming. On a feasible assignment a positive root copy forces its branch active. Conversely every satisfying assignment of branch \(j\) extends with only that root active. Hence exactly one slot can be retained in a coherent Horn word, namely \(r\cdot x\). Additional pad choices leave this assertion about the slot unchanged.

On four probes the executable checker solved all twelve forced-slot instances of the 10,270-clause parents independently. Their unsigned row-by-row scopes agreed, their root cycles had lengths 169, 172 and 175, and their feasible slots were \(0,1,2,1\). The test also checked all 774 conditioned residues in its small exhaustive bank. The proof applies to every \(r\) at every size. The reduction can pass the signed parent or its polynomial-size ring to a predictor. For a predictor on a further complete print the reduction needs a uniform polynomial-time compiler at the chosen fixed parameters and a way to read the returned slot. [Fixed-scope compiler and fresh-reply decoder](../experiments/three_way_sat_seed_probes.py) · [Exact branch and Fourier controls](../experiments/check_three_way_head_probes_and_fresh_trit_decoding.py)

## Recovering the original witness

Suppose for each verifier with a unique accepting input that a predictor emits \(J\in\mathbb F_3\) and
\[
 p=\Pr_{r,J}[J=r\cdot x]\ge 1/3+\delta .
\]
Here \(r\) is uniform, each call can be run fresh, \(\delta\) has a known inverse-polynomial lower bound, and the runtime is bounded on every input. For \(\omega=e^{2\pi i/3}\), set \(f(r)=\mathbb E[\omega^J\mid r]\) and \(\widehat f(y)=\mathbb E_r f(r)\omega^{-y\cdot r}\). Each wrong answer has real phase \(-1/2\), regardless of how the errors split. Thus
\[
          {\rm Re}\,\widehat f(x)=(3p-1)/2\ge\gamma=3\delta/2 .
\]
Parseval gives \(\sum_y|\widehat f(y)|^2\le1\). Symmetric errors attain equality in the lower bound on the magnitude of this particular coefficient. Uniform random trits at success \(1/3\) can give \(f=0\).

With coherent access, run the reversible predictor at a uniform superposition of \(r\), apply \(\omega^J\) to its output and uncompute. The amplitude of clean work at address \(r\) is \(f(r)\) times the original address amplitude. An inverse Fourier transform over \(\mathbb F_3^n\) gives \((x,\mathrm{clean})\) with probability \(|\widehat f(x)|^2\ge\gamma^2\). The compiler is deterministic and reversible with temporary storage. Purification handles random or measured subroutines. Polynomially precise gates preserve an inverse-polynomial hit rate. Measured candidates can be checked directly.

There is also a decoder using only independent trit samples. For a prefix \(a\in\mathbb F_3^\ell\), orthogonality in the suffix gives
\[
 W(a)=\sum_b |\widehat f(a,b)|^2
     =\mathbb E_y\left|\mathbb E_s f(s,y)\omega^{-a\cdot s}\right|^2.
\]
Choose a uniform suffix \(y\) and independent uniform prefixes \(s,s'\). Draw independent outputs \(J,J'\) at \((s,y),(s',y)\), including when those two addresses coincide. The real part of \(\omega^{J-J'-a\cdot(s-s')}\) estimates \(W(a)\) without bias. It takes value 1 at equality and \(-1/2\) otherwise. Process the three children of every surviving prefix. With \(K=\lfloor4/\gamma^2\rfloor\) and desired failure probability \(\epsilon\), take
\[
       T=\left\lceil18\gamma^{-4}\log(6nK/\epsilon)\right\rceil
\]
independent samples per tested child, with two replies per sample. The bounded-range Hoeffding estimate gives error at most \(\gamma^2/4\) except with probability \(\epsilon/(3nK)\) per test. Keep estimates at least \(\gamma^2/2\). Abort a trial if more than \(K\) prefixes survive at any level. Fresh draws make the union bound valid conditionally on all earlier adaptive choices.

On the simultaneous accuracy event every prefix of \(x\) survives because \(W\ge\gamma^2\) there. Every retained prefix has \(W\ge\gamma^2/4\), so at each level there are at most \(K\) by Parseval. Verify the Boolean leaves against \(F\). This uses \(O(n\gamma^{-6}\log(nK/\epsilon))\) predictor calls and polynomial classical work, with an explicit cap also on sources outside the isolation promise. The checker compared 516 exact Fourier quantities and 760 paired-prefix identities, and recovered a verified witness with 13,608 independent classical calls to an asymmetric example. [Decoder and test](../experiments/check_three_way_head_probes_and_fresh_trit_decoding.py)

For arbitrary SAT, isolate a random surviving witness first. With \(w>0\) accepting inputs, choose the number \(k\) of random affine hash bits uniformly from \(1,\ldots,n+1\), and keep only inputs hashing to zero. Some \(k\) has \(\mu=w2^{-k}\in[1/4,1/2]\). For the number \(Z\) of survivors, pairwise independence gives \(\mathbb E Z=\mu\) and \(\mathbb E Z(Z-1)\le\mu^2\), hence \(\Pr(Z=1)\ge\mu-\mu^2\). Encode the hash with a polynomial-size circuit and score the original input coordinates. Repeat isolation and decoding polynomially often, accepting only directly verified witnesses. On an unsatisfiable source every candidate fails verification. A bounded-time quantum predictor therefore gives SAT in BQP. Conversely SAT in BQP gives a verified search procedure for a feasible assignment of the three-branch parent using polynomially many amplified decisions, which yields an active root. Classical randomized prediction gives the analogous one-sided randomized SAT search. This uses established randomized isolation, also used previously for a binary marked parity. [Valiant and Vazirani, 1986](https://ics.uci.edu/~vazirani/ValVaz.pdf) · [Earlier binary native probe](one-relative-active-sign-of-an-isolated-native-word.md)

Under the external premise \(P=\mathrm{BQP}\), existence of the stated predictor would imply \(P=NP\). Neither the search reduction nor the affine construction establishes its existence on all isolated SAT sources. A wrong root has an attainable single raw disagreement, so a word passing the native cutoff on these sparse-gap controls alone does not implement the predictor. [Native price of a wrong root](choosing-a-retained-horn-head-on-a-signed-one-seed-sat-ring.md#when-one-failed-clause-reaches-the-native-cutoff)
