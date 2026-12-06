# Reversible preparation queries for a cold SAT word after erasing its frame

On the two buffered hot fibers of the received SAT matrix, let \(Q_j(\epsilon)\) be the infimum, over samplers, of their worst-case expected number of reversible program queries at total variation error \(\epsilon\). Here \(j\) counts the retained rows changed by the switch. Request the entire canonical word, average over the private frame, and erase that frame. Write \(B=\log(1/w)\) at the last registered weight \(w=524643/134217728\). Then
\[
\lim_{j\to\infty}\frac{\log Q_j(\epsilon)}{\sqrt j}
   =\frac{B}{2}\Phi^{-1}(1-2\epsilon)
       \quad(0<\epsilon<1/4),\qquad
\lim_{j\to\infty}\frac{\log Q_j(0)}{j}=\log\cosh(B/2).
\tag{1}
\]
Thus reversible access halves the fixed-accuracy exponent relative to independent mixed-state copies. At exact accuracy it changes the exponential base from \(\cosh B\) to \(\cosh(B/2)\). These rates grant all ordinary conditional computations. They apply to the unknown hot program family, including programs whose genuine native words pass with exponentially high probability. [Fresh-copy theorem and native passage](copy-cost-of-a-full-cold-sat-word-with-the-private-frame-discarded.md)

## Supplied experiment

Use the received signed width-sixty matrix \(A,h\) on the original high-distance event. Choose \(s=\lceil\log^4(m+2)\rceil\) sites \(C\) in distinct rows in the sense that each row contains at most one chosen site. Write \(J\) for the \(j\) affected rows, \(s\le j\le128s\), and \(V\) for their union. The two possible hot words on \(V\) are zero and \(1_C\). Site bits outside \(V\) are independently fair before tilting. On undoing the uniform private site translation \(g\) the first fiber fixes the canonical coordinates \(Y_V=g_V\), and adding \(1_C\) gives the second fiber. Put
\[
 S(y)=2|h_J+A_Jy|-j,\quad t=w^{-S(g)},\quad f_t(x)=\frac{tx}{1-x+tx}.
\]
All arithmetic inside the weight is binary. The two ordinary cold masses have ratio \(t\), and their complete conditional output laws translate exactly by \(1_C\). Independence of the \(j\) rows makes \(S(g)\) a sum of independent fair signs. These properties hold for the received noisy signs as well. [Construction on actual sites](copy-cost-of-a-full-cold-sat-word-with-the-private-frame-discarded.md#two-hot-fibers-from-the-actual-sites)

The supplied black box prepares a purification with measured label probabilities \(1-x,x\). Its unitary \(U\), its inverse, and controlled applications each cost one query. The program is fixed before \(g\). Known filters, independent ordinary first-fiber draws and native completion have zero query cost. Nonoracle gates, ancillas and classical computation can be arbitrary. The lower bounds use the legal subfamily \(U_\theta\) which rotates \(|00\rangle,|11\rangle\) by \(\theta=\arcsin\sqrt{x}\) and acts identically on the orthogonal complement. There is no other information about \(x\). The upper bounds also allow arbitrary purifying garbage, since reflection about the complete prepared state uses \(U^\dagger\). An implementation using finite elementary gates must separately implement the given preparation, inverse, and known filters to its chosen precision.

Conditional on \(g\), draw the switched fiber with probability \(f_t(x)\). Let \(P_x\) be the canonical word law after discarding \(g\). For a positive threshold \(b\), pairing \(g\) with \(g+1_C\) gives
\[
 P_0(S(Y)\ge b)-P_x(S(Y)\ge b)
 =\mathbb E\!\left[1_{S\ge b}(f_{w^{-S}}(x)-f_{w^S}(x))\right],
 \qquad S=S(g).                                                     \tag{2}
\]
At \(x=0\), \(S(Y)=S(g)\). The sign of this measured statistic and its threshold use only the final canonical word.

## Overlap for an algorithm that can stop

Let two oracle choices generate output laws \(D_0,D_1\) and let their oracle unitaries differ by operator norm at most \(\delta\), including their inverses. If all other operations are common, their expected query counts \(T_i\) obey
\[
 1-\sum_y\sqrt{D_0(y)D_1(y)}
             \ \le\ \delta\sqrt{T_0T_1}.                              \tag{3}
\]
Indeed, purify randomization, intermediate measurements and stopped outputs, and make each terminated branch inactive. In slot \(t\), let \(a_{i,t}\) be the squared norm of the active query subspace on run \(i\). The overlap changes by at most \(\delta\sqrt{a_{0,t}a_{1,t}}\), since \(O_0^\dagger O_1-I\) vanishes on the inactive space and has norm at most \(\delta\) on the orthogonal sum of forward and inverse controls. The intervening isometries preserve overlap. Summation and Cauchy–Schwarz prove the bound with \(T_i=\sum_t a_{i,t}\). At a finite horizon add a timeout outcome. The measured affinity is at least the real part of the final purified overlap by Cauchy–Schwarz on each outcome. The timeout masses vanish as the horizon increases for an almost surely terminating sampler. This proves (3) after arbitrary output data are erased. It also bounds algorithms charged by their squared active norms under coherent control. For ordinary measured halting this sum is the expected number of calls. The overlap method and the squared active-query convention belong to the quantum adversary and Las Vegas query literature. [Belovs and Yolcu, *One-Way Ticket to Las Vegas and the Quantum Adversary*](https://arxiv.org/abs/2301.02003)

For the displayed rotations \(\delta=2\sin(\theta/2)\le\sqrt{2x}\). A scalar report of an event of probabilities \(p,q\) gives a lower bound \((\sqrt p-\sqrt q)^2/2\) on the left of (3). If \(q\le3p/4\), this charges at least \(p/128\) even for very small \(p\). A constant total variation difference also gives a constant charge since \(\mathrm{TV}^2\le2(1-\sum\sqrt{D_0D_1})\).

## The upper sampler

For a known frame let \(r=\max(t,1/t)\). Prepare the program and attach an acceptance flag with conditional probabilities \(a_0,a_1\), where \(a_1/a_0=t\) and \(\max(a_0,a_1)=1\). The accepted label has exactly the required posterior. The success probability \(p=(1-x)a_0+xa_1\) is at least \(1/r\). Use a Grover rotation for this known flag about the complete prepared state. After \(k\) iterations the success probability is \(\sin^2((2k+1)\phi)\) for \(\sin^2\phi=p\). Conditional on its success the full good vector retains its direction, so measuring the label is exact for every \(k\).

Set \(M=\lceil2\sqrt r\rceil\). With probability one half try the unamplified state, otherwise choose \(k\) uniformly in \(0,\ldots,M-1\). If \(p\ge1/4\) the first choice contributes success at least \(1/8\). If \(p<1/4\), the uniform choice has mean success \(1/2-\sin(4M\phi)/(4M\sin2\phi)\) with \(\sin2\phi\ge\sqrt{3/r}\), giving total success greater than \(1/8\). Retry independently until acceptance. Each trial uses \(2k+1\) preparation or inverse calls, hence the expected query count is \(O(\sqrt r)\). Starting with shorter geometrically growing bounds up to \(M\) also has this worst-case cost, since their sum is \(O(M)\). Finally draw the ordinary first-fiber word and apply the chosen switch. This uses standard amplitude amplification with unknown success probability. [Boyer, Brassard, Høyer and Tapp](https://arxiv.org/abs/quant-ph/9605034) · [Ozols, Roetteler and Roland](https://arxiv.org/abs/1103.2774) · [Earlier single-sector SAT normalization](copies-needed-to-normalize-one-privately-programmed-sat-row.md)

## Fixed total variation accuracy

Choose the least nonnegative integer \(b\) with \(\Pr(S>b)\le2\epsilon\). For \(|S|\le b\) run the exact sampler. Above \(b\) use a fair mixture of the forced second label and an unfiltered measurement of the unknown program. Below \(-b\) use the forced first label in that mixture. The two tail posteriors lie in \([x,1]\) and \([0,x]\), respectively; the two absolute errors are at most \((1-x)/2\) and \(x/2\). Pairing opposite frames gives joint word/frame TV error at most \(\Pr(S>b)/2\) and expected cost \(O(w^{-b/2})\). The fair binomial central limit theorem gives \(b/\sqrt j\to z=\Phi^{-1}(1-2\epsilon)\).

For \(0<a<z\), set \(x/(1-x)=w^{a\sqrt j}\). In (2) the event \(S(Y)>0\) changes in probability by \(1-\Phi(a)+o(1)>2\epsilon\). This follows by splitting \(S/\sqrt j\) at \(a\pm\eta\), taking the binomial limit and then letting \(\eta\) decrease to zero. Even allowing error \(\epsilon\) on each law leaves a constant difference. Equation (3) requires worst-case expected cost \(\Omega_a(1/\sqrt x)\). Letting \(a\) increase to \(z\) proves the first limit in (1). For \(\epsilon\ge1/4\) the known zero-query midpoint already suffices for the erased-frame marginal. [Midpoint and quantile controls](copy-cost-of-a-full-cold-sat-word-with-the-private-frame-discarded.md#the-sharp-accuracy-dependence)

## Exact sampling

Let \(A_Q=\cosh(B/2)\). The exact upper bound is \(O(\mathbb E w^{-|S|/2})=O(A_Q^j)\), since sign symmetry gives \(\mathbb E w^{-|S|/2}\le2\mathbb E w^{-S/2}=2A_Q^j\). For a positive value \(s_0\) on the lattice of \(S\), put \(p_{s_0}=\Pr(S\ge s_0)\) and choose \(x/(1-x)=w^{s_0}\). On \(S\ge s_0\), the first posterior in (2) is at least \(1/2\) and the second is at most \(w^{2s_0}\). Thus \(P_x(S(Y)\ge s_0)\le3p_{s_0}/4\), using \(w<1/2\). The charge in (3) is \(\Omega(p_{s_0})\), so
\[
 Q_j(0)\ \ge\ c\,p_{s_0}w^{-s_0/2}.                                  \tag{4}
\]
The binomial measure tilted by \(w^{-S/2}/A_Q^j\) has independent signs with plus probability \(1/(1+w)>1/2\). Its mean grows linearly, and its variance is at most \(j\). An interval of length \(4\sqrt j\) around the mean has probability at least \(3/4\); eventually this interval is positive and some lattice atom in it has mass at least \(c/\sqrt j\). Applying (4) at that atom gives \(c_w A_Q^j/\sqrt j\le Q_j(0)\le C A_Q^j\). This proves the second limit in (1).

If the algorithm must respect an independently supplied classical frame and return the exact conditional at **each** frame, the expected cost is \(\Theta(A_Q^j)\). At a fixed frame with \(t\ge1\), compare the baseline \(x=0\) to \(x=1/(1+t)\), under which the switched label has probability \(1/2\). Truncate the algorithm after \(L=\max(1,\lceil8\mathbb E_0T(g)\rceil)\) queries. At zero the time-out probability is at most \(1/8\). The usual bounded-query hybrid, telescoping the purified vectors, bounds total variation of the two truncated experiments by \(L\delta\). The switched label has zero baseline probability, so at the alternative its full probability is at most \(L\delta+(1/8+L\delta)\). Hence \(\mathbb E_0 T(g)\ge c\sqrt t-O(1)\). For the known external frame the alternative can be chosen separately for each \(g\), and the lower bound always charges the common baseline. Averaging over \(S>0\) and using \(\mathbb E[1_{S>0}w^{-S/2}]\ge A_Q^j-1\) proves the claim for ordinary stopped calls. For the frame-erased problem (4) leaves a factor of order \(\sqrt j\) between the finite-size bounds.

No finite deterministic cap on the number of queries can implement the exact marginal for \(j>0\). A bounded-query outcome probability for the rotation oracle is a trigonometric polynomial in \(\theta\), even with adaptive measurements and averaged unobserved frames. This follows by multiplying the degree-one entries of \(U_\theta\) or its inverse along either side of the density matrix. In (2) take \(S(Y)>0\). As a function of \(x\), each term \(f_t(x)\) for \(t=w^{-s_0}>1\) has a simple pole at \(-1/(t-1)\) with nonzero weight, distinct from all other positive-imbalance poles. The opposite term \(f_{1/t}\) has its pole above one. Substitution \(x=\sin^2\theta=(2-z^2-z^{-2})/4\) with \(z=e^{i\theta}\) leaves a pole at finite nonzero \(z\). A trigonometric polynomial is a Laurent polynomial in \(z\), which cannot have that pole. Agreement on the physical interval would force the two rational functions to agree identically. Random stopping is essential to the exact upper bound.

## Disjoint late outputs give the exact order with ordinary stopped queries

For a procedure that must work for any supplied reversible preparation with the stated label probabilities, the sharper frame-erased bound is
\[
                         Q_j(0)=\Theta_w(A_Q^j).                      \tag{5}
\]
The lower bound charges the **one common input** \(U_0=I\). It holds even for a single family of rotations \(U_\theta\) when the unknown angle can have either sign and range over a full period. The measured hot label then has \(x=\sin^2\theta\) for every real \(\theta\). Each run may use controlled calls, intermediate measurements and a random stopping time. Here one invocation of a controlled oracle counts as a call on the trajectory that invokes it.

For every positive lattice atom \(s_0\) let \(p=\Pr(S=s_0)\) and \(t=w^{-s_0}\). The paired-frame identity holds for equality at \(s_0\) as well. Thus the **entire** probability of reporting \(S(Y)=s_0\) is \(p[1-f_t(x)+f_{1/t}(x)]\le p\) for every \(\theta\), and equals \(p\) at zero. Let \(q_L(\theta)\) be the probability of reporting this particular atom and halting within \(L\) physical queries. It is a nonnegative trigonometric polynomial of degree at most \(2L\), and \(q_L(\theta)\le p\) on the entire real circle. For infinite measurement records the bounded-query event follows by truncating all other operations and taking increasing limits. The trigonometric polynomials of a fixed degree form a finite-dimensional space, and pointwise convergence at \(4L+1\) distinct sample angles suffices for convergence of their coefficients.

Any trigonometric polynomial \(q\) of degree \(D>0\) bounded by \(p\) on the circle has \(|q'|\le e Dp\) there. Indeed \(z^D q\), with \(z=e^{i\theta}\), is a polynomial of degree at most \(2D\). The maximum principle applied inside the disk to that polynomial and its reversal gives \(|q(u+iv)|\le p e^{D|v|}\). Cauchy's formula on a disk of radius \(1/D\) gives the derivative bound. A constant polynomial satisfies the bound with zero derivative.

At \(\theta_s=\arctan(w^{s_0/2})\) the complete probability of this atom is at most \(3p/4\) by the same posterior comparison as in (4). Choose \(L=\lfloor1/(16e\theta_s)\rfloor\). Then \(q_L(0)\le3p/4+2eLp\theta_s\le7p/8\). Under the single baseline input, probability at least \(p/8\) both reports this atom and takes more than \(L\) queries. The events for different positive \(s_0\) are disjoint. Since \(L+1>1/(16e\theta_s)\) and \(\theta_s\le w^{s_0/2}\),
\[
 \mathbb E_0 T
 \ \ge\ \frac{1}{128e}\sum_{s_0>0}\Pr(S=s_0)w^{-s_0/2}
 \ \ge\ \frac{A_Q^j-1}{128e}.
\]
Together with the joint upper sampler this proves (5) for the canonical word alone. The same sum is valid without binomial independence for any symmetric imbalance law with the exact two-fiber translation.

A promise specifying the nonnegative-angle implementation \(0\le\theta\le\pi/2\) only gives the small bound on \(q_L\) along that arc. For that narrower promise, (4) still proves the exact exponential rate. For the cost model charging fractional squared active norm even across coherent queries, (3) also proves that rate. Equation (5) prices ordinary invocations under the full preparation promise.

Both fibers retain the named exterior assignments. The parent native bound \((1+256^{128})^{60j}e^{-0.000030m}\) on failure applies to each fiber at every frame on the typical good YES event. One public first-fiber draw already achieves this passage guarantee. Obtaining ordinary conditionals from an unrestricted signed SAT input and proving a complexity-class implication remain open.

## A dyadic gate circuit and complete words from both numbered printers

At the registered last weight the two-fiber upper sampler has an exact circuit for its known acceptance test. Given the recovered signed rows, compute the frame imbalance $s=S(g)$. Initialize $b=27|s|$ tag qubits with Hadamards and put $A=524643^{|s|}$. Accept the favored label with certainty and the other label when the uniform tag is less than $A$. On positive imbalance label one is favored. On negative imbalance label zero is favored. At zero both labels pass. The success probabilities therefore have the required ratio $w^{-s}$. Reversible binary comparison with a known constant uses $O(b)$ two-control gates and clean scratch. All comparison scratch is uncomputed before amplification. This construction uses exact Hadamards, reversible Boolean gates, a phase flip and the supplied preparation. [Measured circuit and sampler](../experiments/amplifying_a_reversible_program_on_buffered_named_sat_fibers.py)

Each trial starts from zero, calls the supplied $U$, and executes the known tag preparation and flag circuit. One amplification iterate negates the success flag, uncomputes the entire preparation with $U^\dagger$, reflects at the all-zero input and recomputes. The reflection includes every program work qubit and the tag and flag. With $q$ supplied program qubits, a trial of $k$ iterations uses $k+1$ forward and $k$ inverse calls, zero controlled program calls, at most $2(q+b)+1$ wires and serial depth $(k+1)d_U+k d_{U^\dagger}+O((k+1)(q+b))$. The forward and inverse depths are supplied resource costs. A backend receives a gate stream and measures two output wires. A failed flag triggers a fresh trial with the *same* fixed preparation. [Amplitude amplification with an inverse](https://arxiv.org/abs/quant-ph/0005055)

The implementation starts with window one and doubles up to $M=\lceil 2\sqrt{2^b/A}\rceil$. At each window it tries the half-unamplified, half-uniform-iterate rule above eight times before increasing the bound. Once a window reaches $2/\sqrt p$, where $p$ is the actual single-trial unamplified success, its mixed success probability is at least $1/8$. For $p\ge1/4$ this holds at every window. Thus eight trials leave failure probability at most $(7/8)^8<1/2$, which pays for doubling the next window. Summing both sides of the first sufficient window gives expected $O(1/\sqrt p)$ actual program calls, uniformly including the highest repeated window. The receiver computes the window cap by integer arithmetic. It learns neither $p$ nor the hot label probability. Every successful length has the same conditional label law, so the random stopping policy preserves the posterior. [Unknown-success search](https://arxiv.org/abs/quant-ph/9605034)

The public function samples a uniform private frame, draws the heralded label or the specified approximate-tail mixture, draws an independent ordinary first-fiber word, applies the chosen switch and completes the native pivots and private variables. Its return contains the native loss and full numbered assignment. The default reference enumerates all $2^{n-|V|}$ unbuffered assignments with exact integer Gibbs tickets. Its time can be exponential on general inputs. A supplied conditional sampler can replace it. The binomial cutoff checks independence of the changed rows before using the promised TV bound. The exact sampler uses random stopping, with finite expected calls and unbounded worst-case circuit depth. If a device needs a hard cap, truncating at $L$ calls adds at most the ideal timeout probability in TV for any fixed fallback output. Trace-distance error at most $\delta$ per oracle application adds at most $L\delta$ on this truncated circuit, and an ordinary conditional sampler of uniform TV error $\eta$ adds at most $\eta$. The exact claims assume the given unitary and its adjoint, clean reset, an ideal measurement and fair randomness.

The exact software replay supplies unitaries proportional to Gaussian-integer matrices and includes complex entangled program garbage. For the large tags it represents amplitudes per individual tag in the two permutation-invariant classes. Their exact multiplicities are $A$ and $2^b-A$. Conjugating the input-zero reflection by the tag Hadamards subtracts twice the multiplicity-weighted mean on the program-zero, flag-zero component. This realizes the same complete-state reflection up to an irrelevant common scale. Each iterate actually applies the supplied forward or adjoint map, then the distribution is measured using integer tickets for squared amplitudes. A separate sparse backend executed 390 complete small trial circuits gate by gate, including the expanded tag register and scratch, for 16,380 primitive operations. The conditional label law changed on 30 controls when the reflection mistakenly included nonzero program garbage. The equal-posterior and success-probability tests cover 750 exact observations. All 200 comparator tests at the last weight restored their scratch, including tags on both sides of the threshold at 125 changed rows. Direct full-cube enumeration compared 49,152 joint frame/word atoms at exact accuracy and another 49,152 at the specified TV budget. [Independent gate, frame and word checks](../experiments/check_amplified_named_sat_words_from_reversible_preparations.py)

Both physical inputs use the earlier signed, relabeled socket fixtures with 240 exterior sites, 256 pivots, 250 retained parity rows and one received sign flip. The same two-center selection leaves exactly two free sites on each print. The 124 and 125 affected rows respectively have full row rank. Every one of the eight atoms from the two fibers at each prescribed frame was checked against the original tilted masses. The following are unfiltered output scores. The strict finite cutoff is 720.

| Printed input | Clauses | Imbalances in the controlled-frame test | Costs of the three full words | Fresh uniform-frame costs at TV budgets 0, 1/100, 1/8 |
| --- | ---: | --- | --- | --- |
| Bare | 145,920 | 2, −2, 2 | 624, 746, 736 | 743, 694, 732 |
| Decorated | 192,000 | 1, −1, 1 | 741, 724, 809 | 718, 714, 678 |

For the three controlled frames the bare forward/inverse counts were 289/238, 1/0 and 280/231. The decorated counts were 32/11, 1/0 and 56/23. Within each triple the same hot unitary was supplied before the frame. The twelve full words used every received integer name and were scored directly on 2,027,520 literal clauses in total. Five passed the finite cutoff. The target law includes the other seven outcomes. The growing high-probability native passage bound uses the additional typical YES event stated above; these finite draws test the implemented distribution and complete native outputs. The existing asymptotic lower bounds price oracle access. They continue to grant the ordinary conditional computation and the preparation's implementation.

## Original submitted gates and finite expected calls

A second backend consumed the complete emitted gate stream for the first controlled frame on each printer. It propagated Boolean decision diagrams through the two-control gates of the actual comparator, including its cleanup. It recovered the number of accepted tag assignments for each label, independently identified the exact initial segment of binary tags, and verified that the all-zero phase flips just the all-zero data input and restores every scratch wire. It then used the two certified tag classes to execute every supplied $U$ and $U^\dagger$ exactly. The bare print used a 54-bit tag with $2^{54}$ possible strings and submitted 129,897 gates. The decorated print used a 27-bit tag and submitted 4,788 gates. This backend reproduced the first bare and decorated full words' losses 624 and 741 on the original 145,920 and 192,000 clauses. It rejected a comparator with missing cleanup and a phase that selected the wrong input. The reported counts treat a Toffoli with specified control polarities and each supplied program invocation as one operation. [Gate verifier and finite call prices](../experiments/check_registered_gates_and_calls_of_buffered_sat_amplification.py)

At a known unamplified success probability $p$, let $G_0=1$, $G_{-1}=-1$ and $G_{k+1}=2(1-2p)G_k-G_{k-1}$. At window $m$ the mixed trial uses $(m+1)/2$ invocations on average and succeeds with probability
\[
             B_m=\frac p2+\frac1{2m}\sum_{k=0}^{m-1}pG_k^2 .
\]
The continued cost at the last window is $(m+1)/(2B_m)$. At any earlier window with later cost $L$, the current expected cost is
\[
       \frac{m+1}{2}\sum_{h=0}^7(1-B_m)^h+(1-B_m)^8L .
\]
This identity allows a trial's length and its success to be dependent. Each continuation starts independently following a failed measurement. The program under test does not know $p$. The analysis uses it to price the defined random circuit.

The resulting expected numbers of *forward plus inverse* invocations are enclosed below. For the unamplified comparator, each independent call costs one and the mean is $1/p$. The comparison is for these two sampling procedures at a given known frame and evaluation input.

| Imbalance | Actual hot label-one mass | Amplified expected calls | Unamplified expected calls, floor |
| ---: | ---: | ---: | ---: |
| 1 | 1/257 | 38.853834–38.853835 | 128 |
| 1 | 0 | 54.618293–54.618294 | 255 |
| 2 | 1/65,537 | 554.997610–554.997611 | 32,746 |
| 2 | 0 | 776.002359–776.002360 | 65,447 |

For certification the checker rounds the recurrence on an integer grid. A unit of roundoff at an earlier step propagates through $U_i(1-2p)$, the second-kind Chebyshev polynomial, of absolute value at most $i+1$ on the unit interval and its negative. This follows from the unit-circle sum of $i+1$ unit complex numbers. Summing the errors gives at most $k(k+1)/2$ grid units at step $k$. Outward rounding of all success sums and the finite continuation formula gives the displayed intervals. Exact circuit weights checked 384 of those window enclosures on independent inputs. The finite improvement here concerns the actual stopped sampler on the two buffered fibers. The numbers in the table do not assert an optimum for samplers given the value of the hot mass.

Independent verification of the earlier query proof used the disjoint observable atoms of the emitted canonical word. For a positive atom of baseline mass p and t = w raised to minus its imbalance, the alternative with hot mass 1/(1+t) has atom mass p(1/2 + 1/(1+t²)), at most 3p/4 at this weight. The bounded-query output polynomial stays at most p around the entire angle circle only under the full signed-rotation promise. This supplies the disjoint late-output charge at one common baseline for ordinary stopped invocations. The signed archives of `0be88aa0` and `9d568a1a` replayed the sampler, preceding independent-copy regression and registered gate/cost audit with Homebrew Python and single-threaded OpenBLAS. This is family 947.
