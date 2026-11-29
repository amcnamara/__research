# Certifying the physical mean after edits to the original clauses

For every fixed \(c>0\), take \(q\sim c n^{3/2}\) distinct uniform triples and print four ordinary clauses for each parity. Labels may be fair, or have any fixed bias \(\rho\in[0,1]\) toward an unknown signed word. There is a fixed Boolean moment level and a deterministic polynomial-time algorithm with the following guarantees.

* On every nonempty proper input it returns a scored assignment and a rigorous interval for optimal old loss. On either registered side-thirteen robust print it returns an interval for the actual unpinned row mean. It gives a point estimate only when the interval has the requested radius.
* With probability tending to one over the original sample, the same procedure gives the \(2^{-22}\) numbered and \(2^{-26}\) microscopic accuracies on **every** result of at most \(2^{-24}m\) ordinary clause replacements, insertions or deletions, where \(m=4q\). The edits may depend on every scope, sign and planted bit. The new clauses may use fresh names or remove old ones. The unsigned microscopic input retains multiplicities.
* For \(\rho\ge3/4\), on the same kind of event **every** result of at most \(m/256\) edits has a constructed word of true old loss strictly below \(3m'/32\), where \(m'\) is the received count. This includes the noiseless satisfiable model and the original \(1/8\)-noise model. The word and its loss are available in the recovered old names.

The running time is polynomial at fixed \(c\) and fixed precision on all inputs. The level sufficient for small \(c\) can be very large. Statistical completeness invokes a July 2026 random-refutation preprint. Soundness uses Boolean positivity and the registered physical calibration. The earlier boundary-product decoder recovers the clean planted word but can lose all of its fixed-order tests after a vanishing fraction of adversarial deletions. This certificate applies also to that connected expurgation. [Clean decoder](recovering-the-hidden-parity-word-at-every-fixed-critical-density.md) · [Connected deletion control](one-hidden-permutation-gauge-at-the-critical-loss-error.md) · [Physical calibration](positive-wire-contraction-for-the-unpinned-robust-row-mean.md)

## From fair equations to a joint moment bound

Use spins \(x_i=(-1)^{w_i}\). Write \(x_e=\prod_{i\in e}x_i\), \(N=\binom n3\), \(K=N^{-1}\sum_e x_e\), and \(P_H=\sum_{e\in H}x_e\) for a simple \(q\)-subset \(H\). In the Boolean quotient \(x_i^2=1\), let \(\|f\|_d=\sup_{\mu}|\mu(f)|\) over normalized degree-\(d\) positive pseudoexpectations, with \(d\ge6\) even. The moment matrix on squarefree monomials of degree at most \(d/2\) is positive semidefinite with unit diagonal. Every represented Walsh character therefore has absolute pseudoexpectation at most one. Sign changes of variables are isometries. Restricting a functional or extending it with independent fair new signs preserves feasibility, the latter by averaging the squared polynomial separately in the new signs.

**External input.** Schmidhuber and Hastings, *The Kikuchi Hierarchy is Sharp for kXOR*, arXiv v1, July 31, 2026, Theorem 2.5 and Corollary 10.4, give a degree \(O(\ell)\) Boolean sum-of-squares proof bounding the absolute normalized advantage of a fair ternary XOR by \(\epsilon\) with probability \(1-o(1)\) when \(q\ge C_{3,\delta}\epsilon^{-2}n^{3/2}/\sqrt\ell\), \(2\le\ell\le n/3\), \(\ell\log n\le n^{1-\delta}\). The proof can be evaluated in \(n^{O(\ell)}\) bit operations. The odd-arity construction is sound for every rooting, with tightness joint over the rooting and instance. Thus the probability of **existence** of a proof on the instance also tends to one. The source is a preprint and we take that theorem as an external dependency. Its sample uses independent uniform proper triples with replacement. For \(q\sim c n^{3/2}\) the probability of distinct triples is \((N)_q/N^q\to e^{-3c^2}>0\). Conditioning transfers the high-probability result to our simple sample. Choose a sufficiently large fixed \(\ell\) for the required density and fixed \(\epsilon\), then one even \(d\) large enough for all certificates used below. [Authors' manuscript and status](https://arxiv.org/abs/2607.29672v1) · [Theorem 2.5 and Corollary 10.4](https://arxiv.org/html/2607.29672v1)

**Centered noise.** Put \(z_i=\sigma_i x_i\), where \(\sigma\) is the hidden word. The clean score is \(F=1-8V/m=q^{-1}\sum_{e\in H}\xi_e z_e\) with independent \(\mathbb E\xi_e=\rho\). At \(\rho=3/4\), assign every negative check seven minus signs. At every positive check draw a uniform four-subset of seven colors and assign plus signs there and minus signs elsewhere. Each color is an independent fair-sign table across the scopes, and the seven tables can be dependent on each other. At each check the sum of its seven signs divided by four is exactly \(\xi_e-3/4\). A union bound on the seven marginal tables bounds the centered norm by \(7\epsilon q/4\) with high probability.

For any \(\rho\in[0,1]\), choose independent auxiliary signs given the noises. Set \(\zeta_e=-1\) if \(\xi_e=-1\). At a positive check take \(\zeta_e=+1\) with probability \(1/(1+\rho)\). Each auxiliary sign is marginally fair, independent of the other scopes and signs. Its conditional mean is \((\xi_e-\rho)/(1+\rho)\). The unconditional bad-certificate probability is \(o(1)\), hence its conditional probability given \((H,\xi)\) is \(o(1)\) in probability by Markov. The norm on any bad trial is at most \(q\). Convexity bounds the centered norm by \((1+\rho)(\epsilon+o(1))q\) with high probability, where vanishing deterministic error thresholds can be chosen from the bad probability. All gauges use the same event in relative coordinates.

**Fluctuations of the supports.** Given \(H\), sample a uniform disjoint \(q\)-subset \(B\). On their uniform union the labels for \(P_H-P_B\) are uniformly balanced. Couple these to independent fair signs by flipping a uniform subset of the excess sign of size \(|\mathrm{Bin}(2q,1/2)-q|=o(q)\) with high probability. Permutation symmetry gives exactly the balanced law. Each sign correction costs at most two in degree-\(d\) norm. Apply the external theorem at sample size \(2q\) to conclude \(\|P_H-P_B\|_d\le2q(\epsilon+o(1))\) with high probability. Since
\[
 \mathbb E[P_H-P_B\mid H]=\frac{N}{N-q}(P_H-qK),
\]
the same conditional bad-probability argument, using \(2q\) on bad trials, gives \(\|P_H/q-K\|_d\le2\epsilon+o(1)\). Taking \(\epsilon=2^{-29}\) gives, with probability tending to one,
\[
                 \|F-\rho K(\sigma x)\|_d\le e_0=2^{-25}.                    \tag{1}
\]
The two comparisons are used to prove performance. The executable only reads the received clauses.

## A word and a loss certificate from the same relaxation

Each proper OR failure indicator \(h\) has \(h^2=h\) and \((1-h)^2=1-h\) in the Boolean quotient. Both squares have degree at most six before reduction. Therefore \(0\le\mu h\le1\) for every feasible functional. Even replacing one clause by another costs at most one in loss norm. This holds simultaneously for all choices of edits on an instance satisfying (1). On the union of old and new names, write
\[
 F'=1-8V'/m',\qquad a=1-m/m',\quad b=\rho m/m',\quad
 \eta=(e_0+8\tau)m/m'.
\]
At most \(\tau m\) edits give \(m'\ge(1-\tau)m\) and \(\|F'-(a+bK(\sigma x))\|_d\le\eta\).

Compute a feasible \(\mu\) and an upper bound \(U\) for the relaxed maximum of \(F'\) with \(U-\mu F'\le\lambda=2^{-22}\). The assignment \(x=\sigma\) gives \(K=1\) regardless of the fresh bits. Thus \(a+b-\eta\le U\le a+b+\eta+\lambda\), and \(b\mu K\ge b-2\eta-\lambda\). If \(b>0\), put \(M=n^{-1}\sum_i\sigma_i x_i\). The exact identity
\[
    K(\sigma x)=[n^2 M^3-(3n-2)M]/[(n-1)(n-2)]
\]
and the coefficient triangle inequality give \(\|K-M^3\|_d\le12/n\) for \(n\ge6\). Also \(\mu(M^2-M^3)\ge0\), by averaging the Boolean squares \([M(1-\sigma_i x_i)]^2/2\). Consequently
\[
 \mu M^2\ge1-\delta_0,\qquad \delta_0=(2\eta+\lambda)/b+12/n .
\]
Some original row \(i\) of the pair moment matrix satisfies \(n^{-1}\sum_j\sigma_i\sigma_j\mu(x_i x_j)\ge1-\delta_0\). Orienting its entrywise signs by \(\sigma_i\) then makes at most \(\delta_0 n\) mistakes. A random proper triple touches a mistake with probability at most \(3\delta_0\), so this word has \(K\ge1-6\delta_0\).

Try both orientations of every received pair row and the two constant words. If an old name disappeared, extend \(\mu\) with independent fair signs. An absent row has zero correlation with every received name and its two signs there give the two constant candidates (ties use plus). The unobserved coordinates can be filled as in the row argument without changing \(F'\). New names are already prescribed by each candidate. Score every candidate on all received clauses. The best word \(w\) satisfies
\[
 F'(w)\ge a+b-13\eta-6\lambda-72b/n,\qquad
 U-F'(w)\le14\eta+7\lambda+72b/n.                                     \tag{2}
\]
At \(b=0\) any word gives gap at most \(2\eta+\lambda\). An independently derandomized fair assignment always gives \(V'(w)\le m'/8\) when added to the list.

Return \(l=\max(0,\lceil m'(1-U)/8\rceil)\) and \(u=V'(w)\). They bracket the actual optimum \(v\) on every input. For \(\tau=2^{-24}\), (2) is strictly below \(2^{-15}\) for large \(n\). Thus \(u-l\le 2^{-18}m'\). For \(\rho\ge3/4,\ \tau=1/256\), the word part of (2) gives
\[
 8u/m\le 1-\rho+13(e_0+8\tau)+6\lambda(1+\tau)+72\rho/n
               < 3(1-\tau)/4 .
\]
This proves the strict received-word claim. Even in the noiseless model, reversing all labels incident with a minimum-degree site exchanges two planted words at a cost of at most \(12q/n\) single OR replacements. The average site degree is \(3q/n\), and four replacements per incident parity suffice.

## Rational optimization and the two readouts

The executable maximizes a Walsh objective with no constant and coefficient mass at most seven. It maintains rational moment coordinates \(z_T\in[-1,1]\) up to degree \(d\), with \(z_\varnothing=1\). Let \(D\) count the nonconstant coordinates, and let \(A(z)_{IJ}=z_{I\triangle J}\) on degrees up to \(d/2\). Sliding its diagonal and testing rational LDL pivots locates \(s=\max(0,-\lambda_{\min} A)\) in an interval of length \(t=\lambda/128\). At a positive definite input use \(h=0,Q=0\). Otherwise use the upper endpoint \(h\) and a nonpositive direction at the lower endpoint. The corresponding rank-one positive form \(Q\) has trace eight. Dividing all nonconstant coordinates by \(1+h\) gives a feasible \(z'\). The comparison payoff obeys
\[
  F'(z)+Q:A(z)\le F'(z')+15t ,
\]
because scaling costs at most \(7(s+t)\) and the negative direction contributes at most \(-8(s-t)\). The constant and all symmetric-difference coefficients of such a square have absolute value at most eight, by Cauchy–Schwarz for the partial translation \(I\mapsto I\triangle T\).

At round \(j\), ascend the linear payoff with step \(h_j=1/(15\lceil\sqrt j\rceil)\), clip to the coordinate box and round to denominator \(J=\lceil256D\,15S/\lambda\rceil\), where \(S=\lceil128D/\lambda\rceil\). Retain the best feasible score. At every prefix an explicit rigorous upper is the constant of the average square plus the sum of absolute coefficients of the objective plus that average square. The true optimum over feasible functionals is bounded by this number since every square is nonnegative there. Take the minimum of the bounds seen, the coefficient triangle inequality and the row upper one. At \(T=S^2\) the difference from the best feasible score is at most
\[
  15t+T^{-1}\left(2D/h_T+(225D/2)\sum_{j\le T}h_j\right)+5D/(2Jh_T)<\lambda .
\]
Indeed expansion of squared distance in a projected step bounds the linear regret, using diameter squared \(4D\) and gradient squared at most \(225D\). Grid rounding adds at most \(5D/J\) to squared distance per step. Telescoping with decreasing steps gives the displayed terms. Maximizing the averaged linear payoff on the box gives precisely the stated coefficient upper. Exact rational pivots are ratios of minors of polynomial bit length. Grid entries, bisection depth, numbers of operations and accumulated rational bit lengths are polynomial at fixed degree and accuracy. A shorter budget still returns a sound interval. On small inputs finite enumeration can supply both endpoints directly. [Rational moment optimizer and three entry points](../experiments/certified_moment_bounds_for_edited_ordinary_clauses.py)

On numbered inputs recover the old signed clauses, the actual parity row count \(s\) and gate count \(G\). The interval is
\[
 \left[(4G+2l)/s,\ (4G+2u)/s+2(m'+4u/3)/(497s)+2^{-123}\right].
\]
Use its midpoint when its radius is at most \(2^{-22}\). Indeed \(s\ge4240G,\ G\ge2m'+3v\) imply \((m'+4v/3)/s\le1/8480\). If \(u-l\le2^{-18}m'\), the radius is at most \(1/(497\cdot8480)+(1+4/(3\cdot497))/(2^{18}\cdot8480)+2^{-124}<2^{-22}\). With either anonymous microscopic printer recover the same old input up to renaming and gate reordering. Divide both displayed endpoints by \(4a_0\), \(a_0\in\{19,25\}\), and add \(8192\cdot2^{-256}\) to the upper endpoint. This gives radius below \(2^{-26}\) under the same loss condition. All comparisons score the actual word on the edited clauses, independently of the inferred physical mean. [Numbered row comparison](positive-wire-contraction-for-the-unpinned-robust-row-mean.md) · [Anonymous inverse and microscopic interval](reading-the-old-signed-formula-from-unsigned-robust-clauses.md)

The checker enumerates the seven-color identities, uniform balanced corrections, ghost conditional means, Boolean square values, original and edited literal losses, and planted pair-row roundings. A frustrated triangle exercises the upper and feasible sides of the rational relaxation. A broken quartet goes through the actual numbered printer and both scrambled microscopic printers. These finite replays check the implementation and identities. The all-size performance calculation uses the external random-refutation result. A certificate for arbitrary worst-case SAT gap images remains open. [Executable controls](../experiments/check_certified_moment_bounds_for_edited_ordinary_clauses.py)
