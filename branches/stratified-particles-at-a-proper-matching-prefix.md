# Switch-stratified particles at a proper matching prefix

Keeping polynomially many exact early samples in each switch sector can still miss the old assignments accepted at a later matching prefix. The following connected satisfiable family uses the unchanged six-copy guard construction, with 24 physical outputs per path edge. For every original fixed strength and every legal order, its later target gives a verifiable old-word event \(E\) probability greater than \(1-2^{-64m}\). Here \(m=1536g\) is the padded old clause count. If an output retains the designated \(g\) exposed bits of any one of \(N\) early ancestors, then
\[
           Q(E)\le N2^{-54g}.
\]
Each ancestor may be an exact full microscopic draw conditional on its chosen switch. Resampling, cloning, choice of new variables and exact tail completion are unrestricted. With up to \(g/8\) arbitrary changes to those \(g\) bits, and even free changes to every other variable, \(Q(E)\le N2^{-43g}\). Consequently the full reverse second moment is at least \((1-2^{-64m})^2 2^{43g}/N\) in the edited case. The two cuts match fractions \(5/312\) and \(3/4\) of the same path. [Original proper-prefix construction and posterior estimate](the-first-physical-parity-at-a-proper-matching-prefix.md)

## The connected old clauses

Take \(8\mid g,\ g\ge8\), with indices modulo \(g\). On four disjoint banks \(x_i,v_i,z_i,w_i\), list these \(s=6g\) proper triples in order.

1. For all \(i\), print \((x_i,v_i,v_{i+1})\).
2. For all \(i\), print \((x_i,v_{i+1},v_{i+2})\).
3. For each \(i\), print all four \((\neg x_i,\ \pm z_i,\ \pm w_i)\).

The first block joins the \(v_i\) in a cycle. The remaining variables touch that component, and each old variable occurs at most six times. Every triple is distinct. The last four clauses at \(i\) fail exactly once if \(x_i=1\), for every choice of \(z_i,w_i\). All four pass if \(x_i=0\). Setting \(x=0,\ v=1\) therefore satisfies the entire source. Any original word of loss \(<s/16=3g/8\) necessarily has more than \(5g/8\) zero \(x\)-bits.

Use the original three-quarter padding with this source. It repeats the entire source 191 times on the same variables and adds \(65s\) old triples on a fresh path, joined through the first source variable \(x_0\). This yields \(m=256s=1536g\) old clauses. The guard adds \(r=m/32=48g\) calibrations \((y,y,y)\) and replaces each old triple \((a,b,c)\) by \((\neg y,a,h),(\neg h,b,c)\) with its own helper. Its \(t=3120g\) triples emit \(K=42t\) successive edge parities. The disjoint formula round is present on *every* edge at both cuts. The consecutive equality matching is imposed within the first \(50g=r+2g\) entire guard triples early and the first \(2340g=r+2(191s)\) late. [Literal guard and padding printer](../experiments/first_parity_at_an_interior_matching_prefix.py)

## What an early particle sees

The early prefix fixes the switch, the \(x_i,v_i\) and the helpers of the first \(g\) old clauses. For a variable that also appears in the tail there is exactly one crossing equation, joining its last matched occurrence to its first unmatched one. Reading that actual tail gives precisely the signed literals \(-y,\ +x_i,\ +v_i\). No early helper reappears. In chart \(b\) with odd-over-even odds \(0<q_b\le 2^{-89}\), the reference weight of a decoded prefix with \(V\) failed matched triples is a common factor times
\[
        q_b^{18(50g)+24V+B},\qquad
        B=y+\sum_i(1-x_i)+\sum_i(1-v_i).
\]
This follows by summing the disjoint tail tables and unused sites. In particular the first occurrence in the second old block fixes one actual check-side tail parity at \(1-x_i\). [Contraction of the complete unmatched formula round](the-first-physical-parity-at-a-proper-matching-prefix.md#sum-of-all-unprocessed-formula-tables)

Fix all other decoded early coordinates. On *complete* admissible parity words, pair the \(x_i=0\) and \(x_i=1\) fibers by toggling the following sites. In its matched guard \((\neg y,x_i,h_i)\), complement all six copies of every subset label containing the \(x_i\) position. There are four such labels and hence 24 toggles. Complement the forced tail check parity too. Every other tail bit stays fixed, including its unused and unmatched copies. The matched word now decodes to the changed assignment. Only the crossing equation has a changed tail endpoint, and its prefix endpoint changes with it. This is a bijection under either switch. It saves exactly \(1+24(V_0-V_1)\) odd parities in the direction zero to one, with \(V_0-V_1\in\{0,1\}\). At \(y=0\) the two prefix losses are equal.

The unnormalized canonical physical weight at a complete parity word \(z\) is \(C_b q_b^{|z|}D_b(z)\) in chart \(b\). At Hamming distance \(a'\) the logarithms of the two \(D_b\)'s differ by less than \(a'/500\), uniformly in the full exterior, with the original parents, work variables, selectors and colors summed. Applying this bound at exactly 25 toggles and then adding the paired masses gives conditional odds
\[
 \frac{\Pr(x_i=0)}{\Pr(x_i=1)}
 \ \le\ e^{25/500} q_+ <2^{-88},\qquad q_+=\max_b q_b .
 \tag{1}
\]
This holds under any previous pins of the other early logical bits and either switch. Each canonical chart satisfies the inequality separately. Its ratio bound survives their positive sum. There is no factor exponential in the length of the unprocessed tail. [Local canonical physical comparison](a-finite-copy-penalty-erases-the-first-path-readout.md#local-physical-comparison-at-every-original-strength)

The same map for \(v_i\) changes two matched guards and one positive crossing, a total of 49 sites. Taking \(v_i\) from zero to one also weakly decreases the matched loss, so its false-value odds are at most \(e^{49/500}q_+<2^{-88}\). This comparison will give a constructive control below.

## The later native test

At the three-quarter cut all 191 source repetitions are matched. Their singleton coordinates decode the same original word. Let \(E\) require switch one and original loss strictly less than \(s/16\). Evaluating the printed \(6g\) clauses tests \(E\). The fresh padding path may be satisfied by setting its fresh path vertices to one. On a gap-NO source this native test has no passing word.

For completeness the late target bound also follows directly on this family. A coherent correct switch and the satisfying old word admit helpers with no failed matched clause. The two crossing literals at this cut are \(-y,+x_0\), so the witness pays at most two forced odd parities. Switch zero loses all \(48g\) calibrators. With switch one a failing native verifier costs at least \(191(3g/8)>48g\) matched guard violations for every helper choice. There are at most \(2^{1150g+1}\) decoded prefixes from \(1146g\) helpers, \(4g\) old variables and the switch. The common unmatched-table factor cancels in each chart. Applying the published physical envelope \(F<2^{K/200}\) once gives
\[
        P(E^c)\le 2^{K/200+1150g+1-89(24\cdot48g-2)}<2^{-64m}.
\]
All probabilities here refer to a *proper* matching prefix, with the remaining quarter of its match edges unapplied. [Physical envelope for complete syndromes](sat-from-affine-observations-on-the-physical-xor-path.md#physical-weights-of-complete-syndromes)

Write \(Z\) for the number of zeros in an early ancestor's \(x\)-bank. Exposing the bits one by one using (1) stochastically dominates \(Z\) from above by \({\rm Bin}(g,p)\), with \(p=e^{1/20}q_+/(1+e^{1/20}q_+)<2^{-88}\). A final successful output within \(\ell\) edits of one ancestor needs \(Z>5g/8-\ell\). For \(N\) ancestors its probability is at most
\[
   N\Pr[{\rm Bin}(g,p)>5g/8-\ell].
\]
In particular \(2^g p^{5g/8}\le2^{-54g}\) for an unedited ancestor and \(2^g p^{g/2}\le2^{-43g}\) for \(\ell\le g/8\). The same bound with \({\mathbb E}N\) applies to conditionally fresh draws requested adaptively, since the choice to request draw \(j\) precedes its outcome. For a fixed population the union bound only needs the specified ancestor marginals, even when the particles are dependent. The uniformity of (1) also permits each fresh draw to fix arbitrary early helpers and \(v_i\), and to prescribe at most \(j\) individual \(x_i\) values before drawing. The other \(g-j\) sites still obey (1), so \(j+\ell\le g/8\) gives the same \(N2^{-43g}\) bound. The choices of pins or switch may use previous particles, provided the newly requested law is exact given that history. Cauchy–Schwarz on \(E\) yields the full moment claimed above, including arbitrary microscopic completions. A bounded stepwise cost given a fresh draw from the *next* prefix is compatible with this obstruction to recycling earlier draws. [Single-block acceptance from exact prefix draws](adding-the-fixed-matching-in-printed-clause-order.md)

## Rewriting and recombining old values

For any fixed \(\ell/g<5/8-p\) bounded away from \(5/8-p\), the binomial upper tail still decays exponentially. When the other old banks can be set freely, set \(v=1\) and turn enough \(x_i\)'s to zero that at most \(3g/8-1\) ones remain. At most \(5g/8+1\) edits to \(x\) suffice from every ancestor. With all changes to exposed old bits counted, start with an ordinary early particle and first set its zero \(v_i\)'s to one. Their number is dominated by a binomial with parameter \(e^{49/500}q_+/(1+e^{49/500}q_+)\). This gives native passage with high probability for any total edit fraction exceeding \(5/8\) plus that parameter by a fixed amount.

There is also an algorithm that retains individual observed values but combines different ancestors. At switch zero the prefix loss never changes with \(x_i\), so the same 25-toggle comparison gives odds of \(x_i=0\) at least \(e^{-1/20}q_-\), \(q_-=\min_b q_b>0\). Its probability is at least \(\gamma=e^{-1/20}q_-/(1+e^{-1/20}q_-)\). Each \(v_i=1\) has probability greater than \(1/2\). From \(N\) independent switch-zero particles, the probability of missing one of the \(2g\) prescribed values is at most \(2g(1-\gamma)^N\). Take each \(x_i=0\) and each \(v_i=1\) from any particle that supplied it. The resulting old word passes all \(6g\) original clauses, with arbitrary \(z,w\). Thus \(O_{a,J,K}(\log(g/\delta))\) independent particles suffice for a perfect witness on this family with failure at most \(\delta\). A proposal constrained to retain one ancestor's assignment cannot use this operation. This witness guarantee does not estimate the weights of the other passing words.

## An order with certain native passage at the same cut

Move the four forcing rows of each of the first \(g/4\) groups to the very start of the old list, retaining the relative order of all other rows. Apply the same 191 repeats, padding and guard printer. The complete old clause multiset and the two matching fractions are identical. This time the first \(g\) matched old rows expose only \(x_i,z_i,w_i\) for \(0\le i<g/4\). No \(v_i\) has been exposed.

Take any early switch-one ancestor. Preserve all its decoded old values, its switch and all its early helpers. Set each fresh \(x_i=0\), every \(v_i=1\), and assign the remaining \(z,w\) arbitrarily. The resulting source loss is exactly the number of exposed \(x_i=1\), at most \(g/4<3g/8\). Set the new padding path vertices to one. For every later helper set it to one precisely when the switch is on and its old first literal is false. Encoding the resulting assignment gives a word satisfying all the hard formula tables and matching pairs. Its entire earlier matched parity prefix agrees with the ancestor, because that prefix depends only on the preserved decoded values.

Hence a single switch-one particle yields \(E\) with probability one in this order, including when the earlier matched parity word must be retained exactly. The construction gives a verifiable native extension. An approximation to the relative probabilities of all such extensions is a separate requirement for full-law sampling. [Executable ordering and extension](../experiments/stratified_particles_at_a_matching_prefix.py)

## Reproduction

Run `python3 -B experiments/check_stratified_prefix_particles.py`. The checker evaluates the native source, both signed cut inventories, the actual 25- and 49-site involutions on words with randomly filled tail tables, exact switch-conditioned reference masses, edit radii and a recombined witness. An independent native color transfer sums the complete early histogram of \(Z\) on \(g=8\) at both switches and both selector values, with directed rounding. It uses the 24-copy, pinned-parent grouped control with 1,048,320 path parities and 95,292,288,360,001 private letters. It interleaves the two actual forced tail rails with their matched cell, then closes the still-unmatched tables, the switch crossing and the parent/reward/probe ring. The 72 mass enclosures include every zero count in each physical and closed chart. In selector-then-switch order, the four physical floors of the base-two log probability of at least four zeros are \(-382,-386,-378,-382\). Summing the free selector in each switch stratum gives floors \(-378,-382\). All native colors remain in these sums. The preceding theorem covers free path parents and every original legal ordering. [Source, two cuts, recombiner and literal histogram](../experiments/stratified_particles_at_a_matching_prefix.py) · [Executable controls](../experiments/check_stratified_prefix_particles.py)
