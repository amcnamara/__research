# From a uniform satisfying superposition to a physical Gibbs superposition

On the [original fixed-activity graph](fixed-activity-apex-paths.md) there are heralded quantum conversions in both directions between
\[
 |G\rangle=|G|^{-1/2}\sum_{b\in G}|b\rangle,\qquad
 |\pi\rangle=\sum_z\sqrt{\pi(z)}\,|z\rangle .
\]
Here \(G\) is the set of satisfying logical words with the apex orientation fixed and \(\pi\) is the full physical law at cut activity two. All target amplitudes are real and nonnegative. Each trial consumes one copy of its input state. With ideal rotations, success produces the exact output and the expected number of copies is at most \(325/256\) on every input. Independent copies suffice, with no controlled call to their preparation circuit or its inverse. At inverse-polynomial precision the conversion circuits have polynomial size. A classical sample or a purification with arbitrary unknown phases supplies a different resource.

## Erasing the two possible histories

Write \(S=|G|\), let \(b_0\) be the known dummy, and use the projected weights \(w(b)=f(b)U^{-\ell(b)}\) with \(4\le f\le5\), \(G=\{\ell=0\}\), \(U\ge64\,2^n\) and \(Z=\sum_b w(b)\). All these pointwise quantities are efficiently computable without \(S\) or \(Z\). The [classical conversion](ground-words-to-apex-gibbs.md) supplies the proposal probabilities. Preserving relative phases requires a further erasure step.

Start with one copy of \(|G\rangle\). Prepare a channel qubit with amplitudes \(\sqrt{64/65},\sqrt{1/65}\). Herald the joint predicate “first channel or word equals \(b_0\)”. On the second channel the retained word register holds exactly the known dummy. XOR \(b_0\) into it and apply Hadamards, giving a uniform superposition of all \(n\)-bit words on that channel. For the next success flag use a controlled rotation with squared success amplitude \(f/5\) on the first channel. On the second use zero for \(\ell=0\) and \(64\,2^n U^{-\ell}f/5\) for \(\ell>0\). Retain success jointly across the two channels. Reversibly uncompute the rotation data.

Each \(b\) now has just one accepted history. The joint amplitude accumulated from the original unnormalized successful branch is
\[
                     \sqrt{64/(325S)}\,\sqrt{w(b)}.
\]
The remaining channel bit equals \([\ell(b)>0]\). XOR this predicate into it and uncompute its workspace. This leaves all pairs of logical words coherent, including one satisfying and one defective word. Measuring which channel was used would dephase these pairs. The total success probability across both heralds is \(64Z/(325S)\ge256/325\).

Given the logical word, the probe and separate paths have independent conditional laws. Compute the conditional suffix weights of each path with its endpoints fixed, apply the successive rotations for its prefix bits, and erase the arithmetic registers. The two probe probabilities use its known endpoints. This controlled unitary sends zero interior registers to the positive-amplitude conditional states. A fair orientation qubit and reversible color flips restore the free apex orientation. Multiplying the logical and conditional amplitudes gives \(|\pi\rangle\), including every physical spin. [Conditional-rotation construction of Grover and Rudolph](https://arxiv.org/abs/quant-ph/0208112)

In reverse, undo the orientation and these explicit conditional preparations. Herald \(\ell=0\) with flattening rotation of squared success amplitude \(4/f\). Each retained word then has amplitude \(2/\sqrt Z\), and the probability of success is \(4S/Z\ge256/325\), since \(Z\le5(S+1/64)\). This uses the promised positive amplitudes of the physical input. A phase depending on a path interior can prevent its register from returning to zero.

## Approximation and scope

All pointwise weights have polynomial bit length on the printed graph. Square roots and rotations can be synthesized to precision \(\delta\) in polynomial time in the input length and \(\log(1/\delta)\). Choose individual errors so the whole trial including its success flag has the desired trace-distance error. If its output-with-flag differs from the ideal by at most \(\eta\), its success probability is at least \(p-\eta\), where \(p\ge256/325\) is the ideal probability. Erase all data on failure. For unnormalized successful blocks \(A,B\) of traces \(p,q\), the flagged distance bounds \((\|A-B\|_1+|p-q|)/2\). Hence the successful output has trace distance at most \(\eta/p\). Input-copy and circuit errors add by contraction and the triangle inequality. Independent trials have geometric tails, so logarithmically many suffice for inverse-polynomial failure probability.

The known dummy gives the coherent full-law preparation on a promised NO input, and the guard-zero conditional preparation on all inputs by restricting the raw register to that guard. On YES, constructing the uniform logical state requires access to the marked satisfying words. The [spectral obstruction](fixed-activity-probe-barrier.md#slow-escape-from-an-explicit-start) still applies to exact unique ground states of the specified local Hamiltonians. These circuits sum and redraw entire paths after selecting the old word.

## Routed instances with polynomial odds

The [repeated-test routing construction](counting-routed-faults.md#a-parsimonious-construction-and-its-exact-sampler) also admits this conversion. Here \(x\) is a raw input, its membership in the perfect set \(G\) is tested on the original predicates, and the full planar word \(z\) can contain faulty disks even for \(x\in G\). Use the same two coherent channels on raw inputs. After enforcing \(x\notin G\) on the second channel, their squared amplitudes are \(64g(x)/(65S)\), with \(g=1\) on perfect inputs and \(2^{-d}/64\) otherwise. Erase the channel using \([x\notin G]\).

Prepare each disk flag independently with bad-to-good odds \(M/A^2\). Give a bad disk a uniform superposition of its \(M\) codes and a good disk the all-zero unused code. For \(s\) designated disks the squared amplitude of each particular flag/code record is \(A^{-2s}(1+M/A^2)^{-P}\), where \(P\) is the disk count. Reversibly decode in routing order. Herald validity and attenuate by the nonnegative square root of \(U^{-\ell}A^{2s}f_t/(5g(x))\). The repeated-test bound makes this at most one. Every complete planar word has exactly one accepted record. To erase the record, read its raw input from the word, evaluate every disk's printed rows to recover each bad flag, and read the bad disks' private and outgoing bits with their prescribed zero padding to recover the codes. These operations are polynomial. XOR the recovered data into the proposal registers and uncompute the temporary decoding data. The surviving amplitudes are proportional to \(\sqrt{U^{-\ell}f_t}\) with no remaining fault record. Fill all paths as above.

In reverse, undo the path preparation, require all rows to pass and attenuate by \(\sqrt{4/f_t}\). Every retained raw input has exactly one planar extension. Recompute that extension from its raw bits to erase the interior of the circuit's zero-loss planarization. Both conversions have the same success probabilities as their classical trials, giving fewer than 1.3 expected ideal copies in each direction. This claim uses the supplied constructive routing, the repeated predicates and their unique extensions. The gap-PCP decision variant alone does not provide this count-preserving statement.

The finite checks compare the squares of all surviving density-matrix entries, including entries between channels and between different fault records, against the canonical target. They also check inverse conditional preparation by explicit summation of the path interiors. [Executable controls](../experiments/coherent_apex_sampling.py)
