# Orbit states for affine syndrome error windows

On the [signed parity reduction](switching-expander-covers-for-sat.md), suppose an input-dependent affine window \(W_e\) specifies the allowed syndrome positions for derivative errors on row \(b_e\), of target bit \(v_e\). Let \(S\) be the span of the rows in site-coordinate space and \(r=\dim S\). An arbitrary Boolean phase meeting the demands off the windows has a finite-group description and a short certificate of inconsistency. More generally, even if many orbits are inconsistent, a **coherent orbit label** can generate a word below the native rejection threshold. This gives a state-preparation target independent of a polynomial-degree representation of the phase.

The derivative error at \(s\) always equals that at \(s+b_e\). Replace each allowed window by \(W_e\cap(W_e+b_e)\). This leaves the feasible phases unchanged and shrinks or preserves its density. For an affine window this intersection is either the window or empty. All following windows are invariant under their own row translation. Write \(p=\mathbb E_e|W_e|/|S|\) and \(e_0=1/2-8\alpha>0\). The signed source has preferred error at least \(e_0\) for every NO word. A strictly smaller error decodes below the original raw threshold.

## Affine permutations and parity

Write the complement of each window as the union of controls \(l(s)=1\), one per failed defining affine equation. For an empty window use the constant-one control; for a full window use none. Each control has \(l(s+b_e)=l(s)\). On \(S\times\mathbb F_2\) install the permutation
\[
       (s,t)\longmapsto (s+l(s)b_e,\ t+l(s)v_e).
\]
It is an affine involution, representable by a binary \((r+2)\)-square matrix with a homogeneous coordinate. Generate the group \(G\) of these permutations. The transformation \((s,t)\mapsto(s,t+1)\) commutes with every generator. The two orbits \(O(s,0)\) and \(O(s,1)\) are therefore disjoint or identical. Call \(s\) bad in the identical case and put \(\tau=\Pr_{s\in S}[s\text{ bad}]\).

An exact phase exists iff \(\tau=0\). On each good component of base syndromes its two orbits contain one lift of each point apiece. Choosing one orbit gives a sign labeling consistent on every demanded edge. A bad orbit has a path changing the extra bit over an unchanged syndrome, incompatible with any label. This also proves **exact consistency belongs to coNP**. If inconsistent, guess \(s\) and a straight-line program in the generators producing a matrix mapping \((s,0)\) to \((s,1)\). Matrix multiplication and the endpoint check are polynomial. The Babai–Szemerédi reachability lemma guarantees a program of length \(O(\log^2 |G|)\); here \(\log_2|G|\le(r+2)^2\). Thus a deterministic useful-density window constructor that gave exact consistency on every SAT YES and hence inconsistency on every NO would imply NP=coNP. The mask construction itself is an open requirement. [Babai and Szemerédi, FOCS 1984](https://doi.org/10.1109/SFCS.1984.715919) · [Reachability theorem statement](https://people.cs.uchicago.edu/~laci/papers/hbk94.pdf)

## Recovering a word with inconsistent orbits present

For each good \(s\), define the unit vector
\[
       h_s=(|O(s,0)\rangle-|O(s,1)\rangle)/\sqrt2,
\]
where a ket is the uniform **pure** state of its orbit in the computational basis. On bad \(s\) put \(h_s=0\), as also follows from the formula. Whenever \(s\notin W_e\) the generator connecting the two base points implies \(h_{s+b_e}=(-1)^{v_e}h_s\). This uses a common choice of phases for the orbit kets.

Prepare \(s\) uniformly and coherently on \(S\), and the extra bit in \(|+\rangle\). Compute the orbit ket controlled by the two input registers, cleaning its workspace. Measuring the extra bit in the minus state succeeds with probability \((1-\tau)/2\). The resulting normalized state is proportional to \(\sum_s |s\rangle h_s\). Fourier measurement on the syndrome site coordinates outputs a native word \(x\). Its mean preferred error is
\[
  \mathbb E_{x,e}{\bf1}_{b_e\cdot x\ne v_e}
   =\frac{\mathbb E_{s,e}\|h_s-(-1)^{v_e}h_{s+b_e}\|^2}
           {4(1-\tau)}\ \le\ \frac p{1-\tau}.
\]
This identity follows by expanding the character expectation as a translation matrix element, with squared norms \(\mathbb E_s\|h_s\|^2=1-\tau\). Outside the windows the difference vanishes, and on the windows its squared norm is at most four. In particular every genuine NO has \(p\ge e_0(1-\tau)\), including \(\tau=1\).

Suppose on every YES a uniform procedure supplies these windows and coherently prepares their orbit kets with \(1-\tau\ge1/\operatorname{poly}(n)\) and \(p/(1-\tau)\le e_0-\delta\) at inverse-polynomial \(\delta>0\). Averaging proves a single trial gives a verified below-threshold word with probability at least \((1-\tau)\delta/(2e_0)\). Inverse-polynomial circuit error smaller than this probability by a constant factor is sufficient. Verification is on the original word, so the preparation guarantee is needed only on YES if the circuit and its timeout are uniform. This would put SAT in BQP and give P=NP under the external premise P=BQP. A reversible computation of a canonical orbit identifier works in place of the orbit ket since it provides the same equality and orthogonality relations. Producing group elements classically at random does not supply coherent canonical identifiers. A short phase description on every syndrome is no longer part of this sufficient condition.

## Statistical difference of classical orbit samples

There is a classical complexity consequence for a constructor giving an inverse-polynomial separation in the *fraction* of good orbits as seen by a uniform base point. Sample uniform \(s\) and output \((s,g(s,t))\) for a uniformly random group element \(g\), with secret input bit \(t\). Conditional on \(s\), this channel discloses the bit perfectly when the two orbits are disjoint and gives identical output laws otherwise. Its total variation distance is exactly \(1-\tau\). Babai's random generation theorem for finite black-box groups supplies arbitrarily close group-element samples with probability and time parameters polynomial in the matrix encoding length and requested precision bits. Randomized preprocessing can be run within the sampler with failure counted in its variation error. [Babai, STOC 1991](https://people.cs.uchicago.edu/~laci/papers/markov91/markov2.pdf)

Even an inverse-polynomial separation at a known threshold can be amplified to the standard statistical-difference promise. Take \(n'\) independent public syndromes and a prime field of size greater than \(n'\). Share one secret bit as the constant term of a uniformly random polynomial of degree at most \(k-1\), evaluating at \(n'\) distinct nonzero points. For the binary encoding of each share, send every bit through a fresh orbit sample at that share's **same** public syndrome. A good syndrome reveals the entire share in the information-theoretic sense of disjoint supports. A bad syndrome reveals nothing, even jointly across the share's bits. Conditional on any set of fewer than \(k\) revealed shares the two secret-bit output laws are identical, by interpolation and uniform lower-degree coefficients with fixed constant; at \(k\) or more shares their supports are disjoint. The extra randomization within orbit supports depends only on the revealed share values and the syndromes. Thus total variation of the two ideal output laws is exactly
\[
                     \Pr[\operatorname{Bin}(n',1-\tau)\ge k].
\]
Choose \(k/n'\) between the two proposed good fractions and \(n'\) polynomially large compared to the reciprocal squared gap. Chernoff concentration gives distances above \(5/6\) on one side and below \(1/6\) on the other. Each individual group or field sample may be approximated to total variation \(o(1/(n'\log n'))\); the entire sampler stays within the slack. All arithmetic and sampler circuits have polynomial size. A reduction providing the stated gap therefore puts its promise in **statistical zero knowledge** by the statistical-difference completeness theorem. [Sahai and Vadhan, JACM 2003](https://people.seas.harvard.edu/~salil/research/complete-abs.html)

For example, if \(p\) is known on every output and a YES constructor guarantees \(1-\tau\ge p/e_0+\delta'\), while NO gives \(1-\tau\le p/e_0\), this consequence applies with inverse-polynomial \(\delta'\). It permits some bad orbits on YES. It does not establish a BQP algorithm for comparing general orbit samples. The [common-quotient solver](affine-error-windows-for-syndrome-phases.md) is one parameter range with direct deterministic word recovery. The [native antipodal obstruction](propagating-antipodal-syndrome-errors.md) concerns a particular choice of windows.

[Exact group, readout and share controls](../experiments/orbit_states_for_syndrome_error_windows.py)
