# Switch passage when the physical witness counter changes its reference index

On a connected proper 3-CNF with a unique all-one witness, changing the reference count from \(1\) through \(2^n\) leaves an exponential barrier for the full seven-window physical comparator. Let the index be uniform, give each index its own normalized native Gibbs law, and let a switch crossing edit at most \(r=\lfloor n/8\rfloor\) original bits. The supremum of the stationary one-direction crossing probabilities is
\[
 \left(\frac43+o(1)\right)\frac{p_n}{n+1},\qquad
 p_n=2^{-n}\sum_{d=0}^r\binom nd.
\]
The formula uses the registered strengths. At the comparator's fixed controlled precision the same order holds. It allows arbitrary changes to the index, helper variables and colors. From either switch sector at the balanced index, initialized with its conditional physical law, the optimal order of the mean number of steps to the opposite sector is \(1/p_n\). An update attaining this order takes expected polynomial time per step on the explicit physical inputs. Each step uses at most one fresh full draw at its proposed index. [Seven-window compiler and reference switch](near-uniform-sat-witnesses-on-a-common-physical-template.md) · [Reference-index kernel and logical witness generator](../experiments/tempering_the_balanced_reference_index.py)

## Reports of the actual compiler

For any word \(w\) on \(n\ge3\) bits print seven clauses on each consecutive ordinary triple. They forbid all corners except the restriction of \(w\). The \(7(n-2)\) clauses have distinct signed rows, maximum variable occurrence 21 and connected incidence graph. Their unique witness is \(w\). The reference switch is the **ordinary input bit** \(B\) in the counter. The guarded cut used later by the compiler has its own switch and anchor.

At index \(j\), a maximizing switch-one report has \(x=w\). A maximizing switch-zero report has arbitrary \(x_1,\ldots,x_j\) and \(x_{j+1}=\cdots=x_n=0\). The extra comparator helper for any ternary row is the OR of its first two literals, in both sectors. The seven-window lift, its pads, disabled slots, guard helpers and unused cycles give every satisfying comparator word the same number of maximizing orientations. Both selector majorities are included in the positive physical mass. Write \(G_j\) for the event of a maximizing orientation and \(\pi_j\) for the full normalized native law. With \(m\) program rows, \(\delta=e^{-16m}\), and a common \(\Lambda=1+o(1)\) at the registered strengths, every set \(D\) of distinct maximizing reports satisfies
\[
 \pi_j(G_j^c)\le\delta,\qquad
 \Lambda^{-1}\frac{|D|}{1+2^j}
 \le \pi_j(G_j,\ (B,x)\in D)
 \le \Lambda\frac{|D|}{1+2^j}.                                      \tag{1}
\]
Indeed, maximal orientation weights have ratio at most \(e^{\epsilon_m}\), and the total nonmaximal weight is at most \(\delta\) times any one maximal weight. Take \(\Lambda=e^{\epsilon_m}(1+\delta)\). For the precision-controlled printer at fixed tolerance at most \(1/4\), one can take \(\Lambda\le2\). The template sizes agree for all indices, and \(m\ge n\). The decoded bits in (1) can use the ordinary absolute readouts. The relative readouts agree at every maximum. [Maximal weights and the native leakage](which-native-witness-the-common-physical-template-returns.md#the-remaining-mass-at-the-registered-strengths) · [Exact balancing of all named lifts](near-uniform-sat-witnesses-on-a-common-physical-template.md#seven-window-clauses-per-enabled-raw-corner)

Give a full state \((j,z)\) mass \(\Pi(j,z)=\pi_j(z)/(n+1)\). Extra persistent memory may have any stationary conditional distribution at \((j,z)\). In a stationary step the flux \(F\) from \(B=0\) to \(B=1\) equals the reverse flux, including for nonreversible chains. Define
\[
 A=\Pi(G_j,B=0,d(x,w)\le r),\qquad D=\Pi(G_j,B=1).
\]
If both ends of a crossing are maximizing, its switch-zero end belongs to the event of mass \(A\), and its switch-one end to the event of mass \(D\). Each marginal assigns at most \(\delta\) to an exceptional endpoint. Conversely, all these good ends on opposite sides are at distance at most \(r\), since the switch-one ends share \(w\). Couple their normalized conditional laws independently, with total mass \(\min(A,D)\) in each direction. Give every unused part of the measure a holding transition. This is a reversible kernel. Consequently
\[
                        \min(A,D)\le\sup F\le\min(A,D)+2\delta .       \tag{2}
\]
The supremum here grants unrestricted computation. A separate transition below attains the order using ordinary indexed draws.

## The Hamming ball across the prefix references

For \(w=1^n\) define \(p_j=2^{-j}\sum_{h\ge n-r}\binom jh\). A switch-zero reference word is close precisely when at least \(n-r\) of its \(j\) free bits are one. More generally the count for any \(w\) is \(\sum_{d\le r-|w_{j+1:n}|}\binom jd\), where \(|w_{j+1:n}|\) counts its ones in the forced suffix. Applying (1) gives
\[
 A\ \in\ [\Lambda^{-1},\Lambda]\frac1{n+1}
           \sum_{j=0}^n\frac{2^j}{2^j+1}p_j,\qquad
 D\ \in\ [\Lambda^{-1},\Lambda]\frac1{n+1}
           \sum_{j=0}^n\frac{1}{2^j+1}.                               \tag{3}
\]
In particular \(D\sim c_0/(n+1)\) at registered strengths, where
\(c_0=\sum_{j\ge0}(1+2^j)^{-1}=1.26449978\ldots\).

For \(h\ge n-r\), the mass of its \(j-1\) bin divided by its \(j\) bin is \(2(j-h)/j\le 2r/n\), interpreting a missing bin as zero. Thus \(p_{j-1}\le(2r/n)p_j\). The sum in the first part of (3) lies between \(p_n/2\) and \(p_n/(1-2r/n)\) when \(r<n/2\). This uses the actual prefix support and the normalized weights at every index. For fixed \(0<\alpha<1/2\) and \(r=\lfloor\alpha n\rfloor\), its ratio to \(p_n\) tends to \(1/(1-2\alpha)\). Indeed, conditional on having at least \(n-r\) ones among \(n\) fair bits, the excess number of ones is tight: successive bin ratios are at most \(r/(n-r+1)\). For fixed \(t\), successively deleting \(t\) trials multiplies each bin by \(\prod_{i=0}^{t-1}2(n-h-i)/(n-i)\), with value zero for \(n-h<t\). Its conditional mean tends to \((2\alpha)^t\). The bound \((2r/n)^t\) permits summation over \(t\), and \(2^{n-t}/(1+2^{n-t})\) tends to one at fixed \(t\). At \(\alpha=1/8\) this gives the factor \(4/3\). Since \(\delta=o(2^{-n}/n)\), equation (2) proves the stated flux. Dividing by the smaller stationary sector mass gives optimal conductance \((4/(3c_0)+o(1))p_n\).

At \(w=0^n,\ r=0\), every index has one maximizing zero-reference report with the original word \(0^n\) and one maximizing witness report with that same original word. Now \(A/D\to1\), and (2) gives optimal conductance \(1-o(1)\). At the balanced index \(j=0\) each individual sector already has mass at least \(1/(2\Lambda)\) conditional on that index.

## Passage from the balanced index and retained-word cost

Start with \(\Pi\) conditioned on \(j=0\) and either specified sector, including its stationary auxiliary data. Its density relative to \(\Pi\) is at most \(2\Lambda(n+1)\). This domination persists under each invariant update. A union bound on the appropriate directed flux gives
\[
 \Pr(\tau_{\rm other}\le T)
 \le 2\Lambda(n+1)T\left[2\delta+
              \frac{\Lambda\,p_n}{(n+1)(1-2r/n)}\right],\quad r<n/2. \tag{4}
\]
It holds for time-dependent invariant kernels obeying the same crossing restriction. For the all-one source at \(r=\lfloor n/8\rfloor\), \(p_n=2^{-n(1-H_2(1/8))}\Theta(n^{-1/2})\). Taking \(T\) to be a sufficiently small constant times \(1/p_n\) gives the mean hitting-time lower bound. If a proposal selects any visited switch value from \(R\) runs started in the reference sector, including at other indices, its chance of returning one is at most \(R\) times (4). The balanced target assigns at least \(1/(2\Lambda)\) to one. Cauchy–Schwarz on that event gives full reverse moment \(\Omega(1/(RTp_n))\) after arbitrary microscopic completion retaining the value. These conclusions concern the stated conditional start.

For an attaining update propose the current index or its image under the transposition \(0\leftrightarrow n\), with equal probabilities. Draw a new full state from the actual \(\pi_{j'}\). Accept if the switch agrees or the proposed original word is within \(r\) edits of the current word. A rejection holds both index and full state. The off-diagonal flow contains the product \(\pi_j(z)\pi_{j'}(y)\), a symmetric index coefficient and a symmetric acceptance predicate. The kernel therefore preserves the full stationary law. It has flux at least \(p_n/[32(n+1)]\) for \(\Lambda\le2\), from good reference states at \(n\) to good witness states at zero.

From either endpoint index and any state with \(B=0\), choose index zero and draw a good reference, then index \(n\) and a good near reference, then zero and a good witness. This crosses within three steps with probability at least \(p_n/512\) by (1). From \(B=1\), choosing zero and a good witness, then \(n\) and a good near reference, already suffices. As long as the walk starts on the endpoints it stays on them. Iterating the three-step bound proves expected time \(O(1/p_n)\), including from nonmaximal endpoint states. For \(w=0^n\) one can instead fix \(j=0\) and use the same symmetric acceptance rule at radius zero. In two successive draws a good state in the starting sector followed by a good state in the other sector crosses with probability at least \(1/(4\Lambda^2)\) from any initial state at zero. This prices the physical crossing probability and uses two indexed draws.

For increasing \(r\), a polynomial number of steps can yield inverse-polynomial crossing probability from the balanced index on the all-one source precisely when \((n/2-r)_+=O(\sqrt{n\log n})\), in the usual uniform polynomial sense. In the converse use \(p_j\le p_n\) in (3), which loses at most \(n+1\), and the binomial upper tail bound. For sufficiency the bin at \(r\) already has inverse-polynomial mass in that window by Stirling's formula, or use the middle bin when \(r\ge n/2\). The same endpoint transposition attains it.

## Powered counter and computational cost

In the coarse comparator let \(c\) be the number of copied formulas and \(N=cn\) the number of constrained original bits. The printed source appends **four free bits after those copies** on the switch-one side. On the switch-zero side exactly the first \(j\) of the \(N+4\) bits are free. The unused helper names multiply both report counts by the same power of two. Thus the arm counts per index are \(16\) and \(2^j\), and the balanced index is \(4\). For \(j\le N\), an allowed good reference-to-witness crossing on the all-one source needs at least \(N-r\) ones among the first \(j\) bits. For the four further indices its reference probability is at most \(p_N\). With \(r=\lfloor N/8\rfloor\) the stationary flux upper bound is \(O(p_N/(N+5))+2\delta\). The same order holds if the radius counts all \(N+4\) bits and is \(\lfloor(N+4)/8\rfloor\), using that radius in \(p_N\). For the lower bound transpose \(4\) and \(N+4\). Choose the last four bits all zero at the witness and at the near reference, paying at most a fixed factor 16 at each end. The three-step argument and balanced-start bound then apply with constants independent of \(c,n\). On the all-zero source both arms at \(4\) have an all-zero report of mass at least \(1/(32\Lambda)\). [Literal powered counter and common padding](counting-sat-witnesses-from-constant-gap-physical-bits.md)

The kernel takes one normalized indexed sample and a Hamming comparison per step. To generate that sample, recover the unique source word by reading the missing forbidden corner at each scope and verifying consistency on overlaps. This works on reordered signed rows. Exact uniform **logical** witnesses at every index now have a direct generator. Choose one of \(2^j+2^f\) reports uniformly, with \(f=0\) or \(4\). For the reference use its rank as the free prefix. For the witness use the known forced word and the chosen suffix. Compute every OR helper from its first two signed literals and fill all unused declared names by independent fair bits. Feed this generator to the exact balanced-template sampler, which includes the nonmaximizing orientations and both selector majorities. At fixed retained degree it takes constant expected witness calls and polynomial expected work in the explicit native length, including the growing-strength vacancy calculations. The implemented index update reads each old bit and the outer switch as the XOR of the 24 named outputs at its first parity site. Rejection retains the old named Booleans and colors. The balanced conditional initialization costs at most \(2\Lambda\) full draws on average per sector in both comparator versions. This gives an input-derived sampler at every index and an expected-polynomial-cost step realizing the passage bounds. [Exact physical completion from uniform witnesses](completing-uniform-witnesses-on-the-balanced-physical-template.md) · [Full native kernel](../experiments/tempering_the_balanced_reference_index.py)

The checker exhausts 65,536 complete guarded assignments on the seven-clause source, tests 3,320 individual lifts and enumerates 19,316 powered witnesses including unused padding. It compares 33,788 prefix-ball counts with word enumeration. The normalized sum ratios to \(p_n\) are 1.262749554 at \(n=16\), 1.310603668 at 64, 1.327159127 at 256 and 1.331754257 at 1,024. On positive finite models with split maximizing weights and nonzero leakage, 54 exact maximum flows satisfy (2), and 39,168 kernel proposals verify reversible flux and the three-step bound. Six substituted native program sizes use 38 to 77 binary digits, all with registered \(J=190\) at retained degree one and certified maximal log-weight oscillation below \(1/8\). A finite adapter checks the 96 literal output-pin addresses of three source bits and the comparator switch, their sixteen named readings, and 1,024 filtered updates. The calibrated asymptotic physical bound uses (1). [Reproduction](../experiments/check_tempered_balanced_reference_crossings.py)

    python3 -Bu experiments/check_tempered_balanced_reference_crossings.py
