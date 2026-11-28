# Uniform packet failures on redundant ternary XOR clauses

There are connected proper 3-CNF formulas on the same scopes with \(r\) ternary XOR packets, \(m=4r\) printed clauses, and at most 96 occurrences of each old variable. One signing satisfies every clause. Every old word violates more than \(r/4\) clauses on the other. For a uniform old word the two signings have **identical joint packet-failure laws on every subset of at most \(d=\lfloor r/2^{24}\rfloor\) packets**. At clause failure weight \(\eta=2^{-256}\) their normalized source log partitions differ by at least \(511r/8\) bits. Twice the proposed \(6m\) error is \(48r\). Every ordering in the full-cube character trellis on these inputs has width at least \(7d/8\). [Cold scoring target and physical transfer](finite-clause-penalties-on-neutral-path-parities.md) · [Trellis state count](sampling-verified-words-across-residual-character-cuts.md)

For an old-word generator given the scopes and these statistics, some consistent signing has probability below \(2^{-r/128}\) of passing the strict native verifier \(V<r/4\) in one draw. This bound on word generation persists even with the **entire joint failure distribution** and a promise that the signing is consistent. A full proposal retaining one of at most \(T\) such candidates has exponential reverse second moment for polynomial \(T\). The sign may be used to complete its microscopic output after selecting the old word. Exact scalar losses at chosen old inputs, or the signs themselves, supply enough information to recover a witness on every consistent input of this family.

## A sparse matrix with independent small row sets

Use \(r=24s\) labeled rows and \(n=3s=r/8\) variables in three disjoint classes of size \(s\). In each class independently choose a uniform assignment of the row labels to the variables with exactly 24 labels per variable. Each row of the binary matrix \(D\) uses one variable in each class. This is the regular three-band parity-check ensemble applied to \(D^\mathsf T\). We give the distance and connectivity bounds to specify the simultaneous promises. [Gallager's low-density parity-check construction](https://dspace.mit.edu/entities/publication/6efcd810-4862-40aa-b4e7-88dc677a413c)

A dependence among \(t\) rows has even \(t\) and occupies at most \(t/2\) variables in each class. For a fixed row set the probability of this in one class is at most \(\binom{s}{t/2}(t/(2s))^t\le(et/(2s))^{t/2}\), by sampling without replacement into the selected buckets. Independence of the three assignments and a union bound over row sets give
\[
 \Pr(\text{some dependent }t\text{-set})\le
 \left[e^{5/2}12^{3/2}\sqrt{t/r}\right]^t
 <\left[600\sqrt{t/r}\right]^t .
\]
For \(t\le\sqrt r\), sum the geometric bound with base \(600r^{-1/4}\) starting at two. For \(\sqrt r<t\le d\) the base is below \(1/4\). Thus with probability \(1-o(1)\) all row sets through size \(d\) are independent. In particular the scopes are distinct eventually.

A disconnected component uses the same number of variables in each of the three classes since each variable owns 24 rows and each component row meets all three classes. Take a component of common size \(1\le u\le s/2\). Given three candidate vertex sets of size \(u\), their sets of incident row labels must agree. The three sets are independent and uniform of size \(24u\). The probability of any such component is at most
\[
 \sum_{u=1}^{\lfloor s/2\rfloor}\frac{\binom{s}{u}^{3}}{\binom{24s}{24u}^{2}}
 \le \sum_{u=1}^{\lfloor s/2\rfloor}\binom{s}{u}^{-45}=o(1).
\]
Here \(\binom{24s}{24u}\ge\binom{s}{u}^{24}\) by selecting \(u\) rows in each of 24 groups of size \(s\). Fix a resulting connected matrix with both properties. This is an existence certificate with a polynomial-time randomized matrix generator. Its output has the stated linear dual distance with probability tending to one.

## Matched observations and a cold partition gap

Write \(C=\operatorname{im}D\). For a charge vector \(y\in\{0,1\}^r\), print four signed clauses on row \(i\), one for each forbidden corner of parity \(1-y_i\). At a word \(x\) exactly one clause of that packet fails if \(F_i(x)=(Dx+y)_i=1\), and all four pass otherwise. Thus native loss is \(V_y(x)=|Dx+y|\). Connectedness transfers to the printed incidence graph. At uniform \(X\) the packet vector \(F(X)\) is uniform on \(y+C\). An independent set of \(t\) rows therefore has uniform failures with all-ones probability \(2^{-t}\), including overlapping scopes. The observations concern failures of whole equations with the four printed corners aggregated. [Printed packet construction](signed-pair-summaries-on-affine-sat.md)

More precisely, uniform-input data through order \(d\) reveal exactly the signs \((-1)^{h\cdot y}\) on the span of the dual checks \(h\in\ker D^\mathsf T\) of weight at most \(d\). The Fourier moment on any support is \(\mathbb E(-1)^{h\cdot F}=(-1)^{h\cdot y}\mathbf1[D^\mathsf T h=0]\). Joint event probabilities and these moments determine each other by expansion on the same support. Consequently a supplied low-weight check basis yields a consistency decision on matrices whose entire dual it spans. On the growing matrices above this tested space is zero.

Let \(H_2\) be binary entropy in bits. The radius-\(r/4\) balls around \(C\) cover at most \(2^{n+rH_2(1/4)}<2^{15r/16}\) signings, since \(H_2(1/4)=2-\tfrac34\log_2 3<13/16\) by \(3^{12}>2^{19}\). Hence one can choose a far signing even on the balanced slice of size \(\binom r{r/2}\ge2^r/(r+1)\). For even \(s\), setting half the variables in the first class to one and all others to zero gives a balanced consistent signing. The pair can thus have the same total number of positive charges as well as identical low-order laws.

Let \(U_y(\eta)=2^{-n}\sum_x\eta^{V_y(x)}\). On any consistent signing \(U_y(2^{-256})\ge 2^{-\operatorname{rank}D}\ge2^{-r/8}\). On the far signing \(U_y(2^{-256})\le2^{-64r}\). Multiplication by the common \(2^n\) gives the same log gap for the unnormalized \(Z\) used in the neutral construction. Any score determined by the matched statistics has worst-case error at least \(511r/16>6m\) bits. No randomized postprocessing of those statistics can attain the specified tolerance with probability above one half on both signings.

The full-cube Walsh expansion of \(V_y\) has precisely the \(r\) distinct row directions with coefficients \(-(-1)^{y_i}/2\). Split any order into \(b=\lceil r/d\rceil\) consecutive blocks of size at most \(d\). Each block has rank equal to its length. On adding the blocks, the sum of the intersections of each block's span with its preceding span, measured in dimension, is \(r-\operatorname{rank}D\ge7r/8\). The first contributes zero. Each later contribution is bounded by the prefix/suffix intersection width \(w\) immediately before that block. Thus \((b-1)w\ge7r/8\) and \(w\ge7d/8\). Extracting a visible XOR as a hard equation would omit positive-weight configurations in this particular partition function.

## A retained word and the full physical event

Set \(p_D=\Pr(|DX|<r/4)\) for uniform \(X\). Given the variables in the second and third classes, the first-class variables are independent fair bits. Each controls 24 rows and contributes either \(j\) or \(24-j\) failures with equal probability. For \(0<w<1\) its conditional generating factor is at most \((1+w^{24})/2\), by \((1-w^j)(1-w^{24-j})\ge0\). With \(w^{24}=1/3\), exponential Markov gives
\[
 2^{-n}\le p_D\le\bigl(2/3^{3/4}\bigr)^s
 =2^{-[1-H_2(1/4)]s}<2^{-r/128}.
\]
The same upper bound holds for \(D(X+x)\) for each fixed proposed \(x\). Average any candidate law over the random consistent signing \(y=DX\). All these signings give the identical full distribution on \(C\). Its average passing probability is exactly \(p_D\), and uniform candidates attain \(p_D\) on every consistent signing. Thus \(p_D\) is the exact one-word minimax value. An exhaustive distributional summary can distinguish consistency by membership of zero in its support while leaving this witness probability unchanged.

For up to \(T\) trials follow the candidate sequence produced on a transcript of failures. A first passing word must lie on this sequence, which depends only on the summary and the sampler's own randomness. A union bound and the same translation average give some YES signing with success at most \(Tp_D\), even with dependent candidates and adaptive stopping on a pass. The same bound uses the expected length of a randomly capped all-failure sequence when that expectation is finite. If the total number of positive charges is also supplied, take even \(s\) and choose the signing using a uniform balanced assignment on the first class alone. For each fixed candidate the above generating-factor argument applies before conditioning these \(s\) bits to balance, which costs at most \(s+1\). This yields the balanced worst-case bound \((s+1)T2^{-r/128}\).

In the direct neutral path, put \(p=5m+4=20r+4\). The switch-zero sector has \(2^p\) baseline words, the switch-one inactive dummy has one, and each active old word has \(2^{2p}\) completions of reference weight proportional to \(\eta^{V_y(x)}\). The opposed matching fixes the total odd count, so a numerator upper bound costs one factor \(B=2^{K/200}<2^{0.18p}\) at every original fixed physical strength and private order. On YES a single satisfying old word gives at least \(2^{2p}\) reference units in the denominator. The physical event \(E\) that the active old word passes has
\[
 1-\Pr_{\rm phys}(E)\le B(2^{-p}+2^{-2p}+2^{n-64r})<2^{-4p/5}
\]
for \(r\ge24\). On the far NO the physical one-to-zero switch odds are at most \(B(2^{-p}+2^{p+n-64r})<2^{-4p/5}\). Each failed packet incurs exactly one softened final check. For the worst consistent signing, any microscopic completion retaining its chosen candidate therefore has full reverse second moment at least \((1-2^{-4p/5})^2/(Tp_D)\), by Cauchy–Schwarz on \(E\). This claim allows the completion to read the entire printed signing. [Neutral sector counts and finite physical comparison](finite-clause-penalties-on-neutral-path-parities.md)

## A constructive control using scalar loss queries

If the generator can ask for the exact loss at chosen inputs, the charge on any given triple \(e\) is recovered by
\[
                 \sum_{S\subseteq e}(-1)^{|S|}V_y(\mathbf1_S)
                       =-4(-1)^{y_e}.
\]
The alternating sum cancels the constant and every other distinct ternary character. At most \(1+7r\) queries recover every charge, all on words of Hamming weight at most three. Gaussian elimination then produces a witness on YES and detects inconsistency on NO. Giving the complete loss or the failed packet identities during a retry supplies additional information beyond the pass/fail transcript analyzed above.

The finite fixture takes all tripartite triples on three five-variable classes except the five diagonal triples. Its 120 rows have rank 13, degree 24 and dual distance four. The checker compares all 288,100 uniform failure intersections through order three using the truth tables of the actual printed clauses on all 32,768 old words. Both main signings have 60 positive charges. One has four perfect words and passing probability \(1/512\). The other has minimum loss 40. A fourth-order intersection is \(1/8\) versus zero. A second NO has minimum 41. The balanced pair's exact cold log gap exceeds 10,239 bits and its neutral compilation uses 64,298 physical parities. The scalar control reads 211 distinct old words. [Matrix generator, exact fixture and literal controls](../experiments/uniform_xor_packet_failures.py)
