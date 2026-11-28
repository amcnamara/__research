# Uniform affine seeds on the fixed-edge SAT path

Consider the compatible width-three, degree-three syndrome observations that encode a guarded SAT formula on a fixed physical XOR path. If the old clauses are proper triples and old variable occurrence is bounded, the uniform distribution on the feasible affine space has exponentially small overlap with the required physical syndrome law. The same obstruction holds after fixing a sublinear number of independent affine conditions, even if the conditions are chosen from the input. It applies on both promises, at every fixed admissible strength and private order. Gaussian elimination constructs the feasible space. The obstruction concerns using that space as a uniform starting distribution for a weight filter. [Fixed-edge reduction and physical comparison](sat-from-affine-observations-on-the-physical-xor-path.md#one-fixed-edge-reads-the-sat-answer)

## An event with opposite probabilities

There are \(m\ge32\) old clauses, \(32\mid m\), on \(n\) nonisolated variables with maximum occurrence \(D\). Set \(r=m/32\). The guarded formula adds a switch \(y\), private helpers \(d_c\), the pairs \((\neg y,u,d_c),(\neg d_c,v,w)\) for old clauses \((u,v,w)\), and \(r\) copies of \((y,y,y)\). Write \(L\) for the guarded violation count. The affine encoder is a bijection from the \(n+1+m\) free old, switch and helper bits onto the evidence fiber. Thus under its uniform law \(U\) these inputs are independent fair bits. Let \(S=\{L\le m/16\}\).

Condition on the switch. At \(y=0\) the first row of each pair always passes and the second fails with probability \(1/8\), so \(\mathbb E L=r+m/8\). At \(y=1\) the two failure probabilities are \(1/4\) and \(1/8\), and \(\mathbb E L=3m/8\). These expectations allow clauses to share variables. Flipping old variable \(i\) changes at most its \(d_i\) incident pairs. Flipping a helper changes the sum of its pair by at most one, since at most one of the two rows fails at either value. Hence the sum of squared single-bit sensitivities is at most \(\sum_i d_i^2+m\le(3D+1)m\). The smaller downward deviation to \(m/16\) is \(3m/32\). The bounded differences inequality at each switch value, followed by averaging, gives
\[
             U(S)\le \exp[-9m/(512(3D+1))].
\]
[McDiarmid, *On the method of bounded differences*](https://doi.org/10.1017/CBO9781107359949.008)

Let \(\pi\) be the true physical syndrome distribution conditional on the evidence. There are at least \(2^n\) configurations of loss exactly \(r\): take \(y=0\), all helpers zero and *any* old word. In either homogeneous reference, every configuration outside \(S\) has more than \(4r\) additional odd syndromes relative to each of those \(2^n\) words. Every additional odd syndrome costs a factor at most \(2^{-89}\) in weight. Sum over at most \(2^{n+1+m}\) feasible configurations and use the pointwise physical comparison factor \(F<2^{k/200}\), where \(k=7(2m+r)\). The same lower reference configurations work in both charts, and common normalizers cancel. Therefore
\[
           \pi(S^c)\le F\,2^{m+1}(2^{-89})^{4r}<2^{-10m}.
\]
This bound uses the degeneracy of the fallback even when the old formula has no satisfying assignment. It requires no independence approximation for the actual physical spins.

## Consequences for a proposed preparation

Let \(Q\) be a mixture of uniform distributions on affine subspaces of the feasible space, each of codimension at most \(b\) *within that space*. Every component has density at most \(2^b\) times \(U\), independently of its orientation. Thus \(Q(S)\le2^bU(S)\). At fixed \(D\) and \(b=o(m)\) this is exponentially small. The same is true for linear \(b\) when \(b\ln2\) stays below \(9m/(512(3D+1))\) by a fixed positive multiple of \(m\).

* Partitioning the classical affinity sum over \(S,S^c\) and applying Cauchy–Schwarz on each part bounds it by \(\sqrt{Q(S)}+\sqrt{\pi(S^c)}\). This is exponentially small.
* A likelihood-weighting proposal has reverse second moment \(\sum_z\pi(z)^2/Q(z)\ge\pi(S)^2/Q(S)\), by Cauchy–Schwarz. A support hole may make this infinite.
* A classical rejection or coherent heralded filter preserving each syndrome label on success can put at most \(Q(S)\) joint probability on success and \(S\). If its output conditional on success has total variation error at most \(1/4\), its success probability is at most \(Q(S)/(3/4-2^{-10m})\). This also holds with phases and work registers: the success operation acts separately on orthogonal syndrome sectors and is contractive on each. Standard amplitude amplification of this specific filter costs exponentially many uses, since after \(t\) Grover iterations the success probability is at most \((2t+1)^2\) times the original probability. [Brassard, Høyer, Mosca and Tapp](https://arxiv.org/abs/quant-ph/0005055)
* For the one-sided verifier there is a further test that allows arbitrary changes to the switch and helpers. Under uniform old bits the unguarded count \(V\) has mean \(m/8\) and squared sensitivity sum at most \(3Dm\). Therefore \(\Pr[V<m/16]\le\exp[-m/(384D)]\). Codimension \(b\) multiplies this bound by at most \(2^b\). A procedure that retains the initially decoded old word cannot get an inverse-polynomial unconditional passing probability from such a seed at bounded degree and \(b=o(m)\).

The argument constrains a fixed preparation and weighting scheme. A quantum circuit computing only the conditional first-edge probability can process the formula without preparing \(\pi\). A syndrome-changing update or a seed concentrating on sufficiently many input-dependent conditions requires its own analysis. Degree matters for uniform concentration: repeating the same positive old triple gives \(D=m\); \(y=0,v=1\) already gives loss \(r\) for all helpers with uniform probability \(1/4\).

## Independent finite check

Use a connected cycle of proper old clauses \((x_i,x_{i+1},x_{i+2})\) with cyclic indices. Every variable occurs three times. A transfer retaining two consecutive old bits and the running native loss sums both private helper choices on each edge. Closing the trace gives integer counts for both switch values. On signed and unsigned small cycles direct enumeration of 5,376 literal encodings reproduced these counts, all affine checks and the seven-coordinate loss identity. At \(m=32,64,128,256\) the exact uniform counts give probabilities of \(S\) approximately \(0.05409, 0.009379, 0.0003693, 0.0000007654\). The physical lower bound is \(1-2^{-10m}\) throughout. The positive cycle itself has a readily available satisfying word; the general uniform-start claim is what this control tests. [Executable enumeration](../experiments/affine_path_uniform_filter.py)
