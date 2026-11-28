# Preparing the physical source conditioned on passive selector majority

Fix an occurrence bound for the raw variables of the positive IS compiler, and fix its canonical rule for selector-majority ties. There are sufficiently strong **fixed** compiler constants with the following properties on every raw source formula, with arbitrary clause overlap and legal physical wiring.

* Given any pins \(\sigma\) on raw bits, one can sample the entire physical law conditional on the pins and canonical zero selector majority, exactly in expected polynomial bit time.
* The unnormalized mass \(Z_0(\sigma)\) of this event has a deterministic relative approximation in time polynomial in the input length and inverse requested error. This gives the same guarantee for the conditional mass of any compatible additional raw pins.
* A uniform polynomial-size quantum circuit prepares the square-root probability state of the raw bits in the passive-majority physical law to inverse-polynomial Euclidean error. Any supplied raw pins can be imposed at preparation time.

The selector sector includes fluctuations away from the homogeneous zero word. The conditional law includes all private gates, rewards, and ring spins. The proof uses the previously established positive bridge and polymer expansion. [IS compiler](interior-selector-marginal.md) · [Large-component rejection](causal-polymer-rejection.md)

For raw incidence at most 8,900 the arbitrary-order theorem now holds at every original fixed choice of strengths. The same construction gives the exact unconditioned law on gap-NO. [Original-strength extension](passive-and-no-sampling-at-every-private-edge-order.md)

## Source defects with arbitrary pinned bits

Let \(x^0\) agree with \(\sigma\) and set every free raw bit to zero. For a set \(D\) of free bits put \(x=x^0\oplus\mathbf1_D\). The isolated zero-selector mass at fixed \(x\), summed over private gates and rewards, is
\[
 F_0(x)=(1+\lambda)^N\lambda^{|x|}
             \prod_{c}h(\ell_{c,2}(x),\ell_{c,3}(x)),
 \qquad
 h(0,0)=1+\lambda^2,\quad h(v,w)=1+\lambda\quad\text{otherwise}.
\]
Here \(N\) is the selector count and \(\lambda\) is the fixed body penalty. Both values of each private gate are included. For raw occurrence at most \(d_x\), flipping \(D\) can change at most \(d_x|D|\) tail factors. Each changed free bit costs exactly one unary pin at zero selectors. Therefore
\[
 \frac{F_0(x)}{F_0(x^0)}
 \le p^{|D|},\qquad
 p=\lambda\left(\frac{1+\lambda}{1+\lambda^2}\right)^{d_x}.
\]
The bound has no dependence on the locations or values of \(\sigma\). The reference \(F_0(x^0)>0\) is an exactly computable product of polynomial bit length, including when many pinned bits are one. [Integrated gate formula](gate-packet-spin-proposals.md#the-clause-weights-and-a-connected-circuit-proposal)

At the actual \(x\), draw private gate and reward values \(v\) from their isolated conditional given homogeneous zero selectors. Use independent local seeds (preallocate a draw for each possible local input if desired). Let \(S\) be the marked selectors, with \(\tau=\mathbf1_S\), and let \(T\) be the opened bridges. Generate each isolated physical pair with its correct normalized law at the **actual** controls \((\tau,x,v)\). After common edge and bridge constants have been removed, the relative factor to \(F_0(x^0)\) times the product seed law is
\[
 R=\frac{F_0(x)}{F_0(x^0)}\,
       \lambda^{V(\tau,x,v)-V(0,x,v)}
       \kappa^{|T|}\prod_{e\in T}I_e .
\]
Here \(V\) is the isolated Boolean violation count, \(\kappa\) is the positive open-bridge weight, and \(I_e\) tests the sampled endpoint colors. With the canonical selector filter, summing marks and seeds reinstates the physical mass with the prescribed pins. Each compatible \(x\) has exactly one raw defect set \(D\).

Use a host vertex per free raw bit, selector and bridge. Join raw sites appearing together in any clause factor. Include selector expander edges and direct bridge-control edges. Give each selector or bridge its potential local seed reads, including private gate and endpoint computations. Join readers of common seeds and join a reader to every free raw site whose mark can affect its local factor or seed map. These scopes include dependence through a private gate. Pinned sites require no vertices. This produces degree \(d=\operatorname{poly}(a,J)\) at fixed occurrence, where \(a\) is the body repetition and \(J\) the selector coupling. Each source factor ratio splits across occupied components because co-occurring changed raw sites are joined. The selector increment evaluated at the actual source and all opened bridge indicators also split, with disjoint seed packages for distinct components.

Allow any connected component \(C\) having \(|S_C|\le N/2\), with no cap on raw defects. Its pointwise factor satisfies
\[
        0\le R_C\le p^{|D_C|}q^{|S_C|}\kappa^{|T_C|},
        \qquad q=\lambda^{Jh_{\rm sel}-b_0}.
\]
Indeed selector expansion \(h_{\rm sel}\) and the work-clause bound \(b_0\) give that increment at every fixed \(x,v\). Choose \(J\) so \(Jh_{\rm sel}-b_0\ge1\). Increasing \(a\) sends \(\lambda\) to zero exponentially and \(d\) grows at most polynomially. Then choose fixed spacer length \(K\) large enough for \(\kappa\). We can meet the compiler separation bounds and choose rational \(r\ge\max(p,q,\kappa)\) with \(d^2r<1/2\) and \(r<[e^2(2d+1)]^{-1}\). In particular these choices can also serve source-completion algorithms where clamping either of two designated halves leaves isolated components of bounded size: those hosts have polynomial degree in \(a,J\) and need only the same \(q,\kappa\) decay.

## Counting, rejection, and coherent preparation

The enlarged polymer gas has empty weight one and admits every configuration of canonical zero majority. Its discarded weight is at most
\[
       (1+p)^{n_{\rm free}} 2^N q^{N/2}(1+\kappa)^M
       \le 2^{-N},
\]
where \(n_{\rm free}\le N\), \(M\le d_0 N\) counts bridges and \(d_0=O(a(1+J))\). Enforce the last inequality in the preceding parameter choices, taking \(K\) after the other constants. This comparison is relative to the pinned reference mass, so it applies even to exponentially unlikely prefixes. Component activities and the tilted seeds for small components can be computed by finite summation. The deterministic connected-set approximation applies on every residual host. The large-component rejection proposal, followed by the exact canonical majority test, accepts with probability bounded below by a fixed positive constant. Resample the ring from its transfer conditional given the accepted Boolean bits to obtain the full physical sample. [Deterministic count and exact acceptance ratio](causal-polymer-rejection.md#a-proposal-with-evaluable-probabilities-including-large-components) · [Mann and Waite, Theorem 1](https://arxiv.org/html/2512.10134v1#S3)

For relative accuracy \(\delta\le1/2\), when \(2^{-N}\le\delta/8\) count the enlarged gas to relative accuracy \(\delta/4\), and multiply by \(F_0(x^0)\) and the known compiler scales. The discarded weight costs at most \(\delta/8\) times the canonical mass, which includes the empty configuration. Otherwise \(N=O(1+\log(1/\delta))\); direct enumeration of the \(O(N)\) Boolean bits with exact ternary transfer takes time polynomial in \(1/\delta\) at fixed strengths. Ratios of two such estimates with a constant reduction in their tolerances approximate pinned conditional probabilities to the requested relative accuracy.

For a free-bit prefix compute mass estimates \(c_0,c_1\) for its two children. All compatible prefixes have positive mass. Compute these deterministic estimates reversibly and rotate the next bit to amplitudes \(\sqrt{c_0/(c_0+c_1)},\sqrt{c_1/(c_0+c_1)}\), then uncompute the estimates using only the prefix. With each child estimate accurate to relative \(\delta\), each conditional branch probability differs by a factor between \(1/R\) and \(R\) from its true value, \(R=(1+\delta)/(1-\delta)\). After at most \(n\) steps the Euclidean error of the square-root state from the ideal one is at most \(R^{n/2}-1\). For target error \(0<\eta\le1\), take \(\delta=\eta/[16(n+1)]\) and synthesize each controlled rotation to operator error at most \(\eta/[4(n+1)]\). The triangle inequality gives total error below \(\eta\). Reversible evaluation and rotation synthesis have polynomial cost at inverse-polynomial \(\eta\), including on a superposition of unlikely prefixes. The procedure prepares the passive conditional state uniformly on all inputs; using it to reach a successful raw word in the unrestricted physical law is a separate problem. [Full-image raw target](completing-raw-words-on-the-full-spin-reduction.md)
