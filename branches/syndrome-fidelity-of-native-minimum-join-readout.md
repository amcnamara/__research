# A syndrome fidelity bound for the native minimum-join readout

The canonical minimum-join circuit with the fixed, positive three-word OR filter has exponentially small probability of producing any *individual* physical comparison word on every bounded-occurrence proper signed NAE instance with linearly many used sites. The bound holds for every covariant decoder with the same filter, including a decoder chosen using the target word. It applies on the original instance. A separate connected extension of any bounded-occurrence gap reduction makes even the chance of reaching its raw loss threshold exponentially small on every YES. Both conclusions follow from a quantity unchanged by coherent decoding, namely the distribution of the premeasurement noise syndrome. [Dual circuit and native minimum join](dual-channel-decoding-for-an-affine-bank-of-ors.md) · [Earlier bound for decoders of low nonlinear rank](how-many-nonlinear-directions-change-the-dual-decoder-readout.md)

## A bound on every projected atom

Let $`W=\mathbb F_2^{2m}`$ be the two-bit error space, $`D=\mathop{\mathrm{im}}\nolimits H^\top`$, and $V=W/D$. The output word lies in the affine space $Hx=b$. The independent noise has amplitude $`A(e)=\prod_i\alpha(e_i)`$, with $`\alpha(0)=3/\sqrt{12}`$ and $`\alpha(q)=-1/\sqrt{12}`$ at the other three symbols. Write
```math
P(p)=\sum_{e\in p}|A(e)|^2,\qquad p\in V.
```
Choose a linear representative $s(p)$ for each coset. Translations by $D$ give the known target character on the pre-Walsh state. The normalized, character-weighted sum on $s(p)+D$ therefore represents one quotient basis state. In this basis the joint premeasurement state is $`\sum_p|p\rangle|\xi_p\rangle`$, where $`\|\xi_p\|^2=P(p)`$. Indeed each noise word in $p$ maps to its own residual $d(e)$, and $d$ bijects each coset with the label space by covariance. Summing the squares over these orthogonal residuals gives $P(p)$. Output on the affine bank is an ordinary unitary Walsh measurement of $V$, with a fixed affine identification of its characters. Equivalently choose one $`x_0`$ with $`Hx_0=b`$, absorbing its known signs into the $`\xi_p`$, and label $`x-x_0`$ by its character on $V$. This argument also holds with mixed states by purification whenever the same diagonal syndrome law is retained.

For any subspace $`T\subseteq V`$ and any prescribed character on $T$, the projected output probability is at most
```math
M_T(P)=\frac1{|T|}\sum_{C\in V/T}\left(\sum_{p\in C}\sqrt{P(p)}\right)^2. \qquad (1)
```
Sum over the extensions of the prescribed character to $V$. Orthogonality retains the coherences only within each coset $C$, with its contribution $`|T|^{-1}\|\sum_{p\in C}\pm\xi_p\|^2`$. The triangle inequality gives (1). For $T=V$ this is the squared classical fidelity of $P$ with uniform. In particular the bound depends on neither the target signs nor the decoder's computational resources. Arbitrary operations that transport mass between different syndromes do not have this invariance.

## Every bounded-degree native instance

For a proper clause $(u,v,w)$ the two label bits name one of the empty set or the three endpoint pairs $uv,uw,vw$. Let $`B:W\to\mathbb F_2^n`$ sum those endpoint sets. Then $`D=\ker B`$ and $`V\simeq\mathop{\mathrm{im}}\nolimits B`$, the even site subsets on each connected component. A source sign change affects the affine target while preserving $P$. At a used site $v$ of degree $`d_v`$, a single incident noisy label selects $v$ with probability $1/6$, so
```math
\mathbb E_P(-1)^{p_v}=(2/3)^{d_v}.
```
Choose a set $I$ of vertices no two of which lie in the same clause. These syndrome bits are independent under $P$ since they read disjoint noise blocks. They are independent fair bits under a uniform syndrome since their pullbacks to $W$ have nonempty, disjoint supports. Fidelity with uniform can only increase upon projecting to these bits, by Cauchy–Schwarz on each fiber. For a bit of bias $`\mu`$, its squared fidelity with fair is $`(1+\sqrt{1-\mu^2})/2\le\exp(-\mu^2/4)`$. Consequently, for every single comparison word $x$,
```math
\Pr_b[x]\le
\prod_{v\in I}\frac{1+\sqrt{1-(2/3)^{2d_v}}}{2}
\le\exp\!\left[-\frac{n(2/3)^{2D_{\max}}}{4(2D_{\max}+1)}\right] . \qquad (2)
```
For the second bound take a greedy independent set in the site graph of maximum degree $`2D_{\max}`$, with $n$ counting only used sites. A union bound applies to arbitrary sets of comparison words. At fixed degree the output has exponentially small chance of finding a perfect comparison assignment on every input with only $`\exp(o(n))`$ such assignments, including an isolated relative witness. The same numerical bounds (1) and (2) apply if the three allowed amplitudes of *every* clause have arbitrary real signs and magnitude $`1/\sqrt3`$. For each nonzero local truth shift exactly two ordered terms survive in the autocorrelation. Their product with its reverse gives $`\pm2/3`$, so every selected site retains precisely the same absolute bias and independence. Evaluating the bound in (1) uses the syndrome law of the chosen signs. The native comparison encoding identifies componentwise raw complementation. Inputs with exponentially many perfect or near-perfect words require a separate count or bound.

## A connected extension that suppresses the original loss threshold

A five-site gadget has the nine **unsigned, distinct** triples on its sites other than $ABC$, where the other two sites are $D,E$. In every two-coloring some color has at least three sites. Its sole possible monochromatic triple is the omitted $ABC$; a fourth site of that color would produce another. Thus the unique passing relative word puts $A,B,C$ together and $D,E$ opposite. Either choice of a single attachment spin extends perfectly.

Write $`P_g`$ for its noise syndrome distribution on the sixteen even site subsets. Let $`\lambda=(\sum_p\sqrt{P_g(p)})^2/16`$. A vertex among $A,B,C$ has degree five. Projecting to its syndrome bit as in (2) gives $`\lambda\le1-\delta`$ for $`\delta=(2/3)^{10}/4`$. The parameters here concern the fixed quantum resource. They use no output independence.

Given a native signed NAE source with $`m\ge1`$ raw clauses and positive NO budget at most $m/4$, append $L=128m$ gadgets. Share one gadget site with the existing source, then attach each successive gadget at one fresh site of its predecessor, using distinct incoming and outgoing sites in each copy. If the source is connected so is the result. Unused attachment sites are fresh and all degrees are bounded by $`\max(D_{\max}+6,12)`$. All new clauses have three distinct sites and the new scopes are pairwise distinct. Any word on the original sites extends with zero added loss by orienting successive gadgets. Restriction cannot increase loss on the original clauses. The minimum raw *count* is preserved exactly, so the NO fraction loses only the stated constant factor $`1+9\cdot128`$.

On extending a connected incidence graph at one common site, the even-syndrome spaces of its two pieces span a direct sum inside the global site space. Their only possible shared support is the common singleton, which cannot have even parity. This reasoning also applies to attachment at a site of one of several components. The induced product noise syndromes are therefore independent **in these direct-sum coordinates**. For any subset $S$ of gadgets let $T$ be the sum of their full syndrome factors. The event that all gadgets of $S$ pass prescribes exactly one character on $T$, even when the decoder couples all the gadgets and the source. In (1) the remaining factors sum to one and the selected factors contribute $`\lambda^{|S|}`$.

Let $`Z_i`$ indicate that gadget $i$ passes every clause. For $`t>0`$, expand $`\prod_i(1+(e^t-1)Z_i)`$. The preceding joint bounds give
```math
\mathbb E e^{t\sum_i Z_i}\le(1-\lambda+\lambda e^t)^L.
```
Every imperfect gadget incurs at least one raw failure. Output loss at most $m/4$ therefore requires passing at least the fraction $1-1/512$ of the gadgets. Since $`\delta>1/512`$, the ordinary exponential Markov bound optimized in $t$ gives probability at most
```math
\exp[-L\,D_{\rm KL}(\mathop{\mathrm{Bern}}\nolimits(1-1/512)\,\|\,\mathop{\mathrm{Bern}}\nolimits(1-\delta))]=\exp[-\Omega(m)].
```
This includes every YES and every choice of covariant decoder for the fixed filter. With arbitrary real signs on the allowed amplitudes, each gadget may have a different fidelity, but the same bound with $`1-\delta`$ holds for every one. The added blocks are efficiently removable when the construction is given. Finding a low-loss word of the old unrestricted source remains the original problem.

## A phase choice removing the syndrome obstruction

The three allowed local truth symbols can be given relative phases $1,1,i$ while retaining equal magnitudes and the same forbidden symbol. For a nonzero cut $u$ on a clause, the characteristic of its Fourier-noise probability is the autocorrelation of the truth amplitude at $u$. Exactly one unordered pair of allowed symbols differs by $u$. Its contribution with its reverse equals $2/3$ times the cosine of their phase difference. Thus two nonzero cut directions have zero characteristic, and the third has characteristic $2/3$. Choosing which allowed symbol has phase $i$ can realize any choice of the surviving direction.

The locally surviving cuts, including zero, are precisely the cuts in which a designated pair of the three raw vertices is monochromatic. Choose one pair in each clause. If the chosen edges span every original connected component, only componentwise constant raw cuts survive on all clauses. The independent product then has zero characteristic on every *nontrivial* character of the quotient syndrome $V$. Its syndrome law is exactly uniform, and (1) gives one for every projection. The appropriate choice is computable by graphic and partition matroid intersection on the three edges per clause, with success exactly when a spanning forest can use distinct clause colors; clauses unused by this forest may choose any edge. The nine-test rigid gadget admits such a forest. This changes the resource used in (2). It supplies neither an accepted word nor a universal decoder for the changed resource.

### The sharp rank and what isolation supplies

Let $`\nu`$ be the maximum cardinality of a forest using at most one edge from any clause, and let $`\ell`$ count the original connected components. Over *all* unit complex phases on the three allowed truth symbols per clause, the smallest possible dimension of the linear span of the Fourier support of $P$ on $V$ is
```math
d_*=n-\ell-\nu.
```
For the lower bound each clause has at least one nonzero surviving cut, since three unit vectors in the real plane cannot be pairwise orthogonal. Pick its designated pair as above. Every raw cut constant along all selected pairs has a nonzero product of local characteristics. Modulo componentwise constants these cuts form a subspace of dimension at least $`d_*`$. For equality take a maximum rainbow forest and choose any edge from each remaining clause. The selected union has rank exactly $`\nu`$, since any larger forest in that union would still use distinct clauses. The $1,1,i$ choices make the support exactly the subspace of cuts constant on this union.

On a YES instance the number of distinct perfect **relative** words is at least $`2^{d_*}`$. Given any perfect raw assignment, choose in each clause one pair of opposite *literal* values in that word. Flipping all raw spins in any component of the chosen edges preserves the chosen inequality in every clause. These assignments differ as relative words except for independent complementation of original components. The selected edges have rank at most $`\nu`$, proving the count. Thus a unique relative witness forces $`d_*=0`$, and polynomially many relative witnesses force $`d_*=O(\log n)`$. Matroid intersection constructs the optimizing phase choices from the scopes alone. In particular it makes the syndrome **exactly uniform on every isolated YES**, without knowing its hidden word.

### Coherent preparation conditional on any syndrome

When $`d_*=0`$ the rainbow forest also prepares the normalized state on any prescribed noise syndrome in polynomial time. For the special phases the squared magnitudes $`|\alpha_i(e_i)|^2`$ are constant along a line of the local error plane. Indeed their only nontrivial Fourier coefficient is at the surviving cut, so the line is its perpendicular. Its nonzero label has boundary the selected pair. In local linear coordinates the bit along the line is fair, independent of the other bit; the latter has bias of magnitude $2/3$. Prepare the biased bits and the nonforest fair bits independently. The $`\nu`$ forest fair bits are the unique solution making the total boundary the requested $p$, found by tree traversal. This gives exactly the conditional magnitudes. Apply the known product of the local phases of $`\alpha_i`$ to get the conditional state with its complex amplitudes. All steps can be controlled by a coherent $p$. Preparing the fixed one-qubit states and phases to precision $`\epsilon/\mathop{\mathrm{poly}}\nolimits(m)`$ incurs $`O(\epsilon)`$ norm error with polynomial precision cost.

One remaining interference cost can be computed exactly. Let $a$ lift the affine comparison target, let $`f(x)=\prod_i f_i(x_i)`$ be the phased truth amplitude, and take any representative $s(p)$ of syndrome $p$. Project the prepared conditional state onto the flat vector on that coset with phase $`(-1)^{a\cdot e}`$. Its amplitude when $`P(p)=1/|V|`$ is
```math
\frac{\sum_{Be=p}(-1)^{a\cdot e}A(e)}{\sqrt{|D|P(p)}}
=\sum_{x\in a+D^\perp} f(x)(-1)^{(x+a)\cdot s(p)} .
```
To verify this identity expand $A$ by unitary Walsh inversion and sum its characters on $s(p)+D$. The factors cancel using $`|W|=|D||V|`$. If the relative witness is unique, its character on the right is the only nonzero term, of magnitude $`3^{-m/2}`$. Thus every one of the now-easy conditional state preparations has precisely $`3^{-m}`$ success under this particular flat projection. Efficient syndrome preparation leaves an exponentially small amplitude for reading the marked phase by that projection.

## Reproduction

Run $`\texttt{python3 experiments/syndrome\_fidelity\_of\_native\_minimum\_join\_readout.py}`$. The nine-test gadget has exact native minimum-join success $18665/209952$ on its unique relative word for the implemented minimum-cardinality, residual-lex tie rule. Its squared syndrome fidelity is about $0.982958852$. The phase construction gives sixteen exactly equal syndrome masses and squared flat overlap $`3^{-9}`$ on all sixteen fibers. Three smaller geometries test the minimum supported-cut rank over the three possible local phase choices and the witness-count bound over every signing. On two three-clause gadgets sharing a site the checker verifies the projected inequalities against the exact Fourier output of both a canonical minimum join and an intentionally coupled decoder. [Checker](../experiments/syndrome_fidelity_of_native_minimum_join_readout.py)

## An interference bound for every choice of complex local phases

A covariant decoder acts by a **translation** on every error coset. This restricts the possible inner products of its residual vectors even when all cosets have equal norm. For syndrome $p$ and shift $`\Delta`$ set
```math
C_p(\Delta)=\sum_{Be=p}\overline{A(e)}A(e+\Delta).
```
Given $p,p'$, pairing equal residuals in the circuit pairs $e$ with $`e+\Delta`$ for a *single* shift satisfying $`B\Delta=p+p'`$. Indeed the unique representative in each coset decoding to zero determines all other residual labels by translations from $D$. The two representatives differ by the required shift. The affine target and the observed character contribute only an overall phase to this paired sum. Thus the absolute value of the coherence between these two quotient sectors is at most $`\max_{B\Delta=p+p'}|C_p(\Delta)|`$.

Suppose a factor with quotient $`V_g`$ attaches through one articulation to the rest, and define
```math
K_g=\frac1{|V_g|}\sum_{p,p'\in V_g}\max_{B_g\Delta=p+p'}|C^g_p(\Delta)|.
```
For any set $S$ of such factors in the direct-sum decomposition above, the probability of *any* prescribed word on all of them is at most $`\prod_{g\in S}K_g`$. To see this, expand the restricted-character probability as in (1) before applying the triangle inequality. Only ordered pairs of global syndromes agreeing outside the selected factors contribute. Each global $`C_p(\Delta)`$ factors over all pieces, even if the decoder selected its shifts as a function of all endpoints. On the unchanged pieces bound $`|C_p(\Delta)|\le P(p)`$ by Cauchy–Schwarz since $`B\Delta=0`$; these norms sum to one. The other sums give the displayed product.

For arbitrary complex phases on the three equal-magnitude allowed symbols, write
```math
g_i(u,\delta)=\sum_e(-1)^{u\cdot e}\overline{\alpha_i(e)}\alpha_i(e+\delta).
```
We have $`g_i(0,0)=1`$ and $`g_i(0,\delta)=-1/3`$ for nonzero $`\delta`$, by Walsh inversion of the uniform truth probability on the three allowed symbols. At $`u\ne0`$, inversion gives the sum over the two ordered pairs of allowed *truth* symbols differing by $u$, with phases depending on $`\delta`$. Hence $`|g_i(u,\delta)|\le2/3`$ for **every** $`\delta`$. Orthogonality at syndrome $p$ gives the exact expression
```math
C_p(\Delta)=\frac1{|V|}\sum_{\sigma\in V^*}(-1)^{\sigma\cdot p}
   \prod_i g_i\big((B^\top\sigma)_i,\Delta_i\big).
```
In these formulas $`\sigma`$ may be any representative raw cut modulo the componentwise constants. Put $`U=\sum_{\sigma\ne0}(2/3)^{\mathrm{wt}(B^\top\sigma)}`$, using block weight throughout. If $`p\ne p'`$ then $`\Delta\ne0`$, giving $`|C_p(\Delta)|\le(1/3+U)/|V|`$. When $p=p'$, the maximum is $P(p)$, attained at zero. In particular
```math
K_g\le\frac{1+(|V_g|-1)(1/3+U_g)}{|V_g|}. \qquad (3)
```

A distinct-scope, all-phase extension uses eight sites in two classes of four, with all $`48=\binom83-2\binom43`$ unsigned triples meeting both classes. The displayed bipartition is the unique proper coloring up to complement. A color class with at least three sites cannot be mixed, since a mixed set of that size contains a printed triple. The larger color class has at least four sites and is contained in one prescribed class of size four, forcing the entire split. For any nonconstant raw cut choose its smaller side of size $`1\le s\le4`$. Among triples having exactly one site on that side, each such site permits at least $`\binom{8-s}{2}-3`$ opposite-side pairs spanning a printed triple. At most three pairs can share its original class. Triples with two sites on that side add at least $`(8-s)\max(0,\binom{s}{2}-3)`$. The four total lower bounds are $18,24,21,24$. Every nontrivial syndrome character therefore has weight at least $18$. Here $`|V_g|=128`$ and $`U_g\le127(2/3)^{18}<0.087`$. Substitution in (3) gives $`K_g<0.425`$. The exact nonzero cut enumerator has weights $18,30,32,38,40,42,48$ with multiplicities $8,16,12,48,18,24,1$, giving the sharper numerical bound $0.344036$.

Append **one such gadget per original clause** in the earlier articulation chain. This preserves the minimum raw count exactly, keeps newly printed scopes distinct, costs a factor of $49$ in the clause count and has bounded degree (each attachment adds at most $18$ incidences). The chance that any specified subset of $s$ gadgets all pass is at most $0.425^s$. As above, total raw loss at most $m/4$ requires at least $3m/4$ perfectly colored gadgets and has probability at most $`\exp[-mD_{\rm KL}(\mathop{\mathrm{Bern}}\nolimits(3/4)\,\|\,\mathop{\mathrm{Bern}}\nolimits(0.425))]`$. This applies on **every padded YES**, even to arbitrary globally coordinated covariant decoders and input- or witness-dependent phases on every allowed symbol of every clause. The latter phases may vary from row to row, but their magnitudes must still equal $`1/\sqrt3`$. The eight-site gadget admits a rainbow spanning tree, so its syndrome can be made exactly uniform while this stronger bound remains in force. On an unpadded instance (3) can be evaluated or bounded from the actual unsigned comparison cuts. No claim of uniform exponential suppression on *all* unpadded inputs with arbitrary complex local phases follows from the gadget.

The checker verifies the $48$ scopes, rigidity, minimum nonzero cut weight and numerical cap with rational arithmetic. On a smaller three-clause factor it checks the local transform identity against all direct conditional overlaps, including complex cases and all shifts, and compares the resulting maximum over translations against explicit readout probabilities. [Exact and finite controls](../experiments/syndrome_fidelity_of_native_minimum_join_readout.py)

### A bound without articulation points

Let the comparison graph be connected and let $h$ satisfy $`\mathrm{wt}(B^\top\sigma)\ge h\min(|\sigma|,n-|\sigma|)`$ for every raw cut. Fix $`0\lt t<\log_3(3/2)`$ and put $`a=3^{-t/2}`$, $`q=(2/3)3^t<1`$. A shift of the error has to cover its changed boundary sites in pairs, so $`\mathrm{wt}(\Delta)\ge |p+p'|/2`$. Write $`k=\mathrm{wt}(B^\top\sigma)`$. Among the other blocks at least $`\max(0,\mathrm{wt}(\Delta)-k)`$ have a nonzero shift. Their factors each have magnitude $1/3$. Therefore the entire product in the local transform is bounded by
```math
(2/3)^k 3^{-\max(0,\mathrm{wt}(\Delta)-k)}
   \le 3^{-t|p+p'|/2}\,q^k .
```
Use this inequality for every pair in the full-atom formula. Its normalized sum is the expectation over independent uniform $`p,p'\in V`$ of the sum over $`\sigma`$. The difference is a uniform even site subset, giving $`\mathbb E a^{|p+p'|}=((1+a)/2)^n+((1-a)/2)^n`$. Summing $q^k$ over cuts modulo complement with the expansion assumption gives at most $(1+q^h)^n$, by taking the lighter representative. Thus on the original instance every single word has probability at most
```math
\left[\left(\frac{1+a}{2}\right)^n+\left(\frac{1-a}{2}\right)^n\right](1+q^h)^n.
```
For example $3^t=9/8$ gives $q=3/4$, and $`h\ge13`$ makes the bound exponentially small uniformly over all allowed complex phases and covariant decoders. One can use the actual cut-weight enumerator $`\sum_\sigma q^{\mathrm{wt}(B^\top\sigma)}`$ in place of $(1+q^h)^n$. This estimates an individual atom or a list by a union bound. A low-loss event with exponentially many words has its actual list size to account for.
