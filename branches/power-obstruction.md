# A fixed block can first lose affine surjectivity on its second power

Iteration 10. A block is a finite Boolean map F. Its one-copy test asks whether F(z)+Lz takes every value for every binary linear L. The same question for t coupled copies permits an arbitrary linear map on all inputs. One missing output on any fixed power of a nonaffine block makes its coupled decision problem NP-complete. We show that one-copy testing fails even as a decision criterion for which side contains a fixed block. [Gadget and fixed-power formulation](singer-sat-interfaces.md)

## PO-LIFT. Realizing an affine blocking relation as a robust private block

Let X,Y be binary spaces, with dim Y=h. Suppose a relation R in X × Y has a nonempty row at every x and meets the graph of every affine map X → Y. There is a fixed map F from X × Z to Y with dim Z=2h+2 whose possible outputs at each x are exactly R(x). Moreover F(x,z)+Ax+Bz is onto for every pair of binary linear maps A,B.

Take K of order 2^(h+1). Inside Z=K² assign each y a separate K-line V_y through the origin. These lines intersect only at zero, and each has binary dimension h+1. For nonzero z in V_y with y in R(x), output y. At all other z return any designated element of R(x). Given target d, the graph condition supplies x with y=Ax+d in R(x). The restriction of B to V_y has nonzero kernel, so some nonzero z on that line gives Bz=0 and F(x,z)=y. Both the realization and the perturbation assertion follow. This argument only needs row-specific disjoint nonzero subspaces, and uses a common collection to reduce the private dimension.

## PO-TWO. One robust block with an incompatible self-coupling

An elementary existence proof takes X=Y to be the seven-bit space, fix a nonzero e, and put T(x,y)=(y,x+e). Its orbits all have length four. On each orbit color points alternately red and blue, choosing the phase independently and fairly. There is a choice of phases for which every row and every graph of an affine map X → Y contains a red point.

Indeed each such set has 128 points. If it contains adjacent orbit points it necessarily meets both colors. Otherwise each orbit supplies at most two points of the same phase, so at least 64 independent orbit choices occur. The probability the set is entirely blue is at most 2^(-64). There are 2^56 affine maps and 128 rows. Their sum of failure probabilities is strictly below one. To specify a single fixed table unambiguously, order orbit representatives lexicographically and use the lexicographically first successful phase vector. It exists by the bound and can be obtained by finite deterministic enumeration or conditional expectations. No search over these tables is required by the reduction on its growing inputs. This use of a prescribed order-four symmetry is distinct from the existence of ordinary affine dispersers. [Related affine dispersers](https://doi.org/10.1137/110826254)

Apply PO-LIFT to the red relation. The resulting fixed F has 23 input bits and seven output bits. Every one-copy affine perturbation is onto. Yet the two-copy system
$$
                 F(x,z)=y,\qquad F(y,w)=x+e
$$
has no solution. The two required red points are consecutive in one T-orbit. The homogeneous part of this coupling does have some attainable target, as every map has nonempty image. The one-copy condition implies F is nonlinear, since an affine map could be cancelled. The fixed-power obstruction and elementary Boolean gate construction therefore show that direct powers of this very F with arbitrary affine coupling have NP-complete feasibility. The argument does not bound F's algebraic degree by two. The example distinguishes a fixed local affine test from a compositional certificate for a fixed block.

## PO-FIVE. An explicit five-output block from a hyperbolic quadric

The coloring has a smaller construction requiring no search. Use four-bit payloads $u,v$, one mode bit on each side, $\delta(u)=[u=0]$, and $q(v)=v_1v_2+v_3v_4$. Define the red relation on two five-bit words by
$$
 R((u,s),(v,t))=
 \begin{cases}
 [\delta(u)\ne q(v)]&s=t,\\
 [\delta(v)=q(u)]&s\ne t .
 \end{cases}
$$
It changes color under $((u,s),(v,t))\mapsto((v,t),(u,s+1))$ pointwise. Its rows are nonempty because q takes both values.

On any affine hyperplane H of the four-bit payload space, the zero set of q is neither empty nor an affine flat. The restricted polar has rank two. The two hyperplanes with a prescribed normal are $B(a,u)=b$ for $a\ne0$, with B the nonsingular polar of q. Completing the square in the Walsh sum gives
$$
 \sum_{u\in H}(-1)^{q(u)}=\tfrac12\big(4+(-1)^{b+q(a)}4\big).
$$
The zero set thus has size six or four. Six is not a power of two. Four would be an affine hyperplane inside H if it were a flat, making the restricted function affine in conflict with its rank-two polar. On the full payload space the zero set has ten points and is also nonflat.

Consider any affine graph from $(u,s)$ to $(v,t)$. If $s\ne t$ anywhere, fix that s. Its unequal-mode inputs on that slice form an affine hyperplane or the full payload space. If none were red, the zero set of q there would have to equal the inverse image of $v=0$ under the specified affine function $v=v(u,s)$: the equality $\delta(v)=q(u)$ would fail everywhere. Such an inverse image is empty or a flat, contradicting the preceding count. If the graph always preserves the mode, fix $s=0$. An entirely blue graph would imply $\delta(u)=q(v(u,0))$ for every u. Under a singular linear part the right hand weight is even; under an invertible one it is six. It cannot have weight one. This proves blocking for all graphs, including the affine perturbations mixing mode and payload bits.

PO-LIFT now gives a fully specified table on **17 inputs and five outputs** with no one-copy hole and a two-copy hole. One may index slopes by five-bit field elements embedded as binary vectors in a six-bit field, use the least allowed output in each row as its designated value and use any specified polynomial basis. The resulting block presents an unconditional fixed NP-complete coupling family passing the exhaustive one-copy surjectivity criterion. This construction gives an explicit bound without establishing minimality.

## PO-MIX. Three output bits for two different block types

On the eight-element space take predicates f,g of weights one and three. Put R(x,y)=[f(x)≠g(y)] and S(y,x)=[g(y)=f(x)]. Both have nonempty rows. Against a graph y=Ax+b, R could miss it only if f=g∘(A+b). For singular A the composed weight is even, and for invertible A it is three. Both rule out weight one. In the reverse direction S could miss a graph x=By+c only if g=1+f∘(B+c), whose weight is even or seven. Thus PO-LIFT gives two one-copy-robust three-output types whose joint instance F(x,z)=y, G(y,w)=x is inconsistent. This uses two types. The seven-output construction uses one.

The [checker](../experiments/power_obstruction.py) exhausts all affine graphs on three bits for the two-type example. It verifies the spread and kernel argument on every two-bit-output private linear map, all 30 hyperplane restrictions of the explicit four-bit quadric, the order-four orbit law, and the seven-bit union bound. The existence of the seven-bit coloring follows analytically. Enumerating all seven-bit affine maps is unnecessary.
