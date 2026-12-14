# Simulating affine cubic Fourier moments by uniform three-edge hypergraphs

Iteration 17. Given any Boolean cubic f one can compile a homogeneous squarefree cubic H whose normalized fourth Walsh moment, multiplied by a known positive rational scale, approximates Z(f) to requested relative precision. The number of new variables is O(N+log(1/ε)) with a single selector. An alternative uses one selector per quadratic monomial and preserves bounded occurrence at any desired additive error rate in log Z per monomial. In particular the equivalent P versus NP target holds already on simple three-uniform hypergraphs of bounded maximum degree, using the stated gap-CSP theorem for the bounded-degree strengthening. The observable is the fourth moment of the sign of the parity of the induced edges. [General cubic reduction](cubic-fourier-accuracy.md) · [Rank distortion](quadratic-twist-moments.md)

## HF-GADGET. Four bits distinguish the two selector layers

Let H₀(a,b,c,d)=bcd+acd+abc and Q=bc. Then H₀+Q=c(a+b)(b+d), the product of three independent linear forms. The absolute unnormalized Walsh coefficients of H₀ have counts (0:6,4:8,8:2), and those of H₀+Q have counts (0:8,4:7,12:1). Thus A=Z(H₀)=5/32 and B=Z(H₀+Q)=11/32. The exact four-bit enumeration is enough to establish these constants. Three bits cannot give this effect: the only nonzero homogeneous cubic there is xyz, and every quadratic part is the quadratic part of a translate of xyz. Translations and affine phase summands leave Z invariant.

For comparison, a homogeneous trilinear H=x·π(y,z) and any Q depending only on (y,z) cannot have this strict increase. Fourier expansion in x makes the fourth moment a normalized count of additive quadruples lying in one fiber of π. Adding Q merely attaches signs to those very same quadruples. The unweighted positive count upper bounds the new value. Thus the four-bit gadget should not be inferred to obey a tripartition with the selector in a specified shore.

## HF-ONE. A single exact or approximate oracle call

Remove affine terms of f, writing f=C+q with homogeneous cubic and quadratic parts. On fresh four-bit groups z_i put
```math
       H(s,x,z)=C(x)+\sum_i H_0(z_i)+s\left(q(x)+\sum_i Q(z_i)\right).
```
It is homogeneous squarefree cubic. For any two real sign slices F_0,F_1 with normalized transforms, transforming in one selector gives
```math
     Z(H)=\frac18\left(Z_0+Z_1+
                 6\sum_\xi\widehat F_0(\xi)^2\widehat F_1(\xi)^2\right).
```
Here Z_0=Z(C)A^g and Z_1=Z(f)B^g for g groups. The mixed sum lies between zero and √(Z₀Z₁). Every Boolean phase on N bits has Z≥2^(−N). Thus with ρ=2^N(A/B)^g,
```math
               Z(f)\le\frac{8Z(H)}{B^g}
                    \le (1+6\sqrt\rho+\rho)Z(f).
```
For 0<ε≤1 choose g by integer comparisons to make ρ≤(ε/8)². The rescaled value then has at most ε relative overestimate. A single multiplicative approximation to H transfers to f with this controllable error. With log(1/ε)=O(N) one can also recover an exact value by rounding the rescaled exact answer, since 2^(2N)Z(f) is an integer for cubic f. All scale factors have polynomial bit length. N'=O(N) at constant relative slack, so the sublinear-exponent hardness of FA-ACCURACY persists (choose its original power parameter with strict asymptotic slack). The converse if P=NP is the same #P count and Stockmeyer theorem.

## HF-LOCAL. One selector per quadratic monomial

Write q=∑_{i=1}^m q_i with each q_i a single squarefree quadratic. Use independent selector bits s_i for the q_i and g private four-bit groups for each selector, attaching H₀+s_i Q on its groups. Every edge is a distinct triple; a selector is incident to just g+1 triples. A base variable has the same combined monomial occurrence as before, and each gadget bit has bounded occurrence. With m=0 the original homogeneous input needs no construction.

For a selector string s write F_s for its conditional sign phase including the gadgets, Z_s its fourth moment and Z_* for the all-ones layer. Walsh inversion on the m selector bits and Hölder at each remaining frequency give
```math
                         Z(H)\ge 2^{-3m}Z_*.
```
Indeed the fixed-layer transform is the signed sum of all 2^m full transforms over selector frequencies. Its fourth power is at most 2^(3m) times their fourth-power sum. For the upper bound the sum over selector frequencies imposes s_1+s_2+s_3+s_4=0 in the expansion. Bound each remaining mixed product by the product of the four fourth norms, then discard the zero-sum constraint from the nonnegative bound. This gives
```math
                   Z(H)\le 2^{-3m}\left(\sum_s Z_s^{1/4}\right)^4 .
```
If s has j zeros, its quadratic perturbation on the base variables has polar rank at most 2j. QT-SHIFT and independence of the four-bit groups give Z_s/Z_*≤(4(A/B)^g)^j. Since Z_*=Z(f)B^(gm),
```math
 Z(f)\ \le\ 2^{3m}B^{-gm}Z(H)\ \le\space
             Z(f)\big(1+(4(A/B)^g)^{1/4}\big)^{4m}.
```
At constant relative accuracy g=O(log(m+1)+log(1/ε)) suffices. At any fixed desired loss ηm in log₂Z, a constant g=g(η) suffices independently of m. This local construction controls both interference and selector degree.

Take the bounded-occurrence compiler from the gap-CSP construction. Its two promised cases have a known ratio at least 2^(γL) between their fourth-moment thresholds, with fixed γ>0, O(L) variables, O(L) quadratic monomials, and constant occurrence, where L counts constraints. Choose η so the HF-LOCAL loss is at most γL/4. The known positive scaling depends only on the constructed instance dimensions and g. After rescaling, yes and no thresholds remain separated by at least 2^(3γL/4). There are O(L) total vertices and bounded maximum degree. Hence some fixed c>0 and finite Δ suffice: a deterministic polytime two-sided estimate of Z(H) within factor 2^(cN) on every simple three-uniform hypergraph of maximum degree Δ would imply P=NP. Conversely P=NP supplies fixed-factor approximation even without the degree bound. This uses a bounded-degree constant-gap CSP source; neither this argument nor the single-selector transfer asserts the smallest possible Δ. [Local gap compiler](bounded-occurrence-fourier.md)

The [checker](../experiments/homogeneous_fourier_selector.py) verifies the Walsh histograms, actual one- and two-selector Fourier sums and both normalization inequalities. It also checks the layer estimate when different subsets of monomials disappear.
