# The optimal rank-product exponent in the symmetric singlet grouping

Iteration 19. For λ binary swaps the two-dimensional single-lane algebra in Anthropic’s condensed construction admits λ+1 rational pieces with worst product of row and column ranks
```math
                     2^{(3.47744688+o(1))\lambda}.
```
The exact exponent is the entropy expression below. No decomposition confined to the same symmetric algebra has a better exponent, even with arbitrarily many signed pieces. The condensed construction states the upper bound 12^λ, whose base-two exponent is 3.58496. The full manuscript already uses a more powerful algebra in Appendix B and obtains the stronger worst combined bit cost (2√2+o(1))λ. The result here explains the optimum and loss of the particular singlet representation. It gives no better general SAT running time than the manuscript. [Condensed method, revision 16a5ce4](https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth) · [Full manuscript, Definition 7 and Appendix B](https://hexagonmath.org/pdf/2610.00577)

## SF-LANES. Four rational directions

Write S(x,y,u,v)=[x=v][y=u] and I(x,y,u,v)=[x=u][y=v] on four bits. In the row flattening (xy)|(uv), use R₀=(I+S)/2 and R₁=(I−S)/2. These are complementary projectors of ranks three and one. In the column flattening (xu)|(yv), use C₀=I/2 and C₁=S−I/2. The first is projection onto the scalar two-by-two matrices under vectorization. The second is transposition on the traceless space and zero on the scalar space. They have complementary domains and images of dimensions one and three. All calculations take place over the rationals. The changes of coordinates are
```math
      2C_0=R_0+R_1,\qquad 2C_1=R_0-3R_1,\qquad S=R_0-R_1=C_0+C_1 .
```

Put W=span(I,S). For V=Sym^λ(W) inside W^⊗λ, let a row shell k be the sum over all words having k factors R₁ and λ−k factors R₀. Its rank is w_k=binom(λ,k)3^(λ−k). A column shell t, using C instead, has rank w_(λ−t). In its own flattening, the rank of any member of V is exactly the sum of the weights of its nonzero shells. The tensor products act invertibly on disjoint summands for their respective types and have disjoint kernels' complements. This observation allows arbitrary signed coefficients. Under the symmetric-algebra identification a shell equals binom(λ,k) times the monomial, with the same nonzero support.

## SF-FLAGS. An exact finite prescription from the two directions

Write D=λ+1. Sort the row shells by increasing weight and let U_i be the span of the cheapest i. Define V_j by sorting the column shells the same way. Ties may be peeled from either end of the remaining interval. Log concavity of the binomial times a geometric weight ensures each set of remaining shell indices is a single interval.

The flags satisfy dim(U_i∩V_j)=max(0,i+j−D). To see this, represent a linear functional on the symmetric tensors by its degree-λ homogeneous polynomial P(z)=ℓ(z^⊗λ) on W. Its coefficients in row coordinates are the values of ℓ on row shells. Being zero on the i cheap shells requires divisibility by powers of the two row coordinate functions of total degree i, since those shells are exactly a prefix and suffix of the row index interval. The column conditions likewise give two factors of total degree j. All four linear forms have distinct projective zeros by the displayed change of basis. Their product divides P, and the remaining space of possible P has dimension max(0,D−i−j). This is the annihilator of U_i+V_j and proves the formula for intersections, including the zero- and full-dimensional cases.

For i from 1 to D construct the line E_i=U_i∩V_(D+1−i) by rational elimination. Its nonzero vectors avoid U_(i−1), so one vector per line is a basis. Decompose S^⊗λ in this basis. With b_i the ith least row weight (the column list is the same), the product of the two ranks on each piece is bounded by
```math
        \left(\sum_{h\le i}b_h\right)\left(\sum_{h\le D+1-i}b_h\right)
             \le D^2 b_i b_{D+1-i}.
```

Conversely take any decomposition of S^⊗λ into members of V. For each i the annihilator of U_(i−1)+V_(D−i) is one-dimensional. Its degree-λ polynomial is the product of all four required coordinate powers. Its evaluation at the single-lane S is nonzero because both coordinates of S in *each* basis are nonzero. Thus some summand lies outside both cheap subspaces. Its two ranks are at least b_i and b_(D+1−i). In particular the optimum worst product over every possible number of pieces lies between max_i b_i b_(D+1−i) and D² times that quantity. The lower bound also proves that every coefficient in the constructed basis expansion of the swap is nonzero. This is an exact polynomial-factor characterization at every λ.

The flag argument applies to any two-dimensional local tensor space with two bases having disjoint input and output support in their respective flattenings and four distinct projective coordinate zeros. For unequal multiplicities the two lists of shell weights can differ. The finite bounds then use b_i^(row)b_(D+1−i)^(column). Any tensor power of a local vector with four nonzero coordinates satisfies the lower bound. A specified vector on a coordinate axis is an exception and can already have small rank.

## SF-RATE. Where the optimum lies

For x∈[0,1] put f(x)=H₂(x)+(1−x)log₂3. Uniformly in k, λ⁻¹ log₂ w_k=f(k/λ)+O(log(λ+1)/λ), by elementary binomial bounds. Let Q(u) be the increasing quantile of f on a uniform unit interval, with endpoints defined by the minimum and maximum. The function f is continuous and strictly concave and its level sets have zero measure. Its sorted discrete values converge uniformly to Q as the grid fills the interval. More explicitly the distribution functions converge at every level since the superlevel sets are intervals and their grid masses differ from their lengths by O(1/λ). Continuity of the increasing inverse on the compact range yields the stated uniform convergence, including endpoints.

A quantitative coupling pairs a uniform real u with min(λ,floor((λ+1)u)) on the discrete grid. The normalized coordinates differ by at most 1/λ; binary entropy changes by O(log(λ+1)/λ) at that distance, including near endpoints. Ordering two coupled lists within a common additive error preserves that error for their quantiles. Evaluating each sorted shell at the midpoint of its probability cell shows that the two opposite indices have complementary quantiles, with O(log(λ+1)) total error in the unnormalized logarithms. Thus the asymptotic optimum above has polynomial multiplicative slack.

The length of {f≥a} is concave as a function of a in the range of f. Interpolating any two superlevel intervals gives an interval contained in the superlevel set at the corresponding interpolated height, by concavity of f. Hence the distribution function of f is convex and its increasing inverse Q is concave. Therefore Q(u)+Q(1−u) is maximized at 1/2. The median superlevel interval has length 1/2 and both endpoints are interior, since f(0)=log₂3<f(1/2) and f(1/4)>f(3/4). Its left endpoint a uniquely satisfies f(a)=f(a+1/2), with 0<a<1/4. Consequently the limiting exponent of the worst product is exactly
```math
      2 f(a),\qquad a\simeq0.03204652688,\quad
      f(a)\simeq1.73872343728,\quad 2^{2f(a)}\simeq11.13822066.
```
The symbolic formula supplies the exact statement; for example strict improvement below 12 can also be seen since f(a+1/2)<f(1/2)=1+log₂(3)/2.

## SF-COST. Exact contraction interface and remaining asymptotic gap

The coordinate change in degree λ has polynomially many rational entries of O(λ+log(λ+1)) bits after scaling by a common 2^λ and accounting for shell normalizations. Determinants, lines and the final basis solve have polynomial bit length by Hadamard’s inequality, including a repeated solve using the line representatives. For every nonzero shell, index its image/domain basis by the subset and the local rank-one label at its populated sites. A rational rank factorization of each of the four fixed single-lane matrices has constant-size entries. Multiplying the selected local factors gives row and column factorizations of the exact sizes counted above. A subset and its local labels can be indexed by elementary binomial arithmetic; unused binary codes receive zero. Coefficient denominators come only from polynomially many shell and basis entries and the fixed single-lane factors to power λ. One common positive integer of polynomial bit length clears them in all pieces and both factorizations (use its square if clearing both factors). This gives the scaled integral reconstruction required by Definition 7. Padding adds at most two bits to the combined ranks. Exact symbolic integers retain signed cancellations. If approximate pieces replace them, a separate forward-error bound on the complete sum is necessary.

The [checker](../experiments/swap_shell_flags.py) reconstructs the target on the opposite flags for λ through 14 and checks both physical matrix ranks of every basis vector through three lanes. At λ=1,200 the finite estimates for log₂(product)/λ from the shell bounds alone are 3.46836 and 3.48541.

Appendix B of the original manuscript provides the stronger general combined-bit bound above using a different expansion. Sra's November 25, 2026 preprint, Theorem 1.1, conditional on the OpenAI Euclidean price theorem and Khoruzhii’s integral crossing construction, gives partial-transpose rank N^(√2+o(1)) for the square crossing of side N over every field. In particular a polynomial-in-λ number of pieces with worst product at most 2^(cλ) can be split on the cheaper side in each piece, giving partial-transpose rank at most poly(λ)2^(cλ/2), N=2^λ. Thus c≥2√2 asymptotically under the stated price dependency. The unpromised crossing already has a sharp asymptotic benchmark and the singlet algebra has a strictly higher limit. Reading an arbitrary Boolean formula must now supply useful support information or reduce the subsequent contraction cost to improve the primary SAT target. [Anthropic, Appendix B](https://hexagonmath.org/pdf/2610.00577) · [Sra, Theorem 1.1 and dependencies](https://hexagonmath.org/pdf/2611.01066v1) · [Khoruzhii’s crossing construction](https://lemmata.iol.berlin/crossing-decomposition)
