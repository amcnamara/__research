# A balanced decision of large rank in every affine basis

On an explicit infinite family of proper 3-CNF templates, changing one literal sign per input bit specifies a uniquely witnessed or unsatisfiable instance. Exactly half of the sign words give a witness. Every invertible affine change of the sign coordinates and every cut whose smaller side has $k$ bits require real signed decision rank at least $2^k/9$. A bounded predictor with uniform-input error $`\eta<1/2`$ requires rank at least $`(1-2\eta)^4 2^k/9`$. A polynomial-time nonlinear permutation reduces the same decision to a single linear form. This rules out a transfer from all-affine decision rank to general deterministic circuit size, already on a restriction with a polynomial-time witness constructor. The earlier grid counterexample allowed changes of coordinate order and collapsed under four linear layers. [Grid decision](four-reversible-layers-erase-all-balanced-grid-ranks.md) · [Grid gate budgets](gate-budgets-for-recoding-ordered-grid-decisions.md)

## The decision and its two coordinate systems

Let $`K=\mathbb F_{2^n}`$, $`n\ge4`$, $`3\nmid n`$. Set $`f(x)=\mathop{\mathrm{Tr}}\nolimits_{K/\mathbb F_2}(x^7)`$ and $`S(x)=(-1)^{f(x)}`$. Since 2 has order 3 modulo 7, seventh powering permutes $K$. Its inverse takes $y$ to $y^e$ for the positive representative $`e=7^{-1}\bmod(2^n-1)`$. Both maps fix zero. The absolute trace is a nonzero linear form since the trace polynomial is nonzero and has degree less than the field order. Thus $f$ is exactly balanced. In coordinates $y=x^7$ its sign factors across every cut. Its acceptance table has real rank at most two.

One uniform binary realization takes $`n=4\cdot5^j`$ with $`j\ge0`$ and polynomial basis modulo $`\sum_{i=0}^4X^{i5^j}`$. This is the cyclotomic polynomial of order $`5^{j+1}`$. The order of 2 modulo 5 is 4 and $`v_5(2^{4\cdot5^j}-1)=j+1`$ by the binomial formula and induction from $2^4-1=15$. The order modulo $`5^{j+1}`$ is therefore $`4\cdot5^j`$. Frobenius has one orbit on the primitive roots, proving irreducibility over $`\mathbb F_2`$. Schoolbook multiplication and binary powering give polynomial-time computations in both directions. A clean reversible circuit can copy the computed image, uncompute its scratch, swap registers and erase the original using the inverse. [Field and signed-instance implementation](../experiments/affine_cuts_of_seventh_power_trace.py)

## A fourth moment on each pair of affine subspaces

Write $`D_a f(x)=f(x+a)+f(x)`$. For fixed $a,b$, the second derivative is affine in $x$. Expanding the three factors $x,x^2,x^4$, its linear part is
```math
 \mathop{\mathrm{Tr}}\nolimits\big[x(a^2b^4+a^4b^2)+x^2(ab^4+a^4b)+x^4(ab^2+a^2b)\big]
 =\mathop{\mathrm{Tr}}\nolimits(L_a(b)x).
```
Frobenius invariance gives
```math
 L_a(b)^4=a^8 b^{16}+(a^{16}+a^2)b^8+(a^8+a)b^2+a^2b. \qquad (1)
```
For nonzero $a$ this is a nonzero linearized polynomial of degree 16, so its binary kernel has dimension at most four. It contains $a$ since $`D_aD_a f=0`$. The derivative radical for this particular trace monomial, including its exact distribution, is known. Here its intersection with a prescribed column subspace controls a singular moment on each cut. [Gao, Kan, Li, Xu and Wang, arXiv:2309.11229v1, Theorem 6 and Table 3](https://arxiv.org/abs/2309.11229v1)

Let $U,V$ be disjoint linear subspaces, $`W=U\oplus V`$ of codimension $c$, and $`k=\dim U\le l=\dim V`$. Allow any offset $t$. For the matrix $`A_{u,v}=S(t+u+v)`$ define
```math
 p=\frac{\mathop{\mathrm{tr}}\nolimits((AA^{\mathsf T})^2)}{(|U|\,|V|)^2}.
```
Expansion over two independent row and column indices gives
```math
 p=\mathbb E_{a\in U,\ b\in V,\ x\in t+W}(-1)^{D_aD_b f(x)}. \qquad (2)
```
Indeed $a,b$ are the two differences and the first row and column give the independent uniform $x$. Character orthogonality kills every inner mean unless $`L_a(b)\in W^\perp`$ for the nondegenerate pairing $`\mathop{\mathrm{Tr}}\nolimits(xy)`$. For $`a\ne0`$, $`L_a^{-1}(W^\perp)`$ has dimension at most $c+4$. It contains the nonzero $`a\in U`$ outside $V$, so at most $`2^{c+3}`$ elements lie in $V$. The remaining signs have absolute value at most one. Including $a=0$ proves
```math
 p\le 2^{-k}+(1-2^{-k})\min(1,2^{c+3-l})=:p_{c,k,l}. \qquad (3)
```

If $T$ is the expected sign of a predictor on this coset, $`|T_{uv}|\le1`$. Write $`R=\mathop{\mathrm{rank}}\nolimits_{\mathbb R} T`$. Its uniform-input advantage has the bound
```math
 1-2\eta=\frac{\langle A,T\rangle}{|U|\,|V|}
 \le \frac{\|A\|_{S_4}\|T\|_{S_{4/3}}}{|U|\,|V|}
 \le (pR)^{1/4}. \qquad (4)
```
The second inequality follows from Hölder on the $R$ singular values of $T$ and $`\|T\|_F\le\sqrt{|U|\,|V|}`$. For an acceptance-probability table of rank $r$, the signed table has rank at most $r+1$. Full-domain affine coordinate permutations give arbitrary complementary $U,V$, hence $c=0$. Equation (3) gives $`p\le9\,2^{-k}`$, and $`p\le2^{-k}(1+8\,2^{k-l})`$. For an exact decision with $l-k$ tending to infinity, the guaranteed rank divided by the row count tends to one. Every coordinate order has a middle prefix. Every tree of maximum degree three with coordinates at its leaves has an edge with both sides of size at least $n/3$, by the leaf-weight centroid argument.

## The algebraic degree and the number of nonlinear gates

For any quadratic Boolean decision $q$, its polar form is alternating. If it is nonzero, choose $u,v$ with polar value 1, complete to a basis, and replace each remaining $w$ by $w+B(v,w)u+B(u,w)v$. Recurse in the orthogonal complement until only the radical remains. In the resulting coordinates $q$ is a constant plus a linear form plus a sum of products of disjoint consecutive pairs. At every prefix only one product can cross, giving signed rank at most two. Thus degree three is the first degree at which the exponential balanced-cut property can hold for arbitrarily large input lengths. Our trace has degree at most three from its three linear Frobenius factors, and the exponential lower bound forces degree three on all sufficiently large members.

Suppose an $n$-bit bijective preprocessor is computed by a Boolean circuit with arbitrary affine gates and $g$ binary AND gates. In topological order expose one operand of each AND. At that point every computed wire is affine on the current input cell. Either answer makes the new product affine there. Each nonempty leaf of the resulting partition has codimension at most $g$ and maps by an affine bijection onto an affine output cell $t'+W'$ of the same dimension. This applies to circuits with fixed initialized scratch and only the $n$ designated output bits read.

For any balanced output cut $`A\oplus B`$, further partition $t'+W'$ into cosets of $`(W'\cap A)\oplus(W'\cap B)`$. They are genuine Cartesian products of two sets of output indices. Their respective dimensions are at least $`\dim A-g,\dim B-g`$, and their total codimension is at most $2g$. Pulling each of these products back through the affine bijection gives independent input directions to which (3) applies. Restriction to each output submatrix preserves the rank bound $R$. Averaging (4) over the cells yields
```math
 1-2\eta\ \le\space
 \big[R(2^{-n/3+g}+8\,2^{-n/2+3g})\big]^{1/4}. \qquad (5)
```
This even permits a different cut and bounded rank-$`R`$ predictor on each AND transcript. At fixed positive advantage, polynomial $R$ requires $`g\ge n/6-O(\log n)`$. For $`g>n/6`$ the assertion is immediate, while for $`g\le n/6`$ the first summand times $R$ is exponentially small.

This linear order is attained for the **forward Boolean circuit computing the bijection**. On the explicit degrees $`4\mid n`$, view $K$ over $`\mathbb F_{16}`$. Randriambololona's Theorem 6.4 gives a bilinear algorithm of length at most $(3+o(1))n/4$ for multiplication over this fixed base. Each scalar product costs at most 16 binary ANDs, and every linear operation over $`\mathbb F_{16}`$ is binary linear. Frobenius squarings are linear, so two such multiplications produce $x^7$ in at most $(24+o(1))n$ binary ANDs. The linear-count comparison is an existence bound on forward circuits. The explicit schoolbook permutation and inverse above give uniform polynomial-time implementations. [Randriambololona, *Journal of Complexity* (2012), Theorem 6.4](https://arxiv.org/abs/1107.0336)

A related exact test concerns computing $f$ as one output bit. If $f$ is affine on $t+W$ with $`\dim W=h>0`$, then for nonzero $`a\in W`$ all $`b\in W`$ satisfy $`L_a(b)\in W^\perp`$. The dimension of $`L_a(W)`$ is at least $h-4$. Thus $`h\le(n+4)/2`$, and any exact affine/AND circuit for the bit has $`g\ge n/2-2`$ by the same leaf argument. For even $n$, $f=0$ on $`\mathbb F_{2^{n/2}}`$ because each subfield conjugate occurs twice in the absolute trace. This gives an affine restriction of dimension $n/2$.

## Signed 3-CNF and finite checks

With basis $`1,X,\ldots,X^{n-1}`$, expand $x x^2 x^4$ and use the traces of $`X^{i+2j+4k}`$. Collapse repeated variable powers by Boolean idempotence and cancel equal monomials modulo two. There are at most $n^3$ surviving terms. A fixed proper 3-CNF computes their ANDs and XORs. Seven rows fix three distinct pad bits to zero. Each varying input sign appears once, on a single literal with two zero pads. An AND takes three rows, an XOR takes four, and the last row requires output one. Every row uses three distinct names. All auxiliary assignments are forced once the input signs are supplied, so the accepted instances have exactly one witness. Forward propagation returns it in polynomial time. [Proper 3-CNF gates](../experiments/pinned_gate_sign_cnf.py)

The executable checks compare (1) to literal derivatives on 66,512 direction pairs in degrees 4, 5 and 8. Direct singular moments and real ranks were computed on all 560 complementary $2+2$ splits and all 9,920 complementary $2+3$ splits. The largest observed moments are $5/8$ and $7/16$, respectively. Equation (3) certifies half-cut exact ranks at least 114 and 125,099,989,649,181 at degrees 20 and 100. The latter bound uses all bases analytically. Sixty-four degree-100 field computations check the derivative and inverse. There are 126 affine product cells after explicit nonlinear gates, 4,096 checked product extensions, 32,768 normal-form comparisons across all 2,048 four-variable quadratics, and 328 signed formulas with 233,496 literal rows. The checker also verifies 1,044 words in the constant subfields. [Reproducible finite tests](../experiments/check_affine_cuts_of_seventh_power_trace.py)

A route from an NP decision lower bound to $`\mathrm P\ne\mathrm{NP}`$ needs a bound on a resource required by every polynomial-time decider. Affine-basis cut rank and its uniform-error version take exponential values on this polynomial-time restriction. Counting nonlinear gates repairs the comparison through a linear budget on this family. The transfer to general polynomial-size SAT circuits remains open.
