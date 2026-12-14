# What can a defect polynomial reveal about SAT?

## Source and running-time ledger

EXT-ETH. OpenAI's *The Exponential Time Hypothesis is False*, dated October 17 and revised October 25, 2026, Theorem 1.1, gives a deterministic exact counting algorithm for each fixed clause width $`k\ge2`$. For $`n\ge20`$ declared variables and $m$ clauses it uses polynomial space and $`(n+m)^{O_k(1)}2^{O_k(n\log\log n/\sqrt{\log n})}`$ bit operations. For $`m\le Dn`$ with $D$ fixed the exponent improves to $`O_{k,D}(n/\sqrt{\log n})`$. Status is EXTERNAL-PREPRINT. We use the revised manuscript provisionally. This project has neither audited its proof nor established independent review of the full bound. [Authors' manuscript, Theorem 1.1 and §2](https://github.com/openai/math/blob/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex)

In the interpolation route, low-degree occurrence-specific linear forms become local within groups after fixing shared measurements at selected points. Taylor coefficients recover the target at zero. For the bounded-occurrence three-literal overview, at replacement degree $R$ and $Q$ sites, put $`q=\lfloor3nR/Q\rfloor`$. Up to polynomial overhead, the three costs multiply:

| Operation | Bound |
|---|---|
| Finite differences for truncated Taylor coefficients | $`\sum_{j=0}^{\min(q,n)}2^j\binom{n}{j}`$ |
| Enumerating shared measurement values | $`(2D_0+1)^{2\tau n}`$, with measurement range parameter $`D_0`$ and row count bounded by $`2\tau n`$ |
| Enumerating one local group | $`2^{2n/r}`$ for $r$ groups |

In the general layout $`q=\lfloor dR/Q\rfloor`$ for total degree bound $d$. Rational arithmetic, interpolation, and streaming these sums have polynomial overhead under the source's parameter and bit bounds. Extending the Hermite route to arbitrary fixed-width formulas incurs preprocessing and branching costs and gives exponent $`O_k(n(\log\log n)^2/\sqrt{\log n})`$. The sharper main bounds come from the separate tensor contraction in Appendix D. A one-bit readout alone changes none of the three enumerations in the table. [Manuscript, sections 2.8 and 3, and Appendix D](https://raw.githubusercontent.com/openai/math/main/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/main_full_version.tex)

## An exact collision at prescribed positive rational activities

Consider the alternative deformation $`Z_F(T)=\sum_x T^{v_F(x)}`$, where $`v_F(x)`$ counts violated clauses with their listed multiplicities. Its coefficients are nonnegative integers and its constant coefficient decides satisfiability. Can a small fixed collection of local evaluations reveal just the sign of that coefficient?

**B-JET.** Prescribe a nonempty finite list of reduced positive rationals $`t_i=p_i/q_i`$ and positive multiplicities $`J_i`$. There are two width-at-most-three CNFs $F,G$, with the same numbers of variables and clauses, such that $F$ is satisfiable, $G$ is unsatisfiable, and
```math
 \prod_i (p_i-q_iT)^{J_i}\mid Z_F(T)-Z_G(T).
```
Thus at each distinct site the Taylor coefficients of orders zero through $`J_i-1`$ agree. They use $`O(\sum_i J_i\log(2+p_i+q_i))`$ variables and clauses. Binary indexing of variables adds a logarithmic factor to the encoding length. This is a project derivation, with no external theorem dependency or priority claim.

### A product of signed differences

A two-terminal gadget has weight $A(T)$ at any fixed equal pair of endpoint bits, and $B(T)$ at any fixed unequal pair, after summing internal assignments. In series the transfer matrices have common eigenvectors $(1,1),(1,-1)$, so the signed weight $A-B$ multiplies. This applies even when gadgets share additional control variables, provided these are fixed until after multiplying. After summing the controls within a block, disjoint blocks may be joined in series.

An inversion-symmetric bond can charge one violation on a particular terminal orientation and a single local literal value using one ternary clause that forbids the specified three bits. A charge on both equal orientations or both unequal orientations uses two clauses. A charge independent of local bits uses binary clauses. These charges add as integers.

### Compiling a deterministic circuit into these weights

Let a triple of signed bits be constrained to have exactly one true literal. For each forbidden truth pattern $`c\in\{000,011,101,110,111\}`$, include the ordinary ternary clause blocking $c$. In the path also install a distinct bond which charges the number of coordinates at which the actual tuple $s$ differs from $c$ if the endpoints are unequal, and zero if equal. That bond uses six ternary clauses, two per coordinate. Its signed weight is $`1-T^{d_H(s,c)}`$.

If the triple is illegal, the bond indexed by $s$ annihilates the signed weight at every $T$, and the ordinary clause rules out any ground assignment. For a legal tuple, the distances to the five forbidden patterns are $1,1,1,2,3$ in some order. The product of their signed weights is always
```math
 K(T)=(1-T)^3(1-T^2)(1-T^3).
```
At $T=0$ every bond on a legal assignment forces its endpoints equal. This constant product on the legal orbit is the reason to use exact-one gates.

Any AND/NOT circuit has a linear-size encoding via exact-one triples with a unique extension for every input. A negation is a signed wire. For an AND $z=xy$, introduce fresh $u,v,w$ and require exact-one on $`(z,\neg x,u),(z,\neg y,v),(u,v,w)`$. The first two impose $u=x-z,v=y-z$ and prohibit a negative value. The third imposes $`u+v\le1`$ and fixes $w$. These force $z=xy$, including when both inputs are true. Fixed constants in a comparator can be simplified before encoding, and a constant payload charge can be placed directly.

### Installing one prescribed root

Take $`b=\lceil\log_2(p+q)\rceil`$ private selector bits representing $`0\le s<2^b`$. Use $O(b)$ gates to compare $s$ with $p,p+q$, by the usual left-to-right prefix comparison with a fixed binary word. Implement the resulting circuit with $h=O(b)$ exact-one triples. The last bond has charges $`E_0(s)`$ at equal terminals and $`E_1(s)=1`$ at unequal terminals:

| Range | Number of selectors | $`E_0`$ |
|---|---|---|
| $`s\lt p`$ | $p$ | 0 |
| $`p\le s\lt p+q`$ | $q$ | 2 |
| $`s\ge p+q`$ | $2^b-p-q$ | 1 |

In fact $`E_0=[s\ge p]+[p\le s\lt p+q]`$, so two Boolean output wires suffice. For fixed valid wires, the signed path weight is $`K^h(T)(T^{E_0(s)}-T)`$; all invalid wire assignments contribute zero to the difference. Summing and using unique extension yields
```math
 A-B=K(T)^h(1-T)(p-qT),\qquad (A(0),B(0))=(p,0).
```
The latter identity also follows directly from the ordinary blocking clauses and the zero-energy equality bonds.

Concatenate $`J_i`$ independent copies of the block for each site. Close the path with a final parity bond, enforcing equality in $F$ and inequality in $G$ at zero at a cost of one unit when violated. Both versions have two binary clauses. Taking the trace of the respective transfer products gives
```math
 Z_F-Z_G=2(1-T)\prod_i [K(T)^{h_i}(1-T)(p_i-q_iT)]^{J_i}.
```
The two ground counts are $`2\prod_i p_i^{J_i}`$ and zero. All gates, bonds and closures have constant cost per local operation.

### Which readouts survive?

The theorem concerns data obtained solely from these scalar defect-polynomial jets. It accommodates arbitrary decoding of the jet values. Formula inspection, multivariate marking and the manuscript's occurrence-level deformation have additional information. The witnesses grow with the sites' bit lengths. A size-aware decoder can choose $`t=2^{-(n+1)}`$, for which $`0\le Z_F(t)-Z_F(0)\le1/2`$, and recover the exact ground count by taking the floor. The unsolved cost lies in efficient evaluation to sufficient precision. For exact rational arithmetic the denominator has $O(mn)$ bits here. Additive error strictly below $1/4$ suffices for SAT decision by threshold $3/4$. An efficient constant-additive-error evaluation of this family on arbitrary 3-CNFs would imply P = NP.

In particular, the construction precludes any fixed nonadaptive collection of short positive rational activities and jets from working on all formulas. For a schedule indexed by size, take the constructed pair if it fits the designated input budget and pad by the same unused declared variables where appropriate. Size-dependent high-precision activities and schedules with total multiplicity comparable to the degree require a separate analysis. The ground-counting sample near zero shows why an unconstrained point-query lower bound would be false.

**Verification.** The script in [experiments/deformation_jets.py](../experiments/deformation_jets.py) checks both transfer entries at zero and the entire signed polynomial identity for $p/q=2,1/2$. It evaluates the blocking clauses directly and sums over control assignments and path transitions. Interpolation uniqueness on more integer points than the degree bound makes this an exact identity check for these two blocks. The argument above treats arbitrary positive rational activities and multiplicities.

## Generalization to algebraic sites

**B-POLY.** The same compiler realizes an arbitrary integer polynomial obstruction. Given a nonzero $`P\in\mathbb{Z}[T]`$ with $`P(0)\ne0`$, there exist width-three CNFs of opposite satisfiability whose defect polynomial difference is divisible by $P$. More precisely, change the sign of $P$ to give it positive constant term. Put $D(T)=(1-T)P(T)$, and split $D=D^+-D^-$ into its nonnegative coefficient parts. Both parts have the same total coefficient mass $L$ since $D(1)=0$. Only $D^+$ has a constant coefficient. With $`d=\deg D`$ the construction has $`O(d\log(2+L))`$ variables and clauses.

Use a selector of $`b=\lceil\log_2 L\rceil`$ bits. Add the same $(2^b-L)T^d$ to both parts. Sort each resulting exponent multiset separately and define $`E_0(s),E_1(s)`$ to be the exponent in the respective zero-indexed position $s$. For each $`1\le j\le d`$, the indicator $`[E_i(s)\ge j]`$ is a comparison to a fixed cumulative coefficient sum and takes $O(1+b)$ gates. The unary sum of these flags is the charge on that side of the terminal bond. Each flagged charge is implemented by two ternary clauses, and a constant flag costs at most two binary clauses. The same exact-one compiler gives signed difference $K^h D$ and ground weights $(P(0),0)$. The final closing bond gives the two formula counts at zero and multiplies the difference by $2(1-T)$. This also covers $b=0$ by interpreting threshold comparisons as constants.

For arbitrary finitely many nonzero algebraic evaluation sites, apply the construction separately to their integer minimal polynomials and concatenate the blocks with the desired multiplicities. Any decoder based solely on these exact samples and jets can receive the same data on opposite SAT answers. At a transcendental site exact values distinguish all distinct integer polynomials, while their finite representations and evaluation costs remain separate questions. For rational sites, the preceding specialized construction gives the sharper per-block size bound directly.

## A single fixed rational site after formula preprocessing

**B-POWER.** Fix a rational $`r>0`$ with $`r\ne1`$. A single exact evaluation at $r$ on a polynomial-size width-three CNF derived from the input recovers its complete solution count in polynomial bit overhead. For $`0\lt r<1`$, even additive error strictly below $1/4$ suffices to decide satisfiability on the derived formulas.

For $`r<1`$, list every input clause $s$ times, choosing $`s=O_r(n+1)`$ such that $`r^s\le 2^{-(n+1)}`$. Multiplicities are part of the definition of the enumerator. The resulting formula $H$ satisfies $`Z_H(r)=Z_F(r^s)`$. Its floor is the solution count by the near-zero bound. A SAT instance has $`Z_H(r)\ge1`$, and an UNSAT instance has $`Z_H(r)\le1/2`$. This proves the approximation implication at threshold $3/4$.

For $`r>1`$, replace each ordered clause $`(l_1\lor\cdots\lor l_k)`$ by $k$ clauses, the $`j`$th blocking the event that $`l_j`$ is the first true literal, namely $`(l_1\lor\cdots\lor l_{j-1}\lor\neg l_j)`$. Each satisfied original clause now contributes exactly one violation and each falsified clause contributes zero. Repeat these new clauses $s$ times with $`r^{-s}\le2^{-(n+1)}`$. If $m$ is the original clause count, the new value is $`r^{sm}Z_F(r^{-s})`$. The prefactor is a known rational of polynomial bit length. Division and flooring give the desired count. This applies to clauses of width at most three and permits an original empty clause. That clause contributes no new clauses and its complement charge is zero, as required.

The collision theorem therefore concerns the information in samples of the *given formula*. Repeating constraints in a measured copy changes the sampled activity. This identifies an exact way to escape that obstruction and isolates the cost of evaluating the transformed positive-weight sum. Seeking polynomial-time additive approximation at $r=1/2$ on these padded instances would already suffice for a deterministic solution to SAT.

### Amplification with distinct clauses

For any fixed rational $`0\lt r<1`$, the additive-error implication in B-POWER also holds on clause lists without repetitions. The following construction avoids relying on the weight that an enumerator assigns to duplicate clauses.

Compile the input verifier to exact-one triples as above and one unary output pin, with unique extension of each satisfying input. Use fresh gates for binary operations and simplify any AND on coincident wires before compiling, so each exact-one triple has distinct underlying variables. Denote the number of master variables by $N$ and the number of constraints by $M$. Each local accepted relation is transitive under coordinate permutations on its set of valid signed-bit patterns. For the unary output pin this means its unique satisfying pattern.

Build one soft copy of a constraint on $`k\le3`$ terminals using $k$ fresh proxy bits. Couple each proxy to its corresponding signed terminal with $L$ independent equality paths of length two, each using its own fresh middle bit. Each edge uses two binary clauses and charges one violation on a mismatch. Summing the middle bit on one path gives weights $1+r^2$ on a match and $2r$ on a mismatch. Hence the $L$ paths contribute a known factor $(1+r^2)^L$ times the weights $`1,\epsilon`$, respectively, where $`\epsilon=(2r/(1+r^2))^L`$. On the private proxies install one blocking clause for each forbidden tuple. At any proxy assignment their product has weight exactly 1 if valid and $r$ if invalid.

Remove for the moment the common factor $`(1+r^2)^{kL}`$ from the copy. The remaining weight at a master pattern $x$ is
```math
 W(x)=\sum_{y\in\{0,1\}^k}\epsilon^{d_H(x,y)}
        \bigl(\mathbf 1[y\text{ valid}]+r\mathbf 1[y\text{ invalid}]\bigr).
```
Permutation symmetry gives the same rational value $`a\ge1`$ at every valid $x$. For invalid $x$ its value is at most $`r+((1+\epsilon)^k-1)`$. Take constant $L=L(r)$ large enough that $`(1+\epsilon)^3-1\le(1-r)/2`$. The invalid-to-valid weight ratio is then at most $`\lambda=(1+r)/2<1`$.

Place $`s=O_r(N+1)`$ independent copies on the same master variables for every constraint, choosing $`2^N\lambda^s\le1/2`$. Divide the evaluation of the resulting CNF by the product of all known valid weights, including the path factors. Each satisfying master assignment contributes exactly 1 to this normalized value. Each invalid assignment contributes at most $`\lambda^s`$. The normalized value lies between the original solution count and that count plus $1/2$. The normalization factor is at least one and has polynomial bit length. An absolute error below $1/4$ in the *unnormalized* evaluation still suffices for decision. The reduction has $`O_r((N+1)M)`$ variables and clauses up to the original master variables, and every listed clause belongs to a distinct private proxy tuple or path edge. The middle bits and proxy bits ensure that even copies attached to the same master variables use distinct clauses. This gives a deterministic width-three, duplicate-free reduction to fixed-activity additive approximation; master variables may have high occurrence.

The one-sided truncation error also strengthens the readout. If $a$ approximates the normalized value to absolute error strictly below $1/4$ and $C$ is the integer solution count, then $`C-1/4\lt a\lt C+3/4`$. Consequently $`\lfloor a+1/4\rfloor=C`$. A multiplicative estimate within a factor $`1\pm1/4`$ suffices for the decision problem, since the normalized estimate is at most $5/8$ on UNSAT and at least $3/4$ on SAT. These implications hold for the duplicate-free construction with a polynomial-bit rational normalizer. They concern worst-case approximation with an explicit encoding of the estimate.

An independent scaling observation explains the weakness of an absolute error guarantee. For fixed positive $r=a/b$ in lowest terms, the denominator of $`Z_F(r)`$ divides $b^m$. Adjoining $`k=O_r(m+1)`$ disjoint single-literal clauses multiplies its value by $(1+r)^k$. Choose $k$ with $`(1+r)^k>b^m`$. An absolute error below $1/4$ on the enlarged instance permits rounding $`b^m Z_F(r)`$ to the nearest integer after division by the scaling factor. These isolated clauses preserve distinctness and use fresh variables. The argument from proxies provides the separate relative-error SAT reduction, where multiplication by a known factor alone cannot improve precision.
