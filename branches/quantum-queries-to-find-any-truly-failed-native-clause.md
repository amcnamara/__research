# Quantum queries to find any truly failed native clause

Fix one of the connected expanding signed negatives or either of its complete numbered prints. The formula, signs and ordering are public. An unknown word assigns all \(N\) Boolean variables of this input. A coherent query is the usual bit oracle on a superposition of coordinate addresses. The task is to output the index of **any** clause actually falsified by this word. Arbitrary input-independent preprocessing, advice, workspace and computation between queries are allowed. Let \(Q_\delta\) be the minimum hard query cap with worst-word error at most \(\delta\). For all sufficiently large members of the family and every \(0<\delta\le1/3\),
\[
               Q_\delta=\Theta\!\left(\min\{N,\log(1/\delta)\}\right),
               \qquad Q_{\rm exact}=\Theta(N).
\]
The classical randomized hard cap has the same order. An always-correct algorithm with a worst-word **expected** query budget needs only constant expected work. There is one efficiently samplable distribution of actual assignments on each input under which every algorithm of sufficiently small linear cap \(T\) has mean error at least \(\exp[-O(T+1)]\). This includes algorithms whose different successful outcomes overlap on the same word. [Connected gap and source expansion](linear-degree-zero-loss-on-the-printed-five-row-gap.md) · [Both free-anchor inputs and ordinary PC degree](polynomial-calculus-degree-on-both-full-five-row-gap-printers.md)

## Upper bound and the exact partition

Every source word fails at least \(116m/1025\) of the \(m\) original clauses. Any extension to the physical variables fails at least one numbered clause in each failed original block. The two printers have \(19m\) and \(25m\) rows, respectively. Thus a uniform candidate has success probability at least a fixed \(\gamma>0\), simultaneously for every word. Read its three sites and stop on success. After \(j\) independent candidates the probability of still having no verified output is at most \((1-\gamma)^j\). Running to success costs at most \(3/\gamma\) queries in expectation; reading all \(N\) sites gives a hard cap with certainty. With zero queries the average success on uniform independent bits is at most \(1/8\), since every printed row is proper ternary. [Pointwise native loss identity](lean-pointwise-loss-for-both-five-row-printers.md)

For an exact algorithm write \(p_C(x)\) for the probability of outputting \(C\). After \(T\) coherent bit queries each is a real multilinear polynomial of degree at most \(2T\). Indeed amplitudes start constant, gain at most one degree at a bit query, and input-independent transformations preserve the degree bound. Taking a measurement event sums squared amplitudes. Deferred measurement or a sum over halted paths gives the same conclusion with a hard cap. This is the polynomial method of Beals, Buhrman, Cleve, Mosca and de Wolf. [JACM 2001, Lemma 4.2](https://homepages.cwi.nl/~rdewolf/publ/qc/polynomials.pdf)

Let \(f_C\) be the indicator of the failed ternary corner. Exact correctness implies that \(p_C=f_C u_C\), where \(u_C\) is the restriction of \(p_C\) to that corner as a polynomial on the other sites. Both sides are multilinear and agree pointwise. For a nonzero term their ordinary product degree is \(\deg p_C\), since the two factors have disjoint variable sets. Hence \(\sum_C f_Cu_C=1\) gives an ordinary real PC refutation through degree \(2T\). The old degree lower bound gives \(2T>L\) for the applicable raw or physical degree threshold \(L\). A deterministic exact tree has the same argument with \(T\) in place of \(2T\), using its disjoint leaf indicators. A hard-capped randomized tree exact on the entire finite cube has a fixing of its coins correct everywhere. Goldwasser, Impagliazzo, Pitassi and Santhanam derived a Nullstellensatz lower bound on the degree of a canonical single-valued clause selector. The output polynomials here can instead form an arbitrary overlapping probability partition. [ICALP 2021, Lemma 12](https://www.ias.edu/sites/default/files/GoImPiSa21.pdf)

## An interpolation using actual assignments

The signed source has \(q\) raw sites and \(m=\Theta(q)\) clauses. For clause \(i\) let \(r_i\) be the binary triple incidence vector. Give it the auxiliary parity equation asserting an odd number of its signed literals are true. Write \(\sigma_i\in\{1,-1\}\) for its right-hand side in the sign coordinates \(X_j=(-1)^{x_j}\). For a set \(A\) of rows write \(\partial A=\bigoplus_{i\in A}r_i\) and \(\sigma_A=\prod_{i\in A}\sigma_i\). The actual source satisfies
\[
       |\partial A|\ge 3|A|/4 \quad\text{for } |A|\le b,
       \qquad b=\lfloor2^{-168}n_0\rfloor=\Theta(q),
\]
where \(n_0\) is the initial number of sites. Indeed a set of \(a\) ternary clauses with at least \(15a/8\) sites has at least \(3a/4\) degree-one sites. Set \(M=\lfloor b/2\rfloor\).

For each integer \(0\le l\le M\), choose a uniformly random \(l\)-subset \(H\) of the \(m\) rows. Draw \(x\) uniformly among the solutions of its parity equations. These equations are linearly independent by the boundary inequality, so the draw is always possible, for every signing. For every character \(X_D=\prod_{j\in D} X_j\) there is at most one \(A\) of size at most \(M\) with \(\partial A=D\). Two such sets would differ by a nonempty dependency of size at most \(b\). If there is such an \(A\), put \(a=|A|\le4|D|/3\). The uniform solution of the equations for \(H\) has conditional character mean \(\sigma_A\) when \(A\subseteq H\) and zero otherwise, by affine character orthogonality. Consequently
\[
       \mathbb E_l X_D=\sigma_A\,{\binom l a\over\binom m a}.
       \tag{1}
\]
For a character with no such \(A\), use zero throughout. The formula includes the empty character. For a real multilinear \(f\) of degree at most \(d\), expand in sign characters. Its expectation under the honest laws at \(l=0,\ldots,M\) agrees with a polynomial \(P_f(l)\) of degree at most \(J=\lfloor 4d/3\rfloor\). Define the extension by (1), with \(\binom l a\) the falling-factorial polynomial divided by \(a!\). The same degree bound works when we sample \(H\) from all rows except one specified row \(i\). The denominator then uses \(m-1\), and terms containing \(i\) disappear.

For a physical print, draw the same raw word and fill **all** numbered coordinates. At a fixed anchor take the relative path \(0,u,1-w,1\) in a block with literal truth bits \(u,v,w\). Use the fixed helpers and pads of the signed parity section. Every physical bit is constant, a raw bit, or its complement. Whenever the block's auxiliary parity holds, all its literal native rows pass. Either anchor orientation works, or the law can mix them independently. Thus a degree-\(d\) test of a full physical word pulls back to raw degree at most \(d\). Every numbered row has a specific source row whose selection into \(H\) forces that numbered row to pass. [Literal parity section](linear-degree-zero-loss-on-the-printed-five-row-gap.md) · [Physical coordinates in printer order](../experiments/zero_loss_moments_on_the_printed_five_row_source.py)

Now allow an arbitrary quantum algorithm and any probability of returning an incorrect index. Define
\[
      w_C(x)=p_C(x)f_C(x),\qquad g(x)=1-\sum_C w_C(x).
\]
On the actual input \(g\) is its failure probability, including abstentions. These functions have degree at most \(d=2T+3\), also after the physical section. For each \(C\) let \(i\) be its source row. The weight \(w_C\) is zero whenever \(H\) contains \(i\). On all the honest levels we therefore have
\[
       P_{w_C}(l)=(1-l/m)\,P^{\setminus i}_{w_C}(l).
       \tag{2}
\]
The right side has degree at most \(J+1\). If \(J+1\le M\), the \(M+1\) distinct levels make (2) a polynomial identity. Evaluate at \(l=m\). Every correct output has extrapolated weight zero, so **\(P_g(m)=1\)**. This argument uses honest solution distributions only at the sampled levels. The full set of parity equations can be inconsistent.

## A hard distribution at every confidence

Take the \(J+1\) nodes \(l_j=j\lfloor M/J\rfloor\) inside \([0,M]\). Write \(\lambda_j\) for the corresponding Lagrange coefficients for evaluation at \(m\). For \(1\le J<M\), putting \(s=\lfloor M/J\rfloor\ge M/(2J)\) gives
\[
       \sum_j|\lambda_j|
        \le { (2m/s)^J\over J!}
        \le (4e m/M)^J .
\]
The first bound follows by multiplying the \(J\) numerator distances, each at most \(m\), and summing the inverses of \(s^J j!(J-j)!\). Every \(P_g(l_j)\) is a true nonnegative failure probability. Since \(\sum_j\lambda_jP_g(l_j)=1\), mixing the honest laws in proportion to the **positive** \(\lambda_j\) gives mean failure at least \((4em/M)^{-J}\), uniformly for all algorithms with this cap. Here \(m/M\) is bounded by a fixed family constant. In the complementary range \(J+1>M\) the cap is already \(\Omega(N)\). Together with the zero-query bound this proves the stated order for every \(\delta\). It also proves the linear exact lower directly by using \(g=0\).

For one distribution covering every cap at once, give the cap-\(t\) mixture probability \(2^{-t-1}\) for each nonnegative integer \(t\) satisfying \(J(t)+1\le M\), and place the leftover probability on the first mixture. An algorithm with cap \(T\) then has mean error at least \(2^{-T-1}(4em/M)^{-J(T)}\) in that range. Sampling uses positive rational weights, a uniform fixed-size subset, and Gaussian elimination followed by uniform free bits. It takes expected polynomial bit time, including exact integer rejection draws. Truncating an always-correct variable-time algorithm after \(T\) queries turns its tail probability into an abstention probability. Hence its mean tail under this same distribution is at least \(\exp[-O(T+1)]\) up to a sufficiently small linear \(T\). The geometric upper tail from uniform clause tests has the matching dependence on \(T\).

These are query bounds on a supplied assignment to a **known negative**. The formula itself is available for preprocessing and its SAT decision is already fixed. A classical or quantum SAT algorithm receiving a variable formula performs a different task. In particular an implication about \(\mathrm P\) and \(\mathrm{NP}\) under \(\mathrm P=\mathrm{BQP}\) would need a transfer to that computational input.

## Reproduction

    python3 -B experiments/check_honest_parity_restrictions_for_clause_search.py

The finite interpolation control uses the 14 vertices and 21 edges of the Heawood graph, with inconsistent total charge. Each vertex parity is represented by four proper signed clauses, each also run through both original printers. This control tests the finite interpolation identity. The asymptotic application uses the single-corner expanding gap source above. For subsets of up to six vertices the checker enumerates 6,476 distinct boundaries. The largest representing family at Fourier degrees three and five has respectively one and three vertices. For a one-query four-address phase circuit, \(d=5\) admits the exact four levels \(0,2,4,6\), with extrapolation weights \(-20,70,-84,35\). The positive mixture thus has a verified mean error floor of \(1/105\).

The checker independently sums 45,332 character comparisons over the actual affine solution spaces and 40,782 more after omitting a row. It tests 39,872 literal source and native parity-section rows, 3,360 instances of (2), 120 extrapolated error laws, 4,800 coherent outcome probabilities and 1,152 exact preimages of uniform conditional draws. In 612 of the coherent trials several measurement outcomes have positive probability. [Interpolation and exact sampler](../experiments/honest_parity_restrictions_for_clause_search.py) · [Finite checks](../experiments/check_honest_parity_restrictions_for_clause_search.py)
