# Retaining some gate names on multiscale conjunctions

There is a linear-size circuit of named conjunctions on the hard 3-CNF family for which both extreme substitutions lose the proof-size lower bound. Keeping every name and using the largest gate degree loses the ordinary PC degree budget. Projecting every name onto a common partition of bounded-degree pieces loses the entire size exponent **at every choice of degree**, including degrees growing with the input. Keeping the short conjunctions as actual variables and projecting the longer ones gives an \(\exp(\Omega(N))\) lower bound for the same circuit at every fixed prime and fixed proof degree. The proof applies directly to the old variable list of the original formula or either genuine full native print. The lower bound uses Pang's external degree–size theorem. [Global proof substitution](shared-gate-names-in-native-polynomial-resolution.md) · [Affine-cell proof reassembly](guarded-syntactic-proofs-for-piecewise-polynomial-gate-names.md) · [External theorem and polynomial-clause extension](https://arxiv.org/html/2610.00837v2)

## Partial substitution

Start with a CNF \(F\) on \(N\) names and bounded-width gate definitions. Use \(w\ge2\) as a common width bound. Suppose the old PC base over \(\mathbb F_p\) has no degree-\(L\) refutation. Keep a predecessor-closed collection of \(M_0\) new names with their actual defining clauses, whose composed degree in the original variables is at most \(d\ge1\). The resulting CNF on \(N'=N+M_0\) variables has no degree-\(D\) PC refutation for \(D=\lfloor L/d\rfloor\) when \(dw\le L\). Indeed such a proof would specialize to the original formula through degree \(\max(dw,dD)\), including the defining and Boolean axioms. [All-field degree substitution](shared-gate-names-in-native-polynomial-resolution.md)

Now treat these \(N'\) variables independently as the input of the remaining gates. Suppose their value functions have degree-\(k\) representatives per leaf of a common admissible decision tree with \(K\) leaves and depth \(H\) **on the entire enlarged cube**. For short local guards of size \(b\) take \(R=kr,\ W=(p-1)(b+kw)\). With unrestricted leaf guards take \(R=\max(kr,kw)\) and \(W=p(p-1)kw\). If \(D\ge\max(32(p-1)^2R,8W)\), then every \(S\)-node refutation after adjoining both collections satisfies

\[
   \ln\!\big(CpK(S+1)(H+2)\big)
       \ \ge\ {D\over32p^2R}\left({D\over16(N+M_0)}\right)^{(p-1)R}.       \tag{1}
\]

Apply the guarded proof theorem to the kept CNF as the new base. Its original gate axioms remain among the ordinary input clauses. The additional axioms used to justify the other gates are zero as Boolean multilinear products on the enlarged cube. Agreement only at tuples that correctly evaluate the kept circuit would require an additional derivation from the kept definitions. This distinction matters even for one final AND with a kept parent.

## An obstruction to both extreme parameter choices

For each \(m\ge2\), allocate \(t_m=\lfloor N/(m2^m)\rfloor\) disjoint groups of \(m\) old variables. Print all consecutive AND prefix names in each group, starting from its first variable. At most \(N/2\) old variables are allocated, since \(\sum_{m\ge2}2^{-m}=1/2\). Use the remaining \(\ell\ge N/2\) distinct variables for a single further AND prefix chain. For large \(N\) append to it one final AND with a previously named short-block output. There are \(O(N)\) binary gate definitions. Their truth tables uniquely extend every old Boolean word.

The long prefix has global composed degree \(\ell\) over every field. With \(L\le N\), a substitution using the largest global degree gives \(\lfloor L/\ell\rfloor\le2\), below the degree–size theorem's threshold. Consider instead projecting every name to degree-\(k\) representatives on a family of affine tree leaves over \(\mathbb F_2\). In a group of length \(m=k+1\), the final product on all \(m\) bits has degree \(m\). If an affine leaf projects onto the full group cube, the affine projection has an affine right inverse with image inside the leaf. Restricting its degree-\(k\) representative along this right inverse contradicts degree \(m\). Thus each such group removes at least one dimension from the leaf. The groups are disjoint, so every leaf has at most \(2^{N-t_{k+1}}\) old words. It follows that \(K\ge2^{t_{k+1}}\). For odd-prime signed coordinate trees, a leaf must fix at least one variable in each such group, giving the same conclusion. This argument uses the whole family of old words, including words that fail old input clauses.

With \(L\le N\), \(r\ge1\) and \(p\ge2\), even the smaller proof degree \(R=kr\) gives a right side in the all-projected bound no greater than

\[
    E_k={N\over128k\,16^k}
       \ \le\ {N\over256(k+1)2^{k+1}} .
\]

Write \(v=N/((k+1)2^{k+1})\). If \(v\ge1\), then \(\lfloor v\rfloor\ge v/2\) and \(E_k<(\ln 2)\lfloor v\rfloor\le\ln K\). If \(v<1\), then \(E_k\le1/256\). Thus the numerical all-projected inequality gives at most a constant exponent left over after paying even one copy per leaf, **for every \(k\)**. This is an obstruction to that specific size-transfer inequality.

## The mixed choice recovers an exponential bound

Suppose \(L\ge\lambda N\) for a fixed \(\lambda>0\), as on each of the three actual gap formulas. Fix \(p,r\) and put \(j=(p-1)r\). Choose a constant integer \(d\ge2\) and keep all named gates of groups having length at most \(d\). Their composed degrees are at most \(d\), with \(M_0\le N/2\). Eliminate the remaining group chains and the long chain with their product decision tree. A chain on \(m\) inputs needs \(m\) leaves with affine representatives and at most one local guard per defining row. The appended kept bit can be treated as an independent final input of the long chain. Query at most its preceding \(\ell\) raw bits. Consequently \(k=b=1,\ R=r,\ H\le N+1\), and

\[
       \ln K\le \ln(N+1)+\sum_{m>d}t_m\ln m
              \le \ln(N+1)+N2^{-d}.
\]

This upper bound uses \(\ln m\le m\). For sufficiently large \(N\), \(D\ge\lambda N/(2d)\) meets the fixed thresholds in (1), and the right side of (1) is at least \(c_dN\), where

\[
              c_d={\lambda\over64p^2rd}
                         \left({\lambda\over48d}\right)^j .
\]

Take a fixed \(d\) large enough that \(2^{-d}\le c_d/4\), possible since \(c_d\) decreases polynomially with \(d\). The logarithm of all remaining factors outside \(S+1\) is \(O_{p,r,d}(\ln N)\) after the \(N2^{-d}\) charge. Hence \(\ln(S+1)\ge c_dN/2\) for all sufficiently large \(N\). Here the full circuit is fixed by \(N\); only which of its input axioms are retained in the proof transfer depends on the chosen prime and proof degree. Proofs may reuse every prefix name.

More generally (1) permits any predecessor-closed list with linear name count and bounded degree \(d\), alongside a projected circuit for which the logarithm of the number of cases is less than the available exponent. In the example the exponential tail of the block counts ensures that a constant cutoff achieves that comparison. High composed degree and polynomial-time computability of the gate list alone give no comparable bound on the number of required cases for arbitrary circuits. The unrestricted SAT decision implication remains open. [Original and physical degree budgets](polynomial-calculus-degree-on-both-full-five-row-gap-printers.md)

## Reproduction

    python3 -B experiments/check_partial_projection_of_multiscale_gate_names.py

The checker evaluates 348 full case combinations with 38,784 partially projected literal rows, 80 retained defining polynomials and 4,224 original native row evaluations. Of 4,160 complete enlarged-base words, 2,048 deliberately violate kept definitions. Its independent final-gate control distinguishes the two possible treatments of the kept input in all six configurations. It checks the cost obstruction in 6,033 degree budgets. At symbolic \(N=2^{1024},2^{1800},2^{3200}\) with \(L=N/2^{192}\), the exact binary floors of the logarithm of the mixed exponent after the stated tree and depth charges are 610, 1,177 and 1,324, respectively. These arithmetic controls exclude the constant factor \(Cp\); the literal enumerations use much smaller inputs. [Exact checker](../experiments/check_partial_projection_of_multiscale_gate_names.py)
