# One common physical coefficient table for each SAT input size

For every fixed retained degree \(r\ge1\), SAT on \(n\) variables reduces to an ordinary conditional parity on **one public physical template for that \(n\)**. The two matchings, unsigned term positions, terminal demand, entire multiset of original native rows and every scalar spacer coefficient through degree \(r\) at every Boolean assignment are common to all inputs. Their correct physical bit still has exponentially strong odds. At degree \(r+1\) the input affects the word score through an explicit linear combination of Boolean functions of at most eight named bits each. The sign of the resulting sector sum is NP-hard to compute.

There are two constructions. A published universal factor graph reduction gives fixed physical strengths for each retained order and retains a constant SAT loss gap. It also supports the uniform growing-order construction. A fully executable alternative takes a raw 3-CNF directly, with no PCP computation. Its equality and spacer strengths grow as \(O_r(\log(n+2))\), and on YES the unconditioned old readout from the joint matching law contains a satisfying assignment to the original input with exponentially high probability. [Protected control pairs](a-sat-decision-beyond-any-fixed-spacer-order.md) · [Physical and truncated decision margins](the-first-informative-degree-of-a-physical-sat-bit.md)

## A formula-independent path length without an occurrence bound

Let a proper signed ternary formula have \(m\) clauses and let \(a_i\) be the number of occurrences of its \(i\)-th variable, padding its register to \(3m\) with zeros. In the guarded-cut printer replace the common old cycle sizes by \(2a_i R+3\) opposed *pairs* at variable \(i\). Each literal occurrence enters a single triangle with exactly two incident signed terms. The switch, anchor and private cycle counts are as before. With calibration \(u=\alpha m\) and replication \(R\), summing \(\sum_i a_i=3m\) gives exactly
\[
                K=(50m+4u)R+36m+12\ \le\ 100mR
                 \quad(0<\alpha\le1/8).
\]
The loss comparison and the physical error bound now have a universal size constant, irrespective of the largest original degree. All attachment ports and variable names depend only on the ordered unsigned scopes. Order variables and scopes by their public names, using stable positions for identical scopes. Changing a clause's signs preserves all such data. The same rational decisions on the physical and truncated log errors apply with \(C=100\). In particular the physical and degree-\((r+1)\) correct log odds exceed or equal \(16m\) and \(14m\). [Occurrence-priced allocation and native printer](../experiments/common_physical_table_on_a_universal_clause_graph.py)

## The input-dependent part of the first useful coefficient

Fix an ordering of the public ternary clauses, and let \(h_{jk}\) record negation of occurrence \(k\in\{0,1,2\}\) of clause \(j\). For each complete named Boolean word \(w\), let \(U_\ell^h(w)\) be its positive degree-\(\ell=r+1\) color-log truncation, including its closed mass. Relative to the all-positive signing of the same ordered scopes it obeys the **exact identity**
\[
          \log\frac{U_\ell^h(w)}{U_\ell^0(w)}
             =g_\ell\theta^\ell\sum_{jk}h_{jk} B_{jk}(w).                 \tag{1}
\]
Here each \(B_{jk}\) is a sum of \(8R\,504^2\) signed terms of the form
\[
          \mathbf1[B(w)]\,\mathbf1[\neg c(w)]\,\mathbf1[\neg f(w)] ,
\]
where \(B\) is a named native equality implication and \(c,f\) are the two distinct-site work controls. Each term is a Boolean function on at most \(2+3+3=8\) named variables. These indicator terms and their signs have an indexed public construction. A physical variable may participate in more than one term.

Indeed a literal negation toggles exactly its two incident guarded-cut edges. For each edge replica the two candidate rail groups that used to be marked become ordinary and the two opposite groups become marked. This supplies the positive and negative indicators in (1). Each old literal belongs to a single triangle with no other old literal there. The affected *blocks* of different occurrences are disjoint. Calibration blocks are fixed. The degree-\(\ell\) coefficient is additive over the changes at the first degree where a changed block is visible, including at heterogeneous selectors. The lower coefficients and closed mass agree exactly termwise across signings at a given word. This proves (1). The baseline \(U_\ell^0\) can depend on the entire word and is common to all instances of the given size. [Literal distance coefficient](a-sat-decision-beyond-any-fixed-spacer-order.md#when-two-different-work-controls-first-interact)

## Universal constant-gap scopes, including unknown old bits

Austrin, Brown-Cohen and Håstad's Theorem 4.6 gives, for each \(\epsilon>0\), an explicit family of factor graphs and a deterministic polynomial reduction from \(n\)-variable 3-SAT to signed proper ternary clauses on the fixed graph \(G_n\). YES has a fully satisfying assignment. On NO the satisfied fraction is at most \(7/8+\epsilon\). Their definitions 2.2 and 2.10–2.12 count the actual constraint scopes with multiplicity and give a common graph for each \(n\). Sorting the three variable names within each OR does not affect its truth value. Fix \(\epsilon=1/16\). [Austrin, Brown-Cohen and Håstad, *Optimal Inapproximability with Universal Factor Graphs*, definitions 2.2 and 2.10–2.12 and theorem 4.6](https://www.csc.kth.se/~johanh/abch2021.pdf)

Let the universal reduction produce \(m_1\) clauses. Keep 32 copies on the same variables, giving \(m_0=32m_1\) clauses. For each \(j\le m_0\) add a fresh old bit \(z_j\) and two private bits \(v_j,w_j\). With \(l_j\) the literal true precisely at \(z_j=h_j\), append the four proper clauses
\[
                     (l_j,\, \pm v_j,\, \pm w_j).
\]
A wrong \(z_j\) costs exactly one clause on every assignment to the private bits, and a correct one costs zero. There are now \(m=5m_0\) proper clauses. On YES their optimum loss is zero for any tag word \(h\). On NO every assignment loses at least \(m_0/16=m/80\). Take \(\alpha=1/160\), so \(u=\alpha m=m_0/32\) is integral. The truth and degree-\(\ell\) bounds apply on every signing emitted by the universal reduction and every tag word. All source scopes, occurrence counts, sizes, native names and lower Boolean tables depend only on the input variable count \(n\). Taking the tags all zero gives the ordinary SAT reduction. Allowing all tag settings gives the same decision on one enlarged family.

On YES the physical old readout has total loss below \(u/2\) except with probability at most \(e^{-16m}\). Its tag Hamming distance to \(h\) is therefore less than \(m_0/64\). Fix a YES source at each size and even reveal its base signing. For a hard cap \(t\) on extra native row reads, each address depends on at most one tag sign. Thus the chance with a uniformly random tag word to guess this event is at most
\[
  b(m_0-t,k),\qquad
  b(v,k)=2^{-v}\sum_{d=0}^{\min(v,k)}\binom vd,\qquad
  k=\lceil m_0/64\rceil-1
\]
for \(0\le t\le m_0\). For a menu of \(T\) proposals that can otherwise see all lower tables, some signing costs at least \((1-e^{-16m})^2/[T b(m_0-t,k)]\) in full second moment, even with exact physical completion. This gives an exponential lower bound in \(K\) for zero reads and polynomial menus at fixed \(r\). Here the hard decision and independent old-word uncertainty occur on the same public physical support. These planted-coordinate estimates concern the optional tag inputs.

Even preprocessing the entire common physical template into arbitrary polynomially many classical advice bits would give \(\mathrm{NP}\subseteq\mathrm{P}/\mathrm{poly}\) if a deterministic polynomial-time online algorithm then decided the physical bit on all its signings. Compose the uniform reduction with the online algorithm and take the advice for \(G_n\) as the advice at input size \(n\). For ordinary length-indexed advice one may bundle the strings for all \(n\) up to the input length, incurring only polynomial overhead. The analogous quantum online consequence is containment in \(\mathrm{BQP}/\mathrm{poly}\) for classical advice.

## A direct executable template for arbitrary raw 3-CNF

For this alternative the input declares \(n\) named variables and may contain empty, unary, binary, repeated or tautological clauses. Use \(n'=\max(3,n+2)\) old positions. Discard tautologies and collapse identical literals. Extend short clauses to proper triples by appending all sign choices of one or two fresh names. If an empty clause occurs, enable all eight sign corners on the first triple. These operations preserve satisfiability. Duplicate enabled triples are needed only once.

On the common universe of \(8\binom{n'}3\) possible signed clauses, give each candidate \((a,b,c)\) its own four fresh variables \(s,d,v,w\). Add the six proper rows
\[
                  (\neg s,a,d),\qquad(\neg d,b,c),\qquad
                         (s^{\rm wanted},\pm v,\pm w)
\]
where the last expression denotes four rows. The wanted literal is positive when the candidate is enabled and negative otherwise. At fixed \(s\), minimizing the first two rows over \(d\) gives exactly \(s\mathbf1[(a,b,c)\text{ false}]\). The other four cost exactly one for a wrong enable and zero for a correct one independently of \(v,w\). Thus, at any fixed assignment of the first \(n'\) bits, the minimum program loss is precisely the count of failed **enabled proper triples**. In particular YES has a perfect program and every NO program word has loss at least one. The total program length \(m=48\binom{n'}3\) and every unsigned scope are fixed by \(n\). All input dependence is in the signs of the four enable clauses per candidate.

Set \(\alpha=1/m\), so \(u=1\). For any fixed \(r\), take the first admissible \(J\) passing the same rational tests with \(C=100\) and this shrinking \(\alpha\). Such a \(J=O_r(1+\log(m+1))\) suffices. In the existing bound on \(e_\ell/(g_\ell\theta^\ell)\), the first term decays exponentially in \(J\) and the second is \(O_r(J^\ell 2^{-10J})\). The extra color-tail condition is \(O_r(m(1+J)2^{-10J})\le1\) per clause. The work repetition \(a=200000\ell\) is fixed. Consequently \(R=\lceil128m/(g_\ell\theta^\ell)\rceil\), \(K\), the native row count and the full printed image are polynomial in \(n\). The entire map from raw 3-CNF to the two original matchings and ordered native rows is specified by the printer. At the calibrated size the physical and truncated decisions again satisfy the \(16m\) and \(14m\) log-odds bounds. On YES, loss below \(u/2=1/2\) gives an actual perfect program, hence the first \(n\) ordinary decoded old values satisfy the user's original clauses. Verification may use those clauses directly.

The direct path uses size-dependent strengths to price a one-clause loss. The universal constant-gap version starts its native printer at the signed clause output of the cited factor-graph theorem. The finite checks enumerate 4,416 local helper minima and 264 complete old words for the direct compiler, including empty and contradictory inputs. On selected literal controls they check 768 disjoint sign-dependent blocks and 7,904 changed native macros against the complete feature sum. The original-strength 1,280-clause tagged controls have the same 7,721-bit native row count on opposite promises. [Compiler and indexed signed features](../experiments/common_physical_table_on_a_universal_clause_graph.py) · [Truth tables, signed score and physical size checks](../experiments/check_common_physical_table_on_a_universal_clause_graph.py)

    python3 -Bu experiments/check_common_physical_table_on_a_universal_clause_graph.py
    python3 experiments/common_physical_table_on_a_universal_clause_graph.py --program-vars 3 --retain 2 --row 0 < input-3cnf.json
