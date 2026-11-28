# What a random column basis sees on the sparse affine SAT evidence

On a connected family of proper satisfiable formulas of maximum occurrence eight, every old assignment is a possible output of the random column basis decoder. Nevertheless, with \(m=8g\) old clauses, its probability of fewer than \(m/16\) literal violations is at most
\[
                \left(\frac{8\sqrt{33}}{49}\right)^g < (0.94)^g .
\]
This holds under every renaming, clause ordering, literal ordering and choice of which old bits to complement. A linear number of edits can be allowed. Another connected family has at most one shared variable between any two old clauses and gives exponential failure at maximum occurrence 64. On that family the signing is chosen by averaging. Both results concern the unguarded seven-syndrome evidence on the unsigned physical path at every original strength and private order. [Encoding and physical verifier](sat-from-affine-observations-on-the-physical-xor-path.md#seven-syndromes-encode-one-clause)

## The greedy basis and its exact support

Write \(A z=b\) for the actual binary evidence equations. There are \(N=7m\) syndrome coordinates. Delete unused old variables and denote the other \(n\) bits by \(x\). The encoder is a bijection
\[
          z(x)=c+D x,\qquad \ker A=\operatorname{im}D.
\]
For a coordinate \(j\) corresponding to a nonempty subset of literal positions, row \(d_j\) of \(D\) is the XOR of those positions' old unit vectors. Its offset \(c_j\) is one plus the parity of their negation signs, in \(\mathbb F_2\). The decoder shuffles all \(N\) columns of \(A\), greedily keeps an independent basis, sets all other coordinates to zero and solves the pivot coordinates. It decodes the old singletons and counts violations on the original signed clauses.

For any given order, scanning the \(d_j\) in reverse and greedily keeping independent rows selects precisely the complementary indices \(I\). Indeed, a forward column \(j\) is rejected exactly when a kernel vector exists with a one at \(j\) and zeros on all later coordinates. Writing it as \(D v\) gives \(d_jv=1\) and \(d_\ell v=0\) for every later \(\ell\). Such a \(v\) exists exactly when \(d_j\) is outside the span of the later rows. The selected rows form a basis on the old variables. Solving \(d_jx=c_j\) for \(j\in I\) recovers the actual decoder output.

For a given assignment \(x\), the zero coordinates of \(z(x)\) span precisely the old coordinate subspace on the variables appearing in satisfied clauses. To see this, a satisfied clause has a nonzero three-bit literal truth vector \(v\). Its four zero-syndrome masks are the plane \(s\cdot v=1\) in position space. That plane spans all three position directions, since its differences span the kernel and any member is outside it. Mapping position directions to their old sites gives every site of the clause, including when positions repeat. An unsatisfied clause has seven ones. It follows that \(x\) is attainable **if and only if every old site belongs to some satisfied clause**. When the condition holds, put its zero coordinates last in forward order. Reverse greedy then builds a basis from them and returns \(x\). In particular every satisfying assignment is attainable.

## A connected family with full support

Take a finite connected loopless graph with \(g\) edges and \(h\) nonisolated vertices, of maximum degree eight. Give each vertex an old bit \(u_v\). For each oriented edge \(e=(v,w)\) introduce three private bits \(a_e,b_e,c_e\). Print seven clauses on that triple, one forbidding each of the seven corners other than \(000\). Print one more clause
\[
              \neg a_e\ \vee\ u_v\ \vee\ \neg u_w .
\]
The formula has \(n=3g+h\) variables and \(m=8g\) distinct proper clauses. Every \(a_e\) occurs eight times, each \(b_e,c_e\) seven times. The all-zero private triples pass every clause at every backbone word. Complementing any collection of old variables gives the corresponding planted triples. The old incidence graph is connected and contains the backbone graph as a minor via the connector clauses, so one may also choose square grids of growing width. The physical evidence has width and degree at most three, rank \(56g-n\) and nullity \(n\). On a directed cycle these dimensions are \(52g\) and \(4g\).

On the directed cycle both signs of every backbone bit occur. For any old assignment, each such bit therefore lies in a satisfied connector. Every private bit lies in at least six satisfied corner clauses. The support criterion proves full support on the entire compatible syndrome fiber on this connected family.

### Two independent local tests survive every basis

Assign each coordinate an independent continuous priority and run reverse greedy. Condition on the sequence of **unsigned old masks** in this order. It fixes the selected directions. Among positions of any given mask, the signed occurrences are in a uniformly random order, independently for distinct masks. Greedy uses the first occurrence of each selected direction.

Only masks inside cell \(e\) can see \(b_e,c_e\). The basis spans both old coordinates, so its projections onto this pair have rank two. Choose two directions with independent projections using a fixed rule from the unsigned basis. Each chosen direction occurs in exactly seven corner clauses and nowhere else. For a local corner \(f\) that the clause forbids and a mask \(s\ne0\), a zero syndrome asks for \(s\cdot x=1+s\cdot f\). In a cell planted at \(w\), among the seven \(f\ne w\) exactly four give \(s\cdot x=s\cdot w\) as the requested parity. The other three rule out the plant. Thus the two chosen labels are independently consistent with the plant with probability \(4/7\) each.

Mark a cell when at least one of its two labels rules out its plant. Given all unsigned directions, marks are independent with probability \(p=33/49\). Every mark forces one of the seven original corner clauses to fail, whatever the exterior and the remaining labels. Summing over directions preserves the \(\operatorname{Bin}(g,p)\) mark count \(H\), and the actual old loss \(V\) satisfies \(V\ge H\). For \(0<t<1\),
\[
  \Pr(V<m/16)\le \Pr(H<g/2)
       \le \left[t^{-1/2}\frac{16+33t}{49}\right]^g .
\]
At \(t=16/33\) the squared base is \(2112/2401\). The argument also permits a chosen distribution on unsigned bases, even input-dependent, when conditional on its direction set the protected representatives are independent and uniform within their classes.

### Changes to the frozen coordinates or to the returned word

Allow the decoder to inspect every sign, set up to \(r\) nonbasis coordinates to one, solve the pivot equations again, and then edit up to \(s\) old sites. This can be optimized adaptively or by enumerating all choices. An initially marked cell will still lose a corner clause unless it receives a change to one of its protected nonbasis entries or a final edit to one of its private sites. The protected entries and private sites are disjoint across cells. Every candidate therefore has \(V\ge H-r-s\) on the same initial basis. Changing one nonbasis entry may alter many pivot bits and this bound already allows all those alterations.

For each fixed \(\delta<17/98=p-1/2\), allowing \(r+s\le\delta g\) still gives exponentially small passing probability by the same binomial bound at \(1/2+\delta<p\). Polynomially many fresh trials multiply the bound by at most their number. On the very same input, reading the majority of the original singleton preferences at each site gives a perfect word in linear time. The seven corner rows give each private bit a \(4\)-to-\(3\) majority for the plant, and the eighth occurrence of \(a_e\) agrees. This makes every connector true for any choices at the backbone sites.

## A family with no repeated pair of old variables

Let \(q\ge65\) be odd. Use three disjoint layers of \(q\) variables \(A_i,B_i,C_i\), with indices modulo \(q\). For each \(d=0,\ldots,63\) use one perfect triple matching
\[
        (A_i,B_{i+d},C_{i+2d}),\qquad i\in\mathbb Z_q .
\]
Every old site has degree 64. The differences on the \(A,B\) and \(B,C\) pairs determine \(d\). On the \(A,C\) pair the difference gives \(2d\), and multiplication by two is invertible modulo odd \(q\). Hence distinct triples share at most one variable. The shifts 0 and 1 connect all sites. There are \(m=64q\) clauses and \(n=3q\) old variables, giving evidence rank \(445q\) and nullity \(3q\).

Plant an arbitrary word \(w\). Independently on every triple choose its forbidden corner uniformly among the seven different from the restriction of \(w\). All signings so generated are YES. The uniformly shuffled column basis depends only on the unsigned scopes, since signs appear only on the right side of the affine checks. Fix its complementary information set first. It touches \(t\le 3q\) original clauses. If a touched clause supplies \(j\) selected masks then those \(j\) position masks are independent. Giving this clause an unrestricted uniform forbidden corner would produce \(j\) uniform independent requested parity bits. Conditioning the corner to avoid its plant multiplies every probability by at most \(8/7\). Distinct touched clauses are independent, and the complete linear map from the selected right sides to the old word is bijective. The decoded old word therefore has pointwise density at most \((8/7)^t\) relative to the uniform old word, for this fixed information set.

For uniform old bits, the number of triples agreeing with the plant on a specified perfect matching is \(\operatorname{Bin}(q,1/8)\). Its probability of at least \(q/2\) agreements is at most \((\sqrt7/4)^q\), by the exponential moment with tilt 7. A union bound on the 64 matchings and the density estimate show that, except with probability \(64\beta^q\), every matching has fewer than \(q/2\) such agreements, where
\[
              \beta=(8/7)^3\sqrt7/4,\qquad
              \beta^2=16384/16807<1.
\]
More than \(32q\) triples then differ from the plant. Even after dropping the \(t\le3q\) touched clauses there are at least \(29q\) of these. Condition on the touched corners and their decoded word. The untouched corners are still independent, and each of those \(29q\) triples fails with probability \(1/7\). At the strict verifier threshold \(m/16=4q\), a lower-tail bound with tilt \(24/25\) gives
\[
       \Pr(V<4q)\le 64\beta^q+
          \left[(25/24)^4(174/175)^{29}\right]^q,\qquad
          (25/24)^4(174/175)^{29}<499/500 .
\]
This bound averages over the signed sources and the decoder's order. It is uniform for each fixed order before signs are drawn. Consequently there is a fixed signing at every length on which the random decoder has exponentially small success. Markov's inequality shows that, except with exponentially small probability over the source, the conditional success is at most the square root of the displayed bound. The same averaging holds for any fixed distribution of bases chosen without the random signs. The explicitly specified degree-eight cell family above already gives a deterministic signing at every length.

## Transfer to the physical law and finite checks

Let \(S=\{V<m/16\}\). The true physical path law conditional on this evidence satisfies \(\pi(S)\ge 1-2^{-19m}\) on YES at all original fixed strengths and private orders. In particular, for the directed-cycle basis law \(Q\) on complete syndromes,
\[
    \sum_z \frac{\pi(z)^2}{Q(z)}
       \ \ge\ \frac{\pi(S)^2}{Q(S)}
       \ \ge\ (1-2^{-19m})^2\left(\frac{49}{8\sqrt{33}}\right)^g .
\]
The syndrome moment is finite on the directed cycle by full support. The same lower bound applies to any physical completion retaining that decoded word by Cauchy–Schwarz on the passing event. A uniform fallback on the feasible fiber has independently nonplanted private triples with probability \(7/8\), so mixing it in preserves the bound. This concerns preparation from a random information set on the unguarded evidence. Computing a signed assignment by another rule, or estimating the guarded first-edge marginal directly, remains open on general inputs. [Physical passing bound](sat-from-affine-observations-on-the-physical-xor-path.md#seven-syndromes-encode-one-clause)

Run `python3 -B experiments/check_random_column_bases_on_affine_sat.py`. The checker compares the printed column solve with the reverse solve on all 20,160 orders of four signed single-clause tests, including repeated positions. It enumerates 76,832 weighted local label choices, 49,152 conditional old atoms and 106,496 repair checks. On an isolated seven-corner cell the exact probability of the planted word is \(64/343\) and each other word has probability \(279/2401\). Connected tests include 1,872 expanded physical parity equations. The rank characterization was checked on 4,152 assignments, including every word on a three-cell ring. At 256 cells the exact binomial upper bound on passing is \(3.3411550\times10^{-9}\). On the degree-64 linear fixture, 12,480 distinct variable pairs and 29,120 syndrome coordinates were checked, and one literal draw lost 527 of 4,160 old clauses. The exponential claim follows from the bounds above. [Decoder](../experiments/random_column_bases_on_affine_sat.py) · [Reproducible checks](../experiments/check_random_column_bases_on_affine_sat.py)
