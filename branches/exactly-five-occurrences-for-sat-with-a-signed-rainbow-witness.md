# Exactly five occurrences for SAT with a signed rainbow witness

**Theorem.** Given a proper signed 3-CNF with each variable occurring exactly five times, it is NP-hard to distinguish these two promises.

* On YES, each variable admits an ordered pair of different colors in \(\{0,1,2\}\), one for each literal sign, so that every received clause sees all three colors.
* On NO, the ordinary Boolean formula is unsatisfiable, with opposite signs interpreted as complementary bits.

On YES the requested output can be *any* ordinary satisfying Boolean word. A polynomial-time classical algorithm returning such a word on every strong YES would imply \(P=NP\). A bounded-error quantum polynomial-time constructor on every strong YES exists if and only if SAT is in BQP. For the forward implication run the constructor and verify its complete word. Every NO rejects every word. For the reverse implication use the SAT decider and standard amplified search by fixing variables. The premise \(P=BQP\) alone does not decide whether such a constructor exists.

The source is positive cubic exact-one SAT. The reduction has a connected comparison calculation inside each old clause and preserves both literal signs through all auxiliary and padding steps. The quantitative control below has an ordinarily unsatisfiable output admitting a low-loss word on both native printers. Hardness of returning an *exact* word and hardness of the project's prescribed extensive verifier gap are different claims. [Cubic source theorem, §3.1](https://arxiv.org/pdf/math/0003039) · [Signed template and five-bit decoding](the-occurrence-cost-of-the-signed-rainbow-promise-for-sat.md) · [Executable five-use reduction](../experiments/exactly_five_uses_for_sat_with_a_signed_rainbow_witness.py)

## Nine winners using at most five occurrences per site

Use the 27 color strings, 108 comparison sites and first parallel triangle factor of the six-use construction. An oriented comparison \(u>v\) receives honest color \(u_k\) when the true position in this exact-one clause is \(k\). In every first-factor triangle print the two ternary clauses forbidding its cyclic orientations. Each of the nine triangles then has a vertex beating its two neighbors in that triangle. We must force that vertex to beat the other six neighbors in the whole graph, and to issue the port bits needed by the adjacent old clauses. [Former six-use construction and independent-set proof](six-occurrences-suffice-for-sat-with-a-signed-rainbow-witness.md)

Fix the direction \(p=(1,1,2)\), let \(v=u+p,w=u-p\), and write \(x=(u>v)\), \(y=(u>w)\). Introduce two distinct fresh variables \(A,B\) with the same honest ordered pairs of colors as \(x,y\). Print
\[
           (\neg x,\neg y,A),\qquad (\neg A,\neg y,B).
\]
A winning \(u\) forces both \(A\) and \(B\) true. Each root edge serves as \(x\) at one end and \(y\) at the other, hence has exactly five uses including its two cycle tests. The two clauses have honest tails \(v,w,u\), distinct in every coordinate. No Boolean equality between separately named copies is assumed.

From an active pair \((C,D)\), whose colors have the same two types as \((x,y)\), create a pair \((C',D')\) of the same types using the two clauses \((\neg C,\neg D,C')\), \((\neg C,\neg D,D')\). The initial pair creates one child, that child creates two, and its first child creates two more. This gives three terminal pairs. Every newly created noninitial site is defined once, and each creates at most two pairs at a cost of four further uses. In the initial pair, \(A\) has one additional use defining \(B\) but the pair creates just one child. Each terminal pair can force four outputs \(E\) using \((\neg C,\neg D,E)\) once per output. All these clauses see the same three honest tails when \(E\) is a comparison out of \(u\).

At each vertex, force its six off-factor comparisons and all outward comparisons there on the two incident sets of five-bit ports per old position. The literal code has between six and twelve tasks at every vertex. Thus three terminal pairs suffice. An off-factor core edge receives the two opposed implications, one from each end. If adjacent vertices were both root winners, the corresponding Boolean comparison would be forced in both directions. The nine root winners are consequently an independent set of size nine in \(K_3^{\times3}\). They are a coordinate slice \(\{u:u_k=c\}\), by the elementary least-eigenvalue proof in the signed-template note. This argument applies to **all** Boolean satisfying assignments, including nonwinners with arbitrarily inconsistent auxiliary bits. Only implications from actual winners are used.

## Pairwise interface counts and both signed directions

The five width-two edges are \((00,12),(01,20),(02,10),(02,21),(10,21)\). At old position \(j\) use the embedding with entry \(a_{\mathbf1[k=j]}\) in coordinate \(k\). Under either of the two possible values \(t=\mathbf1[k=j]\), and for every winner color \(c\), the port bits must belong to the cube selecting every endpoint equal to \(c\) in coordinate \(t\). The two unions of three cubes for \(t=0,1\) are disjoint. At each old variable with incident clauses \(P,Q,R\), allocate a five-site interface for each of the three *pairs* \(PQ,QR,RP\). A clause issues the two adjacent interfaces at that variable. Each output site appears twice in each of two blocks, for four uses overall.

For a satisfying source word color the two signs of **every** comparison, output and auxiliary site by the two indicated endpoint colors at the local true index \(k\). The endpoints differ in every coordinate. On either side of a shared port both colors depend only on the same old bit. Transitivity clauses see the three vertices of a first-factor triangle. Every remaining clause sees \(v,w,u\) of such a triangle. This proves strong completeness on all honest choices. Comparing the two actual colors in a fixed order yields an ordinary word, since the least color in every clause wins.

In the other direction any satisfied block puts both of its interfaces at each incident variable in the uniquely determined role. Decode each five-bit bank independently, using zero on an unused pattern. Take the majority over the three banks of each old variable. A satisfied block controls two votes, hence all its decoded old bits are correct, whatever happens elsewhere. Each violated decoded exact-one clause charges one distinct violated printed clause. In particular the weak output is unsatisfiable whenever the source is.

Each old clause prints 564 proper signed rows. Of the 462 local names, 30 are the twice-used output ports. The other 432 are private. For an \(m\)-row cubic source there are \(447m\) sites with the following full multiplicities before padding.

| Occurrences | Sites per old clause, averaged over the whole print |
| ---: | ---: |
| 1 | 34 |
| 2 | 81 |
| 3 | 61 |
| 4 | 42 |
| 5 | 229 |

The sum of incidences is \(1{,}692m=3\cdot564m\). Apply the fifteen-copy regularizer to this signed formula. Its layer-shift triples have three positive literal colors that are rotations by 0, 1 and 2 of the original positive color at one site. Both colors of every old site rotate together. All copied old rows remain intact. The regular formula has **\(6{,}705m\) sites of degree exactly five and \(11{,}175m\) proper rows**. A satisfying Boolean word restricts to a satisfying word on each old copy. For an arbitrary word at least \(15h\) rows fail if every old exact-one assignment fails at least \(h\). This preserves the source fractional loss divided by 745 as a lower bound. The qualitative cubic planar hardness theorem used here supplies no extensive source gap.

## Same-size positive and negative prints

On six original names the positive source uses the six cyclic consecutive triples. The negative source uses \(012,013,045,145,234,235\). Both are cubic, simple and connected. The 64 original words give respective exact optima zero and two. Both under-five prints have 3,384 rows on 2,682 variables. A SAT solver evaluated their complete literal CNFs, returned a freely chosen satisfying Boolean assignment on the first and certified UNSAT on the second. The majority decoder on the solver's actual positive word satisfied the original exact-one clauses. Each of the three honest source assignments also produced a full signed coloring.

All 110,592 assignments to the twelve private signal bits at the 27 vertices were checked under a winning root. Every satisfying private assignment forced all its actual outputs. In each of the three old truth positions, the checker separately tested the signed colors of all 564 local rows. The regular prints have 67,050 distinct clauses on 40,230 sites each, and every site was counted five times, including the shared ports and all copies.

| Complete announced Boolean word | Regular old rows | Bare native, 1,273,950 rows | Decorated native, 1,676,250 rows |
| --- | ---: | ---: | ---: |
| Honest positive | 0 | 0 | 0 |
| Ordinarily unsatisfiable control | 120 | 120 | 120 |

For the negative control choose the first local position in every clause, retain the first of the two color pairs offered at every shared port, rotate across all fifteen copies, and compare actual endpoint colors. This leaves 36 nonrainbow rows before copying and exactly 120 Boolean violations after copying. Thus the exact minimum of the regular negative is between 30 and 120, already far below one sixteenth of its 67,050 source rows. The numeric NO promise in the theorem is ordinary UNSAT. Both native rows use the original named five-row paths, a common root and complete private words. Their matching losses measure the returned words under the same calibration. [Private, solver, degree and native checks](../experiments/check_exactly_five_uses_on_the_signed_rainbow_sat_promise.py)
