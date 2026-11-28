# Gluing local projections of two ternary kernel words

Let a positive four-site system have incidence matrix \(A\) over \(\mathbb F_3\). Given \(u,v\in\ker A\) with joint full support, label each site \(i\) by \(p_i=(u_i,v_i)\ne0\). A patch is a sign word \(s_i\in\{1,-1\}\) such that for each block \(r\) there is a linear functional \(t_r\) on the ternary plane with \(s_i=t_r(p_i)\) at all four of its sites. A patch is a perfect native word, since its four signs have sum zero modulo three. The functionals may differ on different blocks.

### Exact local decoder

At a block the four nonzero vectors sum to zero. They occupy at most three of the plane's four projective directions. Indeed, representatives of all four would be \(a(1,0),b(0,1),c(1,1),d(1,-1)\) with \(a,b,c,d\in\{1,-1\}\). The sum condition gives \(a=-(c+d)\) and \(b=-(c-d)\), one of which would vanish.

With one direction, the local sign possibilities form one complementary pair. With three directions, the kernel of a successful functional must be the missing line. Exactly two opposite functionals have that kernel, again giving one complementary pair. With two directions the functional's nonzero values on their representatives can be chosen independently. Signs within either class are then tied up to the known sign of the vector. In each case the complete local relation consists of signed equalities between sites. Enumerate the eight nonzero functionals per row, retain their zero-free tuples and add each forced equality or opposition to a graph on the sites. A traversal in linear time either orients every component consistently, producing a patch, or returns a cycle whose signs multiply to minus one. This is exact for the supplied labels. Exhaustion gives 312 ordered plane rows with two sign profiles and 144 with four. [Finite checks](../experiments/ternary_cover_patches.py)

### A failing cover on actual YES instances

Use the compiler's five-row equality gadget. Number its two ports 0,1 and its nine internal edges 2 through 10 in lexicographic order on \(K_5\) with edge 01 deleted. The ordered site labels below, recorded in ternary coordinate pairs, have the same vector at both ports.

\[
  (12,12,20,22,12,02,01,21,12,02,01).
\]

Here \(12\) denotes \((1,2)\). Every vector is nonzero and each of the five rows sums to zero. In vertex rows 1,3,2 respectively, all zero-free linear projections give \(s_5=-s_6,\ s_6=-s_8,\ s_8=-s_5\). These three requirements contradict one another. Take any satisfiable compiler input containing an equality gadget and a perfect native witness on its unregularized output. Use the vector \((1,2)\) times the witness everywhere. Replace the gadget's nine internal sites by the table scaled by its common terminal sign. Its port vectors agree with the previous assignment. Checkerboard both coordinate words on the 16-copy regularization. This yields a genuine YES, with every site covered by two kernel words, on which even independently choosing a functional at every block cannot produce a perfect word. The certificate concerns this specific cover.

### Moving all remaining compatibility to the source

Choose one pair of literal occurrences in each original NAE triple and require those two evaluated signs to be opposite. There is a polynomially constructed full cover of the genuine cubic compiler output on which a patch exists **exactly when these chosen signed edges are jointly consistent on the source variables**. This constructs a checkable candidate that admits two of the three complementary NAE profiles per triple.

First, for arbitrary nonzero vector labels on the two ports of an equality gadget, a joint cover exists whose patch relation on the ports is exactly sign equality. Apply an invertible change of basis to the following three tables. They represent the orbits of ordered nonzero port pairs under \(\mathrm{GL}(2,3)\). The first two entries are the ports, adjacent digits denote plane vectors, and the remaining entries follow the edge order above.

| Port relation | Eleven vector labels | One patch in site order |
| --- | --- | --- |
| Equal | 10 10 01 10 12 21 01 01 20 21 02 | + + − + − + − − − + + |
| Opposite | 10 20 01 20 02 21 11 11 10 01 22 | + + − − + + − − + − + |
| Independent | 10 01 01 11 11 11 11 10 10 11 01 | + + + − − − − + + − + |

Each row sum vanishes and the exhibited sign word is locally attained in every row. Its global negative is also a patch. Conversely, every patch gives a balanced sign word on the gadget, which already forces equal port signs. Hence each port-sign relation is exactly the claimed one. Realize the opposition gadget with central labels \(a,a,-a,-a\) for a fixed nonzero \(a\). Its four equality gadgets with the indicated port vectors give the exact relation of opposite outer signs.

In a work block put independent vectors \(a,b\) on the first of the chosen pair and the remaining third terminal. Put \(-a\) on the other of the pair and \(-b\) on the private fourth. The projected signs on \(a,b\) are independent, so the only public restriction is opposition of the chosen pair. Assign a fixed nonzero vector to every internal connector vertex. Use the good port tables on each equality and the opposition construction on the negative top links. Actual terminal signs on a perfect patch therefore agree with a single source sign per variable after literal polarity. Conversely, consistent source signs extend separately through every connector and work block. Extend the two cover coordinates to the cubic output by the usual checkerboard rule. A patch on one old copy extends by the same checkerboard, including at fillers, whose labels are alternating copies of a single nonzero vector. A patch on the full output restricts to a patch on the first copy. [Compiler layout](cubic-monotone-four-site-sat-gap.md)

Given a proposed pair choice, parity traversal either yields a native witness or exhibits a conflicting signed cycle. The minimum number of frustrated selected edges, optimized jointly over the selections and source signs, equals the source's minimum number of rejected NAE clauses. Every monochromatic triple frustrates its selected edge. Conversely, for any source assignment one can choose an opposite pair in every passing triple. Thus the choices preserve the original source gap. Correcting the connectors is available at constant cost per gadget. The remaining decision is choosing which public pair to preserve across the original clauses.

The checker compares all 27 selections on each of two three-clause sources, including signed top links. It finds 23 feasible selections on the positive source and 19 on the signed one, in exact agreement with the full 8,640- and 9,632-site patch tests. [Reproducer](../experiments/ternary_cover_patches.py)
