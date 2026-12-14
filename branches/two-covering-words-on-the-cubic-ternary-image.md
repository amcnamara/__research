# Two covering ternary codewords on every cubic gap output

Every output of the [positive cubic compiler](cubic-monotone-four-site-sat-gap.md) can be accompanied at construction time by two words $u,v$ in its ternary incidence kernel such that $`(u_i,v_i)\ne(0,0)`$ at every site. Both words are computable in linear time in the compiler output. This holds on YES and NO. Consequently on this explicit promise family it is NP-hard to distinguish ternary critical exponent one from two, even with a two-word cover supplied and with a fixed positive lower bound on the zero fraction of **every single word** on NO. The critical exponent is the minimum number of words whose supports cover the coordinates. The earlier reduction gives the single-word gap. The construction below supplies the additional promise. [Single-word loss bound](high-weight-words-in-the-cubic-ternary-kernel.md) · [Shiromoto, Proposition 2](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1889-02.pdf)

### Construct the cover

Mark one evaluated literal occurrence in each source triple. Before the sixteen-copy regularization, assign $u=-1$ to each mark and the private work fourth, and $u=1$ to the two unmarked terminals in the row. Assign $u=1$ to other connector vertices. At each opposition center use $u=(1,1,-1,-1)$ in its printed order. Give all these sites $v=0$.

Each equality gadget has two ports and nine internal edges. Order the latter as $02,03,04,12,13,14,23,24,34$ in $`K_5-01`$. Work modulo three. With first port $+1$, use the following templates.

| First-word ports | Internal first word |
| --- | --- |
| $(1,1)$ | $(1,2,2,2,1,2,2,1,1)$ |
| $(1,2)$ | $(0,0,2,1,2,1,0,2,1)$ |

When the first port is $-1$, normalize the two ports by negation, apply the table, then negate the first word inside. In both rows put $v=(1,1,1,1,1,1,2,2,2)$ on the internal edges. Direct addition gives zero block sums for both words. In particular $v$ is nonzero at every internal edge, and $u$ is nonzero at every other site. Lift both words by multiplying each copy by its checkerboard sign. Every filler sum vanishes and coverage is preserved.

### What one linear functional per block recovers

Allow each printed four-site block to apply its own linear functional on the column pairs $`(u_i,v_i)`$. Require all values to be nonzero and every shared site to receive the same sign in its incident blocks. For the constructed pair a consistent choice exists **if and only if** some source assignment has exactly the marked minority at each clause.

A consistent choice supplies a balanced physical sign word because the four vectors in each block sum to zero. In any one copy the equality gadgets enforce equal physical ports and opposition gadgets enforce opposite physical ports. This recovers a consistent assignment to source variables. Each work block has $v=0$, so its physical pattern is the chosen first-word pattern up to a common sign. The marked minority follows.

Conversely assume a compatible source word. Give all work and opposition centers their physical patterns and all connector vertices their physical signs from the usual perfect extension. Each center and work row can use the first coordinate or its negative. At every equality gadget its required physical ports coincide. For the equal artificial ports the first coordinate, with a common sign if necessary, suffices everywhere. For normalized artificial ports $(1,2)$, use the functionals with coefficients
```math
 (1,2), (2,0), (0,2), (1,2), (2,0)
```
at vertices $0,1,2,3,4$. Both physical ports then equal one, and the internal values at their two endpoints agree in the sequence $(2,2,1,2,1,2,1,1,2)$. Negate the first coefficient to undo any normalization and both coefficients to reverse the physical signs if needed. Thus the old rows glue. Lift the physical word using the same checkerboard signs. On a filler the four column pairs are checkerboard-signed copies of one nonzero pair, so one functional gives the required signed values at all four sites.

For fixed marks, source consistency is a linear-time signed graph test. Each clause equates its unmarked evaluated signs and opposes each to the mark. Check all equations after absorbing literal polarities. Choosing the marks remains a global search. For example the positive source $(1,2,3),(1,4,2)$ is satisfiable, but marking the third position of each row requires both $`x_1=x_2`$ and $`x_1=-x_2`$. On $n$ source variables and $m$ clauses at most $`2^{n-1}`$ of the $3^m$ mark tables can work, since each satisfying assignment and its complement give the same table. On an even cycle of $`n\ge6`$ variables print all $n$ consecutive positive triples. Alternating signs pass, the degree is three, and a uniformly independent mark at each clause succeeds with probability at most $(2/3)^n/2$. Even agreement on $`90\%`$ of the clauses is exponentially unlikely. For each complementary pair of variable assignments, prescribe its minority marks where it passes and fill the others arbitrarily. A table matching that assignment on all but $n/10$ clauses must lie in a ternary Hamming ball about the prescribed table. The ball has size at most $`2^{n[H_2(1/10)+1/10]}`$, where $`H_2`$ is binary entropy. Union over the $`2^{n-1}`$ assignments up to complement and use $`H_2(1/10)+1/10<\log_2(3/2)`$.

There is also a quantitative test for proposed marks. Suppose a word realizes the marked pattern on at least $`1-\varepsilon`$ of the source clauses. On every mismatched triple, including a monochromatic one, exactly two of its three signed pair equations fail. The normalized pair-error optimum is at most $`2\varepsilon/3`$. Minimize its unit-vector SDP relaxation and use random-hyperplane rounding. An edge with relaxed error $`e=(1-s\langle a,b\rangle)/2`$ for desired product $s$ has rounding error $`2\arcsin(\sqrt e)/\pi\le\sqrt e`$. Jensen's inequality gives expected fraction of mismatched *clauses* at most $`\sqrt{3\varepsilon/2}`$, up to arbitrary SDP accuracy. The native source failure fraction is at most that. Thus at a source gap $`g_F`$, an input-derived marking with $`\varepsilon<2g_F^2/3`$ by fixed slack gives an executable randomized below-gap decoder, with the actual loss checked after each draw. Obtaining those marks on arbitrary YES instances is open. [Goemans and Williamson, hyperplane rounding](https://math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf)

The finite check builds the compiler's actual regularized matrices and tests intersection of all row projections independently of the source sign solver. Each of the signed and unsigned four-variable controls admitted precisely five of nine marking tables. An unsatisfiable source yielded a covering pair on 22,784 sites. [Checker](../experiments/ternary_two_word_covers.py)
