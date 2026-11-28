# Uniform clause-forest draws after signed implication contraction

Even after a sampler recovers signed equivalences and groups clauses of identical support, an exponentially small fraction of the satisfying words of every maximal incidence forest can pass the original free-copy verifier. On the connected satisfiable family below, every order of the grouped tables gives
\[
 \Pr\{\ell_{\rm old}<gs\mid\text{forest}\} < (4/5)^k .
\]
There are \(767k\) distinct proper old clauses, each old variable occurs at most six times, and \(\ell_{\rm old}\) counts their failures after the public lift. A second presentation has maximum degree four already **before** the public occurrence splitting and gives a bound of \((99/100)^k\). Both bounds hold with any choice of the private padding values. [Free-copy verifier](checking-the-free-copy-of-the-augmented-endpoint-ring.md) · [Proper frontend](passive-and-no-sampling-on-the-augmented-port-window.md)

The sampler starts with the width-at-most-three source. It computes the strongly connected components (SCCs) of the binary implication graph and identifies each equivalent literal with its signed class. It substitutes those literals, drops tautologies and imposes all clauses with the same remaining set of variables as a single allowed-assignment table. It visits the tables in any order, retaining each one whose whole incidence star preserves acyclicity. It draws uniformly from all assignments satisfying the retained tables, including the free variables, and lifts that draw using the known compiler map. The successive claims concern this choice of center word. The event bound also gives a full physical second-moment obstruction, including for a proposal with a full-support fallback.

## A connected satisfiable source with opposite uses of the same bit

Use \(k\ge3\) cells arranged on a cycle. Each has three hub bits \(a,b_+,b_-\), an alias \(w\), and \(D=40\) distinct bits \(c_1,\ldots,c_D\). Print the two binary clauses \(b_-\lor w,\ \neg b_-\lor\neg w\), which force \(w=\neg b_-\). For each \(i\) print
\[
        a\lor b_+\lor c_i,\qquad a\lor\neg w\lor\neg c_i .                \tag{1}
\]
At each of the three hubs \(x\) introduce three separate pairs of auxiliary bits \(u,v\). For each pair print the following three ternary clauses on the same support.
\[
       (\neg x\lor u\lor v),\qquad
       (\neg x\lor u\lor\neg v),\qquad
       (\neg x\lor\neg u\lor v).                                       \tag{2}
\]
Their exact table gives four fillings when \(x=0\) and one filling, \(u=v=1\), when \(x=1\). Finally put \(\neg a_j\lor\neg a_{j+1}\) on each link of the cell cycle. Every variable occurs with both signs and every clause uses distinct variables. Taking \(a=w=0\), \(b_+=b_-=1\), and all other bits one satisfies the entire source.

The only nontrivial signed identifications are \(b_-=\neg w\) and their complements. The links only have arcs from positive \(a\) to negative \(a\). Substitution removes the two alias clauses and restores the two opposite uses of \(c_i\) in (1). Grouping retains exactly one five-entry table on each support (2), the \(2D\) seven-entry tables (1) per cell and the \(k\) link tables.

Every maximal greedy forest has the following properties.

- It contains every table (2), since both of its auxiliary variables are private.
- It contains exactly one positive and one negative occurrence of a \(c_i\) from (1) in each cell. Two tables of the same sign share the two hubs \(a,b_\pm\). Two tables on the same \(c_i\) share \(a,c_i\). Either pair creates an incidence four-cycle. If one sign were missing, its hub \(b_\pm\) would be connected only to its private tables. At least one \(c_i\) would also be isolated, since the other sign can occur at most once. The corresponding table could still be added.
- It contains \(k-1\) links. Only the links can connect different cells, and maximality makes their projection a spanning tree of the cycle.

In particular the two retained \(c_i\)'s in each cell are distinct. Arbitrary signed gauges of variables and permutations of input rows preserve these conclusions by bijection.

## The conditional bias and the original verifier threshold

Fix the entire forest. Sum **all** \(c_i\)'s and private field auxiliaries before conditioning on hub values outside a cell. Write \(B=4^3=64\). Each zero hub brings weight \(B\) from its three tables (2). When \(a=0\), the selected \(c_i\) on each sign has one choice for \(b_\pm=0\) and two for \(b_\pm=1\). When \(a=1\), both selected bits have two choices. The other \(D-2\) bits always have two choices each. Suppress \(2^{D-2}\). Among the allowed external assignments, \(a=0\) always satisfies the retained links and \(a=1\) is either allowed or forbidden. The all-zero hub event \(E_j\) has weight \(B^3\). Its minimum conditional probability is therefore
\[
 p_*=\frac{B^3}{B(B+2)^2+4(B+1)^2}=\frac{65536}{73921}>\frac78 .       \tag{3}
\]
The minimum is attained with both neighboring \(a\)'s zero. The bound persists after conditioning only on earlier cells' hub events by averaging. On \(E_j\), the two clauses (1) reduce to \(c_i,\neg c_i\) for every \(i\), so the source loses exactly \(D\) of these rows whatever the \(c_i\) values.

Before the public transformation there are \(2D+27=107\) ternary clauses and three binary clauses per cell, including its share of the links. All variables occur at least twice, with a total of \(3(2D+27)+6=327\) occurrences per cell. The public split makes a clone per occurrence and a directed cycle on every fiber. It therefore prints 327 consistency implications per cell. Completing every binary row to width three with both signs on its own pad gives
\[
                 m/k=107+2(3+327)=767 .
\]
Every printed row has three distinct sites. Each work clone is in one ternary row or two padded binary rows and four padded consistency rows. Each pad occurs twice. The incidence graph is connected. With coherent clones the consistency loss is zero. A false binary clause loses exactly one of its two padded rows for either pad bit. Thus the printed loss equals the original source loss for every lifted word. The ordinary zero gauge preserves it exactly. [Public splitting, padding and gauge](passive-and-no-sampling-on-the-augmented-port-window.md)

Put \(S=\sum_j{\bf1}_{E_j}\). The published \(s=7m\) and \(g=\min(\gamma,1/32)/7\) give \(gs\le767k/32\). A pass requires \(S<767k/1280<3k/5\). From (3), successive conditioning gives \(\mathbb E[t^S]\le(1-p_*+p_*t)^k\) for every \(0<t<1\). At \(t=1/4\),
\[
   \Pr\{\ell_{\rm old}<gs\mid\text{forest}\}
       \ \le\big[4^{767/1280}(1-3p_*/4)\big]^k
       <\big[4^{3/5}\,11/32\big]^k <(4/5)^k .                         \tag{4}
\]
The last comparison is \(4^3 55^5<128^5\). This bound allows random table order and polynomially many attempts with fresh uniform satisfying words on forests chosen from earlier results.

Each of the \(D\) failed work rows in a zero cell consists of its own three occurrence clones. All these failed ternaries are pairwise disjoint after the public split, even when their original sites were shared. Changing \(r\) arbitrary **printed center bits** can fix at most \(r\) of them. For any fixed \(\delta<40p_*-767/32=11.49397\ldots\), a full-word repair of up to \(\delta k\) such bits still has success at most \(e^{-c_\delta k}\). This follows by applying the same tilt with \(t<1\) close to one at the threshold \(S<(767/32+\delta)k/40\). A coherent change of a pre-split hub can change many occurrence clones and has its corresponding printed Hamming cost.

Let \(\pi\) be the augmented physical law and \(q\) any proposal completing these centers. The true center marginal passes on YES with probability at least \(1-8\,2^{-3N/64}\) for all sufficiently large inputs at the original fixed strengths. Cauchy–Schwarz on the passing event gives
\[
      \sum_x\pi(x)^2/q(x)\ \ge (1-8\,2^{-3N/64})^2(5/4)^k .
\]
The same bound admits full support. Mix in a uniform draw on all printed centers with any input-dependent positive probability and complete with full support. In each original clone cycle choose alternate disjoint directed edges, taking \(\lfloor d/2\rfloor\) from a fiber of size \(d\). The three hubs and their alias have degrees \(91,49,11,42\) (the list comprises \(a,b_+,b_-,w\)). The forty \(c_i\)'s have degree two, and eighteen field auxiliaries have degree three. Thus there are \(153k\) disjoint consistency edges. The uniform printed word violates each with independent probability \(1/4\), and each violation costs one printed row regardless of the padding. At \(t=2/3\) its passing probability is at most \([(3/2)^{24}(11/12)^{153}]^k<(4/5)^k\). Any mixture of the two center laws inherits (4)'s final bound. [Physical center event and size parameter \(N\)](checking-the-free-copy-of-the-augmented-endpoint-ring.md)

## A presentation with four occurrences per input variable

Keep the same cell with \(D=512\). Before the public split, divide the occurrences of each name of degree greater than four into chunks of at most two. Give each chunk a separate name, and put a directed cycle of **binary implications** through its chunks. If a name has degree \(d\), this adds \(\lceil d/2\rceil\) binary rows. The source now has maximum occurrence four and remains connected and satisfiable. Its binary SCCs restore exactly the previous names, including the opposite alias. The tables and their forest law are therefore identical after contraction.

For this even \(D\), the four original name degrees are \(2D+11,D+9,11,D+2\). Their new cycles contribute \(2D+18\) binary rows per cell. Each added row costs two work rows plus four consistency rows under the public map because all its sites belong to nontrivial fibers. The total is \(14D+207+6(2D+18)=26D+315=13627\) printed rows per cell. On \(E_j\), \(D=512\) actual work rows still fail. The necessary upper fraction is \(13627/16384<5/6<p_*\). At \(t=2/3\), \((3/2)^5(1-p_*/3)^6<(99/100)^6\) gives an explicit passing bound of \((99/100)^k\). The printed degree is at most six in this presentation as well.

## An exact distribution and two positive controls

The full signed-quotient loss law is independent of forest order on this family. Label the path of retained links \(1,\dots,k\) so that the omitted link is \(k,1\). After fixing the bit \(a\), the polynomial weighting each cell filling by \(t\) to its original failed-row count is
\[
 \begin{aligned}
  P_0(t)&=2^{D-2}B^3t^D+2B^2(1+t)^{D-1}+2^D B,\\
  P_1(t)&=2^D(B+1)^2 .
 \end{aligned}
\]
For \(a=0\), two zero side hubs cost exactly \(D\). With one zero side hub its selected \(c_i\) is forced, and each of the other \(D-1\) bits can fail one clause or pass both. Two one side hubs pass every petal. At \(a=1\) all petals pass. The whole native loss histogram is given by the coefficients of
\[
 Z_k(t)=\sum_{\substack{a_1,\ldots,a_k\\a_i a_{i+1}=0,\ i<k}}
         t^{a_1a_k}\prod_{i=1}^k P_{a_i}(t).
\]
The last power prices the omitted binary link. Division by \(Z_k(1)\) gives the exact probabilities, since every quotient filling has equal weight under the retained forest. For \(D=40\), the exact probabilities of loss below the largest verifier threshold \(767k/32\) are \(0.02166648184\) at \(k=3\), \(0.005638664184\) at \(k=5\), and \(0.0000337306809\) at \(k=14\), to the digits shown.

On the earlier bidirectional implication cycle, contraction puts every literal in one complementary pair of classes. Every source clause becomes tautological. Both choices of its one fair quotient bit give a perfect printed lift under every signed site gauge. [Earlier printed-cycle experiment](sampling-a-forest-of-printed-sat-clauses.md)

On the present family, the joint effect of each opposite pair (1) can also be computed from its two clauses. Existentially eliminating \(c_i\) gives exactly \(a\lor b_+\lor b_-\), and for fixed hubs the least loss of (1) across all \(i\) is \(D\,{\bf1}_{a=b_+=b_-=0}\). Group these equal resolvents. Every maximal forest now includes the single three-hub obligation in each cell because its side hubs have only private attachments. It also includes all fields and all but one link. Satisfying the retained tables and reconstructing each \(c_i\) therefore gives at most one failed old row. If the omitted link fails, set \(a=0,b_+=b_-=1\) in one incident cell and fill its field pairs with ones. All links incident to that cell then pass and its \(c_i\)'s are unrestricted. This constructs a perfect printed word in linear time from the supplied presentation. A family on which this additional two-clause elimination fails would test a different sampler.

The reproducer implements signed binary contraction, literal substitution, exact table grouping, whole-table greedy selection and uniform integer-message sampling. It checks both lifts on 32 gauged cycles, every microscopic word on the two small cell forests, all 24 choices of a missing link and retained sides on the three-cell control, and the three full loss histograms. It also reconstructs perfect words after resolving the opposite pairs, including when the omitted link initially fails. The 51 ordinary and degree-four draws were checked against 392,627 literal printed rows. [Executable reproducer](../experiments/sampling_a_forest_after_literal_contraction.py)

    python3 -B experiments/sampling_a_forest_after_literal_contraction.py
