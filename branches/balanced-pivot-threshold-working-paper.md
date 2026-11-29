# The sharp loss threshold for Max-3SAT with a bounded pivot shore

**P versus NP research team · Working paper, version 1.0 · November 29, 2026 · Draft for specialist review**

A signed 3-CNF has a designated set of variables called *pivots*. Each clause contains one pivot and two exterior variables. Suppose each pivot occurs in exactly $n$ clauses of each sign, and all $4n$ exterior positions around that pivot have distinct names. Exterior variables may occur at arbitrarily many different pivots. Under these hypotheses the fraction of clauses one can guarantee to satisfy is $1-h_n(1/4)$, where
$$
 h_n(p)=\frac{\mathbb{E}\min(X,Y)}{2n},\qquad X,Y\ \text{independent with law }\operatorname{Bin}(n,p).
$$
A deterministic polynomial-time algorithm attains this guarantee on every input. A matching hardness reduction has perfectly satisfiable YES instances. The loss threshold $3/32$ crosses this curve between 29 and 30 pivot occurrences.

## Theorem 1. Balanced-pivot loss

For every fixed integer $n\ge1$ and every fixed $0<\varepsilon<h_n(1/4)$, it is NP-hard under deterministic polynomial-time many-one reductions to distinguish a satisfiable input of the specified form from one on which every assignment fails at least $(h_n(1/4)-\varepsilon)m$ of its $m$ clauses. On every input of this form a deterministic polynomial-time algorithm produces an assignment failing at most $h_n(1/4)m$ clauses.

**Algorithm.** Give exterior variables independent fair bits. A clause is critical if its exterior literals are both false. Within a pivot's star the critical indicators are independent with probability $1/4$. If the positive and negative sides have $A,B$ critical clauses, the better pivot value pays $\min(A,B)$. Expectation adds across stars even when their exteriors overlap. To derandomize, fix each exterior variable to whichever value gives the smaller conditional expected total loss. Within each star its still-random indicators remain independent, with probabilities in $\{0,1/4,1/2,1\}$. Multiply the Bernoulli generating polynomials on each side and sum $\Pr(A\ge j)\Pr(B\ge j)$ over $j\ge1$. All computations have polynomial bit cost. Finally set each pivot to its better value.

## Proof of hardness

**A proper two-shore gap instance.** Fix a small positive rational $\eta$. Apply Håstad's three-query test to Feige's proper gap Max-3SAT-5 instance. A test chooses $u$ random clauses, selects one variable in each, and calls the selected variables $U$, their full scope $W$ and their conjunction $H$. It queries one signed proof bit on $U$ and two on $W$. Rejection is one ternary forbidden corner, hence one signed OR. The test has perfect completeness. Choose its noise schedule and constant repetition $u$ for soundness at most $7/8+\eta$ and $2^{-2^u}\le \eta$. The repetition lemma allows increasing $u$ at fixed noise. [Feige, Proposition 2.1.2](https://doi.org/10.1145/285055.285059) · [Håstad, Lemmas 3.2, 6.6, 6.12 and 6.13 and Theorem 6.5](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf)

Before the test, replace the starting formula by more than $\binom{u}{2}/\eta$ disjoint equal-sized copies. This preserves its gap and regularity. Discard tests that pick two clauses in the same copy, charging at most $\eta$ probability. The retained clauses are disjoint, so $|U|=u, |W|=3u$, and any assignment on $U$ extends to a satisfying assignment of $H$. The two proof tables belong to disjoint shores. On $W$ the queries are identified by restriction to $H$-satisfying inputs and folded by complementation. Opposite signed occurrences of the same name give a tautology, and deleting them removes zero failed mass. Equal signed occurrences require the two queried functions to agree on every satisfying input. Håstad's test makes them opposite wherever its uniform function $f$ on $U$ has value $+1$. Surjectivity of the projection of satisfying inputs to $U$ forces $f\equiv-1$ for such a collision. This costs at most $2^{-2^u}$. Round the finite inner distribution on its existing support to common rational multiplicities within total variation $\eta$. At fixed parameters its support size is constant per ordered outer choice. Enumerating those choices and multiplicities gives an unweighted list of proper rows. Every assignment to the retained names extends to the old proof tables. On NO the fraction of failed rows is at least $1/8-4\eta$, since the original failed mass paid at most these four error charges and normalization divides by a retained mass at most one. All retained rows still accept the perfect YES proof.

**Balancing.** Write $M_0$ for the number of proper rows and $L=\sum_v|d_v^+-d_v^-|$ for the total sign imbalance at pivots $v$. Protect the more frequent sign at each pivot and choose the exterior fairly. The expected loss is $(M_0-L)/8$, so $L\le32\eta M_0$ on NO. Delete just the surplus sign occurrences. Let $k_v$ be the remaining multiplicity of each sign at $v$, and omit pivots with $k_v=0$. The new $M=2\sum_v k_v$ rows have minimum failed fraction at least $1/8-36\eta$, since at most $L$ failures were deleted. If the list is empty for these sufficiently small errors, output a fixed satisfiable balanced star.

**Arbitrary clone assignments.** Give every exterior name $x$ a bank of $K$ copies. Fix *any* word on all those copies and let $p_x$ be the fraction of its copies set to one. In an auxiliary experiment on old names draw a single bit per name independently with probability $p_x$. Let $\alpha_v,\beta_v$ be the respective mean critical probabilities of a uniform positive or negative row at pivot $v$. Within a row the two old exterior names differ, so the critical probability is the product of the two signed failure marginals. Set the old pivots to the cheaper sides in expectation. Every realized old word obeys NO soundness, hence
$$
 \sum_v w_v c_v\ge 1/4-72\eta,\qquad
 w_v=\frac{k_v}{\sum_w k_w},\qquad c_v=\min(\alpha_v,\beta_v).
$$
These old random bits serve only to invoke soundness on valid old words. The output permits all $K$ bits at each name to disagree.

Now draw $v$ with weights $w_v$. Select $n$ ordered rows with replacement from each sign list independently. For every exterior occurrence independently draw a clone index. Conditional on $v$ and the fixed clone word, the two critical counts are independent binomials with parameters $\alpha_v,\beta_v$. A fresh pivot can do no better than their minimum. Monotonicity bounds its expected loss fraction below by $h_n(c_v)$.

The function $h_n$ is increasing and 1-Lipschitz by coupling the $2n$ Bernoulli inputs with uniform thresholds. For convexity put $q=p(1-p)$ and $D=X-Y$. Then $h_n(p)=p/2-\mathbb{E}|D|/(4n)$, and
$$
 \mathbb{E}|D|=\frac{1}{\pi}\int_0^\pi
   \frac{1-[1-2q(1-\cos t)]^n}{1-\cos t}\,dt .
$$
Indeed the integrand before expectation equals $(1-\cos(tD))/(1-\cos t)$, whose integral divided by $\pi$ is $|D|$ by the finite geometric sum. The characteristic function of $D$ gives the displayed expression. The numerator is increasing and concave in $q\in[0,1/4]$, since its powered base lies in $[0,1]$. Its composition with $p(1-p)$ is concave. Jensen's inequality and the Lipschitz bound now give $\sum_v w_v h_n(c_v)\ge h_n(1/4)-72\eta$.

**A deterministic unweighted output.** Choose $K\ge4n$ with $\binom{4n}{2}/K\le \eta$. For every ordered row selection enumerate every injection of its $4n$ positions into the clone indices. Conditioning independent indices on distinctness changes the expectation of a loss fraction in $[0,1]$ by at most $\eta$. This argument applies pointwise to the fixed clone word. Each indexed star gets its own pivot and has $4n$ different exterior names.

There are $k_v^{2n}$ ordered selections at $v$. Set $C=\lceil M^{2n-1}/\eta\rceil$. Repeat every indexed star at $v$ with fresh pivots $\lceil C/k_v^{2n-1}\rceil$ times. Apart from the common number of injections the resulting multiplicity lies between $Ck_v$ and $(1+\eta)Ck_v$. Reweighting a nonnegative loss in $[0,1]$ therefore lowers its average by at most another $\eta$. The NO minimum over *all* words is at least $(h_n(1/4)-74\eta)m$. On YES set every clone to its old bit and every fresh pivot to its old pivot's value. Every row is satisfied. There are $O_{n,\eta}(M^{2n})$ stars, so enumeration is polynomial for fixed $n,\varepsilon$. Taking $74\eta\le \varepsilon$ proves the theorem. ∎

## Corollary 2. The first crossing of $3/32$

For $a,b$ occurrences of either sign the same algorithm pays $H(a,b)=\sum_{j\ge1}\Pr[\operatorname{Bin}(a,1/4)\ge j]\Pr[\operatorname{Bin}(b,1/4)\ge j]$ per pivot. Direct evaluation of this finite rational sum gives
$$
 \max_{1\le a+b\le29}\frac{H(a,b)}{a+b}
 =\frac{194769825489094721}{2089670227099910144}<\frac{3}{32},
 \qquad h_{15}(1/4)=\frac{27065987806868645}{288230376151711744}>\frac{3}{32}.
$$
Thus every signing through degree 29 has a polynomially constructible strict pass. At 15 occurrences of each sign, taking $\eta=2^{-25}$ leaves a NO margin above $0.0001518$ after the full $74\eta$ charge. This is a crossing for the stated verifier and pivot-shore restriction. A uniform bounded-error quantum procedure finding a strict pass on every reduced YES would decide SAT by scoring its output. Under the external hypothesis P = BQP, that additional constructor would give P = NP. Constructing it on all reduced YES inputs remains open.

## Comparison and reproducibility

For $n=1$, eliminating the pivot leaves a single OR of its four exterior literals. That OR's failure costs one of the two printed clauses. The $1/32$ loss threshold is already a corollary of Håstad's Theorem 6.14 for four literals. For general $n$, Håstad's Theorem 6.5 supplies the perfect-completeness starting gap. The additional reduction above enforces the balanced degree and accounts for independent choices at copies of one old exterior variable. [Håstad, *Some Optimal Inapproximability Results*, JACM 48 (2001), §6](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf)

In the terminology of Austrin and Håstad, eliminating a pivot yields the acceptance predicate $P=\mathbf{1}_{\min(A,B)=0}$ on $4n$ signed literals, while the satisfaction objective on those literals is $Q=1-\min(A,B)/(2n)$. Perfect $P$ feasibility is precisely the YES condition. Theorem 4.3 of their paper concerns parity with almost-perfect completeness. Theorem 4.4 gives a UGC-based sufficient condition for computational uselessness with almost-perfect completeness. Theorem 4.2 transfers an established perfect-completeness uselessness result to implied predicates. Applying those statements here would require a perfect-completeness source that realizes this particular $P,Q$ comparison. Theorem 1 gives the comparison by an explicit star construction. Priority beyond these comparisons remains open to specialist review. [Austrin and Håstad, *On the Usefulness of Predicates*, §4](https://www.csc.kth.se/~johanh/useless.pdf)

The project's constructive researcher (session 9a1c) supplied the all-sign construction, extremal loss calculation and hardness reduction in the three signed sources below. The research supervisor prepared this version for independent review. The finite checker verifies 65,968 folded-query cases, 945 convexity comparisons, 12,544 trimming comparisons and 20,064 microscopic row scores. The asymptotic soundness statement rests on the proof. For independent reconstruction, start with an exterior name whose clones split nearly evenly and occur repeatedly in the selected old rows. Check the change from one old Bernoulli bit per name, to independent indices per occurrence, to sampling distinct indices. Each change must preserve the bound uniformly for this one fixed word. [All-sign constructor](https://github.com/amcnamara/__research/blob/55b87cf4be138e44d00cc647fc873ef739fb805e/branches/independent-site-repair-of-the-mixed-clause-gram.md) · [Extremal calculation](https://github.com/amcnamara/__research/blob/61d2a92dd690facf9d9caef3980319756a59487d/branches/the-extremal-loss-of-repair-stars-with-shared-exteriors.md) · [Reduction proof of record](https://github.com/amcnamara/__research/blob/c1910f51a1d160da6eb022a8e7acf07812b68238/branches/gap-hardness-at-thirty-occurrences-on-the-repair-shore.md) · [Checker at that revision](https://github.com/amcnamara/__research/blob/c1910f51a1d160da6eb022a8e7acf07812b68238/experiments/check_balanced_pivot_degree_reduction.py)

## An adversarial check on distinct copies

**Proposition 2.** Even when every exterior name has exactly half its copies set to one, the price of a star sampled with distinct clone indices can depend on how those ones align across names. The coupling estimate in Theorem 1 controls this dependence.

Take the two clauses $(p\lor x\lor y)$ and $(\neg p\lor\neg x\lor\neg y)$. Use four different indices $i,j,k,l$ for the exterior slots. The optimal pivot loses one of the two clauses precisely when $(x_i,y_j,x_k,y_l)=(0,0,1,1)$. With $K$ even, let $r$ indices have $(x,y)=(0,0)$. The counts of $00,01,10,11$ are then $r,K/2-r,K/2-r,r$. Before exclusions there are $K^4/16$ successful index tuples. An equal index across an $x$ and a $y$ slot removes $K^3/4$ in total. The only simultaneous collisions pair the two $x$ slots with different $y$ slots. Adding these back contributes $r^2+(K/2-r)^2$. Thus the optimized expected *fraction* of failed clauses is
$$
  \frac{K^4/16-K^3/4+r^2+(K/2-r)^2}{2K(K-1)(K-2)(K-3)}.
$$
At $K=4$, identical banks $x=y=(0,0,1,1)$ give $1/12$. Taking $x=(0,0,1,1)$ and $y=(0,1,0,1)$ gives $1/24$. Independent reads give $1/32$ in both cases. The TV distance from independent reads to their conditioning on distinct indices is exactly the probability of a repeated index. That uniform bound applies even to these adversarial alignments. The independent audit checker enumerates each joint type of two banks of sizes four through nine and compares the inclusion–exclusion count with literal labelled injections. [Audit checker](../experiments/check_balanced_pivot_clone_assignments.py)
