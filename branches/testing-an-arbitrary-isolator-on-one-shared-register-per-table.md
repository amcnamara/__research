# Testing an arbitrary isolator on one shared register per table

December 15, 2026. Family 947. Working proof for `testing-an-arbitrary-pruner-on-one-shared-witness-register`.

## Consequences in witness arity

Let a randomized, possibly nonuniform, polynomial-size procedure read a Boolean circuit $H$ on $n$ input bits and output an arbitrary polynomial-size circuit specifying which of those words to retain. Count only retained solutions of $H$. All resource bounds are polynomial in the **description length** $L$. The lower guarantee $p(n)$ on expected score is in **witness arity** $n$ and holds on each satisfiable input of the indicated lengths for all sufficiently large $n$.

The score is one for exactly one retained solution and zero otherwise. Alternatively use the probability of forcing a fresh uniform parity of the [odd-power tags](one-witness-from-the-average-over-forced-histories.md#one-activated-input), zero if empty. The filter is fixed before that mask. Use the tag order of that construction, growing as $`(\log_2 n)^2`$. There is **no affine restriction** on either the input solution set or the retained set. A procedure returning just a pruned circuit on the old inputs is included.

Write $s$ for an original Circuit SAT description length and $v$ for the number of original witness bits, $1\le v\le s$. The following are sufficient for **nonuniform** SAT circuits of size $`(s+2)^{O(1)}2^{o(v)}`$.

1. **Arbitrary lengths.** The guarantee holds at all description lengths and $n p(n)\to\infty$. Here the reduction can use a circuit on $n$ inputs with a table of $`2^{o(n)}`$ independent source descriptions. This conclusion alone is not a polynomial-size or uniform algorithm.
2. **Polynomial lengths.** Suppose instead $`p(n)\sqrt{n\log_2 n}\to\infty`$. On source lengths $`s\le v^c`$ for any fixed $c$, the reduction needs the guarantee only at lengths bounded by a fixed polynomial in $n$ depending on $c$. In particular, assuming it at every fixed polynomial length scale gives $`2^{o(v)}`$ size for each polynomial-size source regime, including ordinary fixed-width SAT. The resource exponent of the procedure stays fixed. For longer sources use the first conclusion if its hypothesis holds. A polynomial-length guarantee alone does not cover every $s$ in the first conclusion.

There is also a [quantitative statement](#two-choices-of-parameters) at constant multiples of $1/n$. The running example with $`p(n)=(\log_2 n)/n`$ uses the first regime. The second regime includes $p(n)=1/\sqrt n$.

[Ben Daniel, October 8, 2026, v1, Theorem 1.3](https://arxiv.org/pdf/2610.11432v1#page=2) gives a subexponential consequence when $`np(n)/\log_2 n\to\infty`$ for an explicit affine filter, requiring success only on affine inputs. [Section 1.2](https://arxiv.org/pdf/2610.11432v1#page=4) flags the question for arbitrary output circuits. [The September preprint, Theorem 1.2](https://arxiv.org/pdf/2609.29302v1#page=2) already handles arbitrary pruning at inverse-logarithmic success with a polynomial-size conclusion and affine input promise. We grant both external preprint comparisons. The present trade uses generally **nonlinear** hidden solution sets, generic enumeration on a known slice, and for the first result long descriptions. The earlier [prefix bound](random-prefixes-remove-the-list-price-in-affine-witness-isolation.md) on explicit lists still has a different range of use.

## The grouped sources

Fix a source promise of exactly one word versus no word on $v$ bits. Use $B$ blocks of $`N=2^r`$ independent sources each. In block $i$ let one $r$-bit address $`t_i`$ select the circuit to apply to one **shared** $v$-bit input $`x_i`$. Set

```math
 H(t,x)=\bigwedge_{i=1}^B E_{i,t_i}(x_i),\qquad
 d=Br,\quad n=B(v+r).
```

Each source has a fixed layout of length polynomial in $s$. Keep every circuit with its input names wired to the shared register of its block. A multiplexer per block suffices. For $B,r$ bounded by a fixed polynomial in $s$ this gives a common length $`L\le2^r(s+2)^{O(1)}`$, including addresses and zero padding. There are $B$ witness registers regardless of $N$. On a pool of unique instances each address string corresponds to exactly one full solution. An arbitrary filter therefore retains some set $T$ of leaves in a tree of depth $B$ with $N$ children per internal node.

Choose a uniform level $i$ from one through $B$. Fix the earlier addresses uniformly. In block $i$ choose a random subset of children of size $k$ uniformly, with the law of $k$ given below. Leave the later addresses free. This specifies a nonempty region. Mark for replacement the sources at all disallowed addresses of the first $i$ blocks.

### Isolation on the tree

Choose $2\le k\le N$ with weights $1/k$ of total $`Z_2=H_N-1`$, where $`H_N`$ is the harmonic number at $N$. At the node reached by the earlier addresses, suppose $o\gt0$ children have any leaves in $T$ and $u$ of these have just one. The unnormalized probability of a singleton in the region is exactly

```math
 \frac uo-\frac uN
 =\frac uo(1-o/N)\le1-o/N.
```

Indeed [the full harmonic law](the-harmonic-cost-of-thinning-a-small-witness-set.md#why-a-harmonic-sum) has unnormalized mass one for hitting exactly one occupied child. That child is uniform among the $o$. Delete the term $k=1$. This omission matters. With one leaf per child, including that term gives mass one while a uniform next child is never empty.

The right side is the probability of leaving the occupied part of the tree at this step when following a uniform full path. At an empty node take the charge as zero. Summing over levels and averaging the earlier addresses telescopes. Thus for every $T$ the singleton probability is at most

```math
 b_{\rm iso}=\frac{1}{B(H_N-1)}. \qquad (1)
```

### Forcing on the same tree

Take $`J=\lceil4\log_2 n\rceil`$, $`K=\lceil(\log_2 n)^2\rceil`$ and suppose $`r\ge c_0\log_2 n`$ for some constant $`c_0\gt0`$. Use sufficiently large $n$ so $J\lt K\le N$ and at least $J$ distinct tags are guaranteed independent whenever present. Use $K\le k\le N$ with weights $1/k$ and total $`Z_K=H_N-H_{K-1}`$.

A sample including $j\ge1$ occupied children has at least $j$ distinct retained words. The score is at most $`2^{1-\min(j,J)}`$ by independence of any at most $J$ tags. At a live node and for $j\le o$ the unnormalized mass for exactly $j$ occupied children is

```math
 \sum_{k=K}^N \frac{\binom oj\binom{N-o}{k-j}}{k\binom Nk}
 =\frac1j\Pr(\text{the }j\text{th occupied position is at least } K).
```

Use a uniform ordering of the children, and count terms with impossible indices as zero. Conditional on $j$ occupied positions in the first $k$, position $k$ is one of them with probability $j/k$. That proves the formula.

When $j\le J$, lateness forces at least $K-j$ empty children in the first $K-1$. Their expected count is $(K-1)(1-o/N)$. Markov's inequality and $`\sum_{j\ge1}2^{1-j}/j=2\ln 2`$ now give a node charge of at most

```math
 (2\ln 2)\frac{K-1}{K-J}(1-o/N)+2^{1-J}Z_K .
```

The last term covers every $j\gt J$. The live-node charges again telescope after averaging over prefixes. In our uses $Br\le n$, so $`2^{1-J}=o(1/(Br))`$ and $`Z_K=(1+o(1))r\ln2`$. The forced score is at most

```math
 b_{\rm force}=\frac{2\ln2}{BZ_K}\frac{K-1}{K-J}+2^{1-J}
 =\frac{2+o(1)}{Br}. \qquad (2)
```

## Charging the full output circuit

Let $a\ge1$ bound the resource degree of **evaluating the chosen pruning**. Precisely, for one word and the input description with its transformation coins, assume a Boolean circuit of size at most $`(L+2)^a`$ decides retention. A polynomial-size transformation outputting a general polynomial-size filter has such a bound for some constant $a$, by circuit evaluation. Include that evaluation in $a$. Different words for one trial use exactly the same transformation coins.

Let $b$ be the right side of (1) or the explicit bound in (2). Assume $p(n)\ge b+\gamma$ with $\gamma$ at least inverse polynomial in $s+2$. There are circuits for SAT on the original $v$ bits of size at most

```math
 (s+2)^{O(1)}\,2^{\,d+(a+2)r}. \qquad (3)
```

Here and below the polynomial factor includes inverse powers of the guaranteed gap. We spell out why the tester, minimax and amplification all fit.

1. Sample every slot independently with replacement from an arbitrary distribution $\mu$ on the YES side of unique satisfiability. Choose the region independently of the pool and transformation coins. For any realization of both the all-positive filtered subset $T$ is fixed before drawing the region. Its expected regional score is at most $b$.
2. Replace all marked sources by independent samples from any distribution $\nu$ of NO instances. Now the solution set consists precisely of the full words at the addresses in the region. The expected regional score is at least $p(n)$. This input is always satisfiable. No claim of isolation inside the chosen region on a mixed intermediate input is required.
3. Change one slot at a time in a fixed sequence of $BN$ steps, skipping unmarked slots. The region is identical at every step. Some step has expected gain at least $\gamma/(BN)$. Fix all other source descriptions, the unmarked witnesses, region, filter coins and any fresh mask by averaging. The challenged source was marked and is independent of all the fixed data. Its witness is never used. This produces one Boolean tester with a gap between its expectations on $\nu$ and $\mu$.
4. Enumerate at most $`2^d`$ tags of the region. Form the associated words using the supplied unmarked witnesses. Evaluate the filter on each using the challenged description in its slot. Check for exactly one retained word, or nonemptiness with at most one observed parity value. Saturating counts at two or keeping two Boolean flags costs linearly many gates in the enumeration. Even storing the entire regional word list in the tester and repeating all computations costs at most $`(s+2)^{O(1)}2^{d+ar}`$ gates.
5. As in the [prefix comparison](random-prefixes-remove-the-list-price-in-affine-witness-isolation.md#from-a-gap-for-distributions-to-a-decider), apply finite minimax to tester rows and pairs of YES and NO inputs. The two marginals suffice for the payoff. Sample $`(s+2)^{O(1)}(BN/\gamma)^2`$ rows from the resulting mixture and fix them to preserve a positive gap simultaneously on all source circuits by concentration and a union bound. A threshold on the total accepts the NO side. Binary adders in a balanced tree and comparison to a fixed integer have cost at most the sample count times a polynomial in $s$, since $r$ is polynomial in $s$. This is the extra $2r$ in (3).
6. Use [Valiant and Vazirani, Theorem 2.5](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=5) in its circuit form. Conjoin random affine equations on the original $v$ input bits, choosing a random width, leaving the arity unchanged. Polynomially many trials can be fixed simultaneously for all original descriptions of length $s$, by the inverse-polynomial isolation probability and a union bound. OR the promise YES decisions on padded trials. All trials are NO on an unsatisfiable circuit. On a satisfiable circuit at least one is a unique YES, and acceptance of additional unpromised trials is harmless. The size increase is polynomial in $s$.

Thus the exponential cost is governed by the number of addresses and table length, even when the returned filter has no helpful structure. The advice is fixed for each input size and arity. If the arity is encoded in the input, parallel tests for at most $s$ choices have only polynomial overhead. For the arity-dependent size bound one can instead take any fixed upper bound $v$ and require zero on padding bits of smaller instances.

## Two choices of parameters

Write $c=1/\ln2$ for isolation and $c=2$ for forcing. In the following choices $b=(c+o(1))/(Br)$.

**One table.** For any fixed $\eta\gt0$ take $B=1$ and $r=\lceil\eta v\rceil$. Then $n=v+r$ and $n b$ tends to $c(1+\eta)/\eta$. If $np(n)\to\infty$, the gap is eventually at least $1/n$. Formula (3) gives exponent $(a+3)\lceil\eta v\rceil$ with a polynomial factor independent of $\eta$ for $0\lt\eta\le1$. Taking $\eta$ successively smaller proves the first claim. Formally, for each integer $j\ge1$ use $\eta=1/j$ beyond a suitable increasing threshold in $v$ where the gap bound holds. The choice can be hardwired. This does not assume monotonicity or effective access to $p$.

If $p(n)\ge A/n$ for fixed $A\gt c$, every $\eta\gt c/(A-c)$ gives a constant times $1/n$ gap for large $v$. Thus a SAT circuit exponent arbitrarily close from above to

```math
 \frac{(a+3)c}{A-c}\,v
```

is available, beating exhaustive search when $A\gt(a+4)c$. This is a sufficient rate. No optimality of the resource degree or the exponent in (3) is claimed.

**Polynomial tables.** Fix $\eta\gt0$. Put $`r=\lceil\log_2 v\rceil`$ and $B=\lceil\eta v/r\rceil$. Now $N\lt 2v$ for $v\ge2$ and $n=B(v+r)$. We have

```math
 Br\sim\eta v,\qquad n\log_2 n\sim 2\eta v^2,
 \qquad b\sqrt{n\log_2 n}\longrightarrow c\sqrt{2/\eta}.
```

Consequently the second success hypothesis supplies an inverse-polynomial gap. The cost in (3) has exponent $\eta v+O(\log v)$ with a polynomial factor of fixed degree. Send $\eta$ to zero by the same threshold argument. When $`s\le v^{c'}`$ for fixed $c'$, the compiled length stays polynomial in $n$ uniformly for $\eta\le1$ since $n\ge v$. This construction is useful even at $p(n)=1/\sqrt n$.

### Clause inputs

There is a version for a guarantee on **CNF with unrestricted clause width**. In each block guard every clause of the source at address $j$ by the disjunction saying $`t_i\ne j`$. This adds $r$ literals to the width, no variables. For SAT on any fixed original width, use [Calabro, Impagliazzo, Kabanets and Paturi, Lemma 3, JCSS 74 (2008)](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/CalabroImpagliazzoKabanetsPaturi_2008_jcss.pdf#page=4), an established isolation result with the same variable count. For a fixed positive tolerance it gives a constant output width and isolation probability at least an inverse polynomial times $`2^{-\epsilon v}`$, with $\epsilon$ arbitrarily small by choosing the tolerance. It preserves unsatisfiability. For fixed output width, duplicate and tautological clauses can be removed. The extra $`2^{\epsilon v}`$ trials needed in step 6 change the exponent by an arbitrarily small amount. Taking a succession of fixed tolerances works for the arbitrary-length regime. For the polynomial-length regime this reasoning requires the same resource degree and guarantee for **every fixed polynomial length scale**, since the widths can grow as the tolerance shrinks. At a fixed tolerance all polynomial factors are absorbed before decreasing it. This clause argument does not give the same reduction to bounded-width output clauses at the original arity.

## Checks and interpretation

[The calculation](../experiments/lookup_on_one_shared_register_per_block.py) tests 161 node profiles and 40,950 late-arrival bounds. It exhausts all 65,536 retained sets on two blocks of four. With the law in (1) the maximum singleton probability is $45/104$, below the bound $6/13$. The maximum forced probability under the same short law is $55/104$. The law with larger $K$ in (2) concerns growing widths.

All 256 patterns of bad slots on a two-register, eight-bit clause input are checked by direct enumeration. There are 495 comparisons across the histories and ordered replacements. A toy filter changes its regional status 50 times and shows no gain after the first replacement. On a fresh final instance the [signed activation](one-witness-from-the-average-over-forced-histories.md) has 4,103 names, 15,356 active clauses and old words 81 and 217. The 24 trials include word 12 outside that region, both signs, and a mask separating the true words. This checks the gate interpretation. The public compilation expands the arity and is not used in (3).

[Lean 4.19](../lean/SharedSelectorRegisters.lean) checks the singleton charge, the finite expectation inequality for late arrivals, summing charges over levels and the scalar exponent inequalities at trust zero with standard axioms. The selection, minimax, resource and asymptotic arguments are mathematical proofs. Compared the Ben Daniel preprints, the black-box bound of [Dell et al., Theorem 4.4](https://pages.cs.wisc.edu/~dieter/Papers/isolation-full.pdf#page=33) and same-variable clause isolation. Priority is open. The assumptions concern success of an algorithm that has yet to be supplied. No nonuniform exponential lower bound is assumed or obtained. Neither a uniform algorithm nor a conclusion under an external $P=\mathrm{BQP}$ follows.
