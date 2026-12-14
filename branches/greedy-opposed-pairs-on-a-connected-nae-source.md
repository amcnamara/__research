# Locally consistent opposed pairs can lose every passing source word

Process signed NAE triples in public order. In each triple choose uniformly among the literal pairs whose opposition is consistent with the equations already selected. A chosen pair adds one binary parity equation. On completing all triples draw a uniform solution of those equations. On a dead end return a fresh uniform raw word. Every completed attempt satisfies the formula. This rule tests the source-pair choice in the full-cover construction. [Source pair equations and compatible patches](rowwise-projections-of-a-ternary-cover.md#moving-all-remaining-compatibility-to-the-source)

There are connected bounded-occurrence YES instances with $k$ blocks on which the probability of completing a fixed public order is exactly $(5/9)^k$. Even a scheduler that knows all clauses and chooses the next one after observing previous choices has optimal completion probability $(2/3)^k$. The fair fallback passes the ordinary source loss test with exponentially small probability. At the largest nonvacuous proper NAE-to-ordinary gap, a single fixed-order attempt on 128 blocks passes with probability $`7.29\cdot10^{-20}`$. Polynomially many retries still give exponential relative second moment on the full physical law at the original separation constants. In a second family any two native NAE triples share at most one variable.

## Three forbidden profiles per block

Use triples $`(v_{i-1},u_i,v_i)`$ for $`i=1,\ldots,k`$, on $2k+1$ raw sites. For each triple print three NAE clauses: in clause $j$ negate just its $`j`$th variable. Allow an arbitrary additional hidden literal switch $h$ across the variables. In coordinates $`x\oplus h`$ the clauses exclude the three complementary pairs of profiles with a distinguished singleton. The two constant profiles satisfy all three clauses. Thus the connected chain has precisely the two witnesses $`h,\bar h`$. Every variable occurs in at most six NAE clauses. Encoding $`\mathop{\mathrm{NAE}}\nolimits(a,b,c)`$ as $`(a\lor b\lor c)`$ and $`(\neg a\lor\neg b\lor\neg c)`$ gives $m=6k$ proper ordinary clauses and maximum occurrence twelve. Each failed NAE test contributes exactly one false ordinary clause.

The block choices can be analyzed independently even when their clauses are interleaved. Components outside a block meet it only at the left or right articulation vertex, and the two exteriors have no path between them. Every satisfiable collection of these parity equations or NAE rows is closed under simultaneous bit complementation. Any choice of value at a single shared vertex can therefore be extended within its exterior. Equivalently, compatible block solutions can be glued from left to right by complementing each next block if necessary. All relative feasibility tests within a block agree with those made in isolation.

Normalize the three sites by $h$. Suppose the first processed clause negates $a$ and the second negates $b$. The first choice of the two sites other than $a$ forces their inequality, excluding both witnesses. Each of the other two choices sets two normalized bits equal. If the first choice sets $a=b$, all three candidates at the second clause are feasible and two preserve a witness. If it sets $a=c$, the unsafe choice at the second clause is already inconsistent, so all feasible choices preserve a witness. In either surviving case the third row completes with probability one: its unsafe choice is either already impossible or all three bits have been forced equal. The total survival probability is $0/3+(1/3)(2/3)+(1/3)=5/9$. Permuting the three sites gives the same calculation for every local order. Independent block coins and the gluing property give $(5/9)^k$ for every fixed public order.

An adaptive scheduler still faces a uniformly random choice among the three pairs on the first row of each fresh block. Exactly one excludes both witnesses. The probability of opening every block safely is at most $(2/3)^k$, also when the schedule interleaves blocks. This is attainable. After a safe first choice fixes an equal pair, process the row negating the remaining site next. Its unsafe pair is precisely the known equal pair, so all remaining choices complete. This scheduler can identify the three row labels from their relative literal patterns even under switches. Choosing the pair with witness information gives a separate deterministic control: on each printed triple recover the missing complementary profile, propagate its orientation through the shared sites, then select any actually opposed pair in each row. The resulting parity system has precisely the two witnesses as solutions and every output passes.

## A consistent prefix and the exact fallback law

For a prefix test, print the rows in three rounds, one row from every block in each round. After two rounds all selected equations are consistent. No second-row choice can dead-end after just one local equation. In each block independently, with probability $4/9$ the first two equations have excluded the planted profile. Every assignment satisfying these two equations must then violate the third original clause. Otherwise it would satisfy all three. On a surviving block the missing profile supplies a zero-loss local solution. Gluing minimizes all blocks simultaneously. The minimum ordinary loss over the entire still-consistent prefix therefore has distribution $`\mathop{\mathrm{Bin}}\nolimits(k,4/9)`$.

Let $g$ be the native NAE NO gap. Its ordinary encoding has NO gap $`\gamma=g/2`$ and the same integer number of failures. A fair word violates each proper NAE triple with probability $1/4$, hence any nonempty such NO promise has $`g\le1/4`$ and $`\gamma\le1/8`$. The original physical passing threshold $`\gamma m/2`$ is therefore at most $3k/8$. This accounts for both ordinary clauses per NAE row. Since $4/9-3/8=5/72$, the chance that the prefix admits any passing word is at most $`\exp(-25k/2592)`$ by the binomial tail bound. [Proper bounded-occurrence NAE gap interface](two-plane-projection-choice.md#a-bounded-degree-reduction-preserving-the-raw-minimum) · [Physical definition of passing](completing-raw-words-on-the-full-spin-reduction.md#a-low-loss-word-from-a-sampler-on-the-complete-image)

For the fair fallback, the root and all $2k$ relative bits $`(u_i\oplus v_{i-1},v_i\oplus v_{i-1})`$ are independent fair after the fixed switches. The map back to the word is bijective. A block with the missing profile has no failures and each other complementary profile has exactly one. Thus the fair fallback has precisely $`\mathop{\mathrm{Bin}}\nolimits(k,3/4)`$ false ordinary clauses. With $s=(5/9)^k$, the one-attempt passing probability at any specified positive numerical threshold $`\gamma m/2`$ is

```math
 q_k=s+(1-s)\Pr\{\mathop{\mathrm{Bin}}\nolimits(k,3/4)<3\gamma k\}.
```

For $`\gamma\le1/8`$ the fallback term is at most $`\exp(-9k/32)`$. For the adaptive-order optimum substitute $s=(2/3)^k$. Indeed every completed attempt ends in the two-word witness set, and the stipulated dead-end draw is independently fair. The formula also gives exponential failure of the search guarantee at every fixed $`\gamma<1/4`$. At $`\gamma=1/4`$ the binomial term tends to $1/2$, and above it tends to one.

With at most $T$ attempts the chance of ever producing a passing word is at most $`Tq_k`$. On the physical YES target the passing event has mass at least $1-0.55^N$. Consequently every physical completion of any reported attempted word has

```math
 C(\pi,Q_T)\ \ge\ \frac{(1-0.55^N)^2}{Tq_k}.
```

The estimate measures the full joint importance moment and permits arbitrary scoring and selection among the attempted words. Independently of the numerical gap convention, the original clamped charts also put exponential mass concentration on $`f<3k/8`$. In reduced units $`W(h)\ge2^N b_-^M`$, and the compiler bounds $`W(x)/b_-^M\le B^N[\lambda^{|x|}+2^N(2\lambda)^{f(x)}]`$, $`B<2^{1/16}`$, $`\lambda\le2^{-96}`$. Take the standard $`N=\lceil\sqrt{8k+1}\rceil^2\le10k`$ for large $k$. Summing the passive term gives at most $`2^{-7N/8}`$ after division by $W(h)$, since $`(1+\lambda)^{2k+1}\le2^{N/16}`$. On $`f\ge3k/8`$ the active term gives at most $`2^{2k+1+N/16-285k/8}\le2^{1-33k}`$. This supplies a direct full-moment event even when a different threshold is used to score a reported word. [Physical clamped comparison](passive-start-raw-word-chains.md#two-bounds-after-fixing-a-raw-word)

## Exact effect of looking ahead in the public order

Allow the choice to test whether one common assignment satisfies the updated parity system and the next $w$ whole NAE rows. Choose uniformly among pairs passing this stronger test. This is equivalent to requiring that some choices of opposed pairs for all $w$ future rows can coexist. Only the current pair is committed. On the three-round order the exact completion probability is

```math
 \begin{cases}
 (5/9)^k,&0\le w\lt k,\\[0pt]
 (2/3)^k,&k\le w<2k,\\[0pt]
 1,&w\ge2k.
 \end{cases}
```

To compute completion follow histories that still have a global witness. Other blocks extend on such histories and cannot constrain the choice in the current block. Each possible first pair extends past either one of the other two local rows: one pair equation leaves enough freedom to make a second NAE row true. Exactly two extend past both rows. The same block recurs at distances $k$ and $2k$ from its first row. When $`w\lt k`$ neither the first nor second choice sees its next local row. When $`k\le w<2k`$ the first choice still admits all three options, while the second sees the final row and excludes every unsafe choice. At $`w\ge2k`$ every choice on a viable history preserves a witness. These statements prove the three cases, including the endpoints.

## A linear hypergraph with two witnesses

For a second block use nine vertices. Each ordered triple $(i,j,l)$ below represents $`\mathop{\mathrm{NAE}}\nolimits(\neg x_i,x_j,x_l)`$.

```math
 \begin{array}{cccc}
 (0,1,2)&(0,3,6)&(0,4,8)&(0,5,7)\\[0pt]
 (1,3,8)&(4,1,7)&(6,1,5)&(3,2,7)\\[0pt]
 (2,4,6)&(8,2,5)&(5,3,4)&(7,6,8)
 \end{array}
```

The 36 unordered vertex pairs occur once each and every vertex belongs to four rows. The only satisfying assignments are the two constant ones. Here is a finite certificate. Complement to set $`x_0=0`$. At most one vertex of each pair $12,36,48,57$ can then be one by the first four rows. In the other eight rows, a one at the first vertex must have a one at one of its two displayed successors. A nonempty set of ones would contain a directed cycle of length at most four. There are no two- or three-cycles. The four-cycles, written up to cyclic rotation, are

```math
 1324,\ 1326,\ 1376,\ 1824,\ 1826,\ 1854,\quad
 4765,\ 4785,\ 3765,\ 3785,\ 2478,\ 2653 .
```

Each contains both vertices of one forbidden pair. This proves the assertion. Applying arbitrary literal switches transports the two witnesses accordingly.

Join copies at one vertex of each consecutive pair, using distinct ports for a block's two neighbors. All native NAE scopes are distinct and two such triples meet at most once. The maximum occurrence is eight NAE rows or sixteen ordinary clauses. Any clause chosen first in a fresh block admits three feasible pairs. Exactly one conflicts with the two witnesses since they give the same single equal pair on that row. Thus even adaptive scheduling has completion probability at most $(2/3)^k$.

Under a fair word the counts of assignments at local losses $`0,\ldots,10`$ are $(2,48,168,152,82,24,16,16,0,0,4)$. The counts follow by substituting the 512 words into the displayed twelve rows. The distribution conditional on either shared entry value is the same by complements. Revealing successive blocks therefore gives independent losses. There are $24k$ ordinary clauses, so the maximum original passing threshold is $3k/2$. Testing $`2^{-f}`$ bounds the fair passing probability by

```math
 \left(2^{3/2}\,\frac{23873}{131072}\right)^k < (2/3)^k.
```

Here $23873/131072$ is the one-block expectation computed from that histogram. The same physical passing-event argument now gives $`C(\pi,Q_T)\ge (1-0.55^N)^2/[2T(2/3)^k]`$. Local enumeration on nine variables also recovers the missing two-word family for each block. Gluing and choosing witness-compatible pairs again returns a passing word on every attempt.

The exact decision-tree control checks 726 fixed orders, 680 witness decodings under literal switches, 325 lookahead laws and 636 reachable prefix domains. It optimizes the scheduler directly on one and two blocks, and separately checks all 512 linear-block words and the twelve directed cycles. [Executable controls](../experiments/greedy_nae_opposed_pairs.py)

    python3 -B experiments/greedy_nae_opposed_pairs.py
