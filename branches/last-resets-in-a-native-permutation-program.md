# Last resets in a native permutation program

Consider the expanding proper signed 3-CNF negatives and their two full native prints. Write $q$ for the raw variable count. Give a proof the actual clauses for $M$ additional finite-state instructions, each with one earlier state-vector parent, any fanout, and a signed old input bit choosing between two transitions. Each transition may permute all $`w\ge2`$ states or send them all to one state. When both branches are permutations $a,b$, assume $`a^{-1}b`$ belongs to a common normal $p$-subgroup $H$ of the allowed permutation group. Deterministic permutations may have any order. For $M=O(q)$ and fixed $w,p,r$, every syntactic $`\mathop{\mathrm{Res}}\nolimits(\mathrm{PC}_r/\mathbb F_p)`$ refutation takes $`\exp(\Omega(q))`$ nodes. At an individual step the reset destination can differ between its two branches. An identity-or-reset program on fresh bits already has arbitrarily high composed degree on the cube. The proof-size bound uses the hard residual restrictions and Pang's external prime-field theorem. [Hard restriction and input family](hard-restrictions-for-overlapping-native-conjunction-chains.md) · [Permutation degree and actual gates](which-finite-state-actions-have-bounded-degree-on-every-program.md) · [Pang, October 24, 2026 v2, Theorem 1.1 and Remark 1.2](https://arxiv.org/html/2610.00837v2)

There is a growing-width bound in terms of the action index $`\nu=\min\{j:I_H^j\mathbb F_p^w=0\}\le w`$, where $`I_H`$ is spanned by the differences $h-1$. Put $h=(p-1)r$. For polynomial $M,w$, whenever the ordinary degree budget below exceeds the fixed input-width thresholds, the proof exponent satisfies
```math
 \ln(S+1)\ \ge\space
 \Omega_{p,r}\!\left(
 \frac{q}{(\nu+\log(2M))^{h+1}}
 \left(\frac{q}{q+wM}\right)^h\right).
 \qquad (1)
```
Constants also depend on the fixed old family. For example, $M=O(q)$ and $`w\le q^\gamma`$ give superpolynomial size for every fixed $`\gamma<1/(2h+1)`$. For the regular elementary abelian $p$-group action the conclusion holds through every $`\gamma<1/h`$. In these ranges the augmented input length is polynomial in $q$.

## Partition by the last actual reset

The state-bit compiler prints $w$ ternary multiplexers per instruction and two shared constant gates. For an output $v$, the branch source is the previous coordinate $`a^{-1}v`$ under a permutation $a$, or the constant indicator of the reset destination. Its defining clauses have width at most four, including the signed control. From a fixed initial state, every old bit assignment gives a unique one-hot state at every node. Direct comparisons below include defining clauses with coincident parents. [Literal compiler](../experiments/finite_state_action_degrees.py)

Fix a state-parent path of length $t$. Let $`A_i(x)`$ be the Boolean indicator that step $i$ permutes. It is constant or one signed old coordinate. Complete the path to a permutation program by filling each reset branch with the other branch's permutation if available and with identity if both branches reset. Every pair in this completed program has relative move in $H$. Define Boolean suffixes $`S_j=\prod_{i>j} A_i`$ for $`0\le j\le t`$. The region with no reset is $`S_0`$, and the region with last reset at $`j\ge1`$ is $`S_j-S_{j-1}`$. These are mutually disjoint indicators summing to one over every prime field.

Let $`W_0`$ be the final state of the completed path. For $`j\ge1`$, start at the reset destination specified by side $j$, taking a fixed default state on any side which permutes, then run the completed suffix after $j$. Denote this one-hot vector by $`W_j`$. The actual state is $`W_j`$ throughout the corresponding region. The completed suffix matrix has entries of degree at most $`\nu-1`$ in independent Boolean reads, since every product of $`\nu`$ input-dependent differences vanishes, including in the presence of the intervening deterministic moves. Substituting actual raw/native inputs of raw degree at most two gives degree at most $`2(\nu-1)`$. The side-dependent start vector has degree at most two. Thus every coordinate of every $`W_j`$ has degree at most $`2\nu`$ on the entire true section, including inputs off its associated region. Each $`W_j`$ remains a one-hot vector on that entire section. [Difference filtration](which-finite-state-actions-have-bounded-degree-on-every-program.md)

Apply the separated satisfying restriction. On each path scan its selectors backwards until their conjunction is identically zero or the path ends. Write $J$ for the number of distinct designated centers of the still nonconstant selectors encountered during this scan. Each used center contains at most three raw sites, so the regions use at most $3J$ raw sites in total. There are at most $8J+1$ nonempty regions. Indeed a strict reduction in the running conjunction at a nonconstant selector must forbid a new local pattern among the at most eight at its center. A final constant-zero selector or a nonempty no-reset case contributes at most one additional region. The separated-restriction theorem gives $`\Pr[J\ge j]\le e^{-cj}`$ at $`c=1/(28A_1A_2)>0`$, where $`A_i`$ bound the old incidence balls of radii eight and sixteen. Its stop event sets a designated old selector to zero. A long interval of deterministic or input-dependent pure permutations contributes no selector center. All residuals retain ordinary raw PC degree above $`L=\lfloor b_0/16\rfloor=\Omega(q)`$. [Local stop probabilities and residual degree](hard-restrictions-for-overlapping-native-conjunction-chains.md)

For $`J\le d`$, every true named state indicator on this path has degree at most $`3d+2\nu`$. For $`J>d`$, first read its at most $3J$ selector sites. In each nonempty region encode $`W_j`$ with $`\beta=\lceil\log_2 w\rceil`$ Boolean questions. Each code bit is the **sum of those one-hot coordinates whose state label has that bit set**. This is a Boolean polynomial of degree at most $`2\nu`$ even in odd characteristic. The true site answers select one region and its binary code returns the true state. On arbitrary formal answers a code outside the $w$ labels can return state zero. The number of questions per exceptional state is at most $`3J+(8J+1)\beta`$. In particular one can use $`\log_2 w+O(1)`$ questions for the whole state within a region, independently of $p$.

## Charge the questions and every one-hot name

By linearity of expectation there is a hard restriction with total exceptional question count
```math
    u\le(3+8\beta)M
       \left(d+2+\frac1{1-e^{-c}}\right)e^{-cd}.
 \qquad (2)
```
Indeed $`3J+(8J+1)\beta\le(3+8\beta)(J+1)`$. Sum the tail of $`(J+1){\bf1}_{J>d}`$ separately at each instruction. No independence between instruction paths is used.

Keep the $`N_0=O(q)`$ old names, both constants and each low state's $w$ indicator bits in the projected proof. Give each of the $u$ questions its own formal bit. For each complete answer string replace every high state by its decoded one-hot constants. Include each projected gate and Boolean definition guarded by the disjunction of opposite answer literals. The old inputs stay available. The syntactic proof on each leaf has the original bottom degree $r$, and resolving opposite answer guards gives a proof of size at most $C2^u(S+1)(u+2)$. A row relating a retained parent to a decoded state can fail on independent assignments to the retained parent. Its guarded clause is an input for the projected PC calculation. Under the true restricted section all such guarded products vanish, since each word has either a true guard or the correct actual state. Every old clause failure becomes zero or one residual raw clause failure.

All substitutions back to the raw residual cube have degree at most $`a=\max(2,3d+2\nu)`$. Put $`D=\lfloor L/a\rfloor`$ and $`N'=N_0+wM+u+2`$. The mixed proof transfer, including multilinearization of the input products and the multiplication steps in ordinary PC, gives
```math
 \ln\!\big(C2^u(S+1)(u+2)\big)\ \ge\space
  \frac{D}{32p^2r}\left(\frac{D}{16N'}\right)^h
 \qquad (3)
```
provided $`a(u+4)\le L`$ and $`D\ge\max(32(p-1)^2r,8(p-1)(u+4))`$. The four in the width term accounts for the ternary multiplexer and its output. [Guarded inputs and exact proof simulation](binary-state-updates-with-a-signed-native-input.md) · [External degree–size dependency](https://arxiv.org/html/2610.00837v2)

For fixed width and $M=O(q)$, the right side is $`\Omega(q/d^{h+1})`$ at large fixed $d$. The exponential in (2) pays both the width tests and the $`u\ln2`$ cost by choosing $d$ to be a sufficiently large constant. For polynomially growing $M,w$, instead take $`d=\lceil\ln(2M)/c\rceil`$ for $`M\ge1`$. A union bound then gives a hard restriction with every instruction low. Here $u=0$, $`N'=N_0+wM+2`$ and $`D=\Omega(q/(\nu+\log(2M)))`$ whenever this ratio is sufficiently large. Applying the degree theorem directly to the augmented input, or using (3) with $u=0$, gives (1) up to a constant overhead in the logarithm. A bounded right side can also be absorbed using $`\ln(S+1)\ge\ln2`$. For fixed width and $`M\le q^{1+\delta}`$ the resulting lower exponent is $`\Omega(q^{1-\delta h}/(\ln q)^{h+1})`$. For $M=O(q)$, use $`\nu\le w`$ for the general growing-width claim.

For the regular action of $`(\mathbb Z/p)^k`$, its group algebra is $`\mathbb F_p[z_1,\ldots,z_k]/(z_1^p,\ldots,z_k^p)`$ with $`z_i=g_i-1`$. The map is onto and both spaces have dimension $p^k$. Multiplication by the augmentation ideal keeps exactly the monomials above each successive total-degree threshold. Thus $`\nu=k(p-1)+1=O_p(\log(2w))`$, proving the stronger width range. At the other extreme the regular cyclic $p$-power action has $`\nu=w`$. These index computations directly affect the sufficient budget in (1). A general SAT decider has yet to be simulated by these state programs and syntactic refutations.

## Reproduction

    python3 -B experiments/check_last_resets_in_finite_state_programs.py

The checker evaluates $`D_8`$ in characteristic two and dihedral actions with cyclic discrepancies in characteristics three and five. It verifies 1,104 disjoint last-reset regions, 41,472 decoded and directly compiled state vectors, 20,952 defining clauses and 152,064 original printed rows across both anchor choices. The guarded control has 507,904 literal rows across all query leaves, with 24 mixed clauses falsifiable on independent retained states. A separate control gives 34 regular elementary abelian filtration dimensions. At the predecessor's symbolic $`q=2^{20000}`$, $`d=2^{403}`$, $M=q$, the six fixed-width budget checks leave base-two floors from 14,552 to 18,801 for the lower exponent after the case charges. The 24 growing-width budgets include examples with a negative exponent floor under $`\nu=w`$ and a positive one at a logarithmic index. [Last-reset calculation](../experiments/permutation_state_programs_with_resets.py) · [Exact checker](../experiments/check_last_resets_in_finite_state_programs.py)
