# Signed triangle cuts at the five-row source verifier

A signed triangle cut gives a verified source word with constant probability on every proper ternary OR source that has two complementary satisfying assignments, even when the assignments are hidden by switches of individual variables. The same test applies whenever a computable semidefinite objective is large enough. Conversely, there are connected logarithmic-incidence-girth sources on which all three signed edge products of every clause together omit the information required to pass. On the counterexamples a consistent system of ordinary ternary parities gives a polynomial-time perfect word once the missing clause polarities are read.

## A cut that can be checked on the actual clauses

Let there be $s$ clauses on $q$ sites. Write $`f_{Ci}\in\{-1,1\}`$ for the three signs of the **forbidden corner** of clause $C$, so the loss $V(x)$ counts rows for which every $`x_i=f_{Ci}`$. The pair frame of a clause consists of its three products $`f_{Ci}f_{Cj}`$. All three products determine its forbidden corner up to simultaneous complementation. For every proposed word define the triangle score
```math
  K(x)=\sum_C\sum_{i\lt j\in C}\frac{1-f_{Ci}f_{Cj}x_ix_j}{2}.
```
Every nonmonochromatic triple of literal values contributes two, and a monochromatic one contributes zero. Exactly one of $x,-x$ fails each monochromatic row. Hence, including repeated scopes,
```math
             V(x)+V(-x)=s-K(x)/2 .
```
This identity lets the verifier choose the better orientation after rounding.

Maximize the same objective over unit Gram vectors, replacing $`x_ix_j`$ by $`\langle v_i,v_j\rangle`$. For a computed feasible solution of score $L$, a random hyperplane gives expected score at least $`\alpha L`$, with $`\alpha>0.87856`$ before finite-precision losses. This follows by applying the Goemans–Williamson inequality for each edge to the vectors $`f_{Ci}v_i,f_{Cj}v_j`$. They have common hyperplane signs across clauses, apart from the prescribed literal signs. The elliptope and hyperplane rounding have polynomial-time approximation to any inverse-polynomial additive objective error. One can instead keep a fixed margin below the published constant: round a nearly factored feasible Gram with polynomially many random bits, using the Gaussian anti-concentration of a one-dimensional unit projection to bound the sum of sign errors. Fixed additive error per edge costs polynomially many bits and operations. [Goemans and Williamson, Theorem 3.3 and Lemma 3.5](https://math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf)

For example, on a feasible score $`L\ge15s/8`$ use the conservative expected guarantee $0.87 L$, allowing approximation overhead smaller than $(0.87856-0.87)L$. The expected lesser source loss is at most $`s/2-0.87 L/4\le59s/640`$. Markov's inequality gives at least $1/60$ success at the **strict** cutoff $`V<3s/32`$. If complementary witnesses exist, their rank-one Gram has score $2s$, so an inverse-polynomial-accuracy SDP optimizer readily meets this certificate. This covers the two-witness controls for the [blind-basis obstruction](odd-source-row-bases-on-satisfiable-high-girth-clauses.md) under arbitrary gauge rotations. No optimization over words in a preselected row-basis fiber is needed. On a successful draw, an optimal filling of each independent five-row path realizes that source loss on the named printed bits of either printer. This produces a verified word. It gives no upper bound on the full thermal importance moment.

## All pair products can be public on a hard sampling control

Use the connected dense component of the [five-row zero-loss construction](linear-degree-zero-loss-on-the-printed-five-row-gap.md). Its scopes have incidence girth $`\Omega(\log s)`$, $`q/s\le1/8160`$, and maximum variable occurrence $`D\le49152`$. Only the scopes are used. Choose the four possible pair frames independently and fairly at each scope. For any fixed word, the number $`M_x`$ of monochromatic rows has law $`\mathop{\mathrm{Bin}}\nolimits(s,1/4)`$. Hoeffding's inequality and the union bound give
```math
 \Pr[\exists x:\ M_x<15s/64]\le 2^q e^{-s/2048}=o(1).
```
Fix any resulting frames passing this property. No efficient recognition of the property is needed for the lower bound. Choose a uniformly random hidden binary word $`w\in\{0,1\}^q`$. For each row, of its two opposite forbidden corners choose the one whose bit parity is **opposite** to that of the restriction of $w$. Every signing so obtained is satisfiable. Its triple parities vary with $w$; its entire pair frame is fixed. Giving all these frames and the scopes to a generator is free.

For a fixed proposed word $x$, each of its $`M_x`$ monochromatic rows fails with probability $1/2$ over $w$, since each row reads three distinct planted bits. Thus $`\mathbb E_w V(x)\ge15s/128`$. Changing one planted bit changes at most $`d_i`$ terms, where $`d_i`$ is its occurrence. The sum of squared differences is at most $`D\sum_i d_i=3Ds`$. Permit even sign-informed editing of up to $`b=\lfloor s/(128D)\rfloor`$ source sites after the proposal; those edits can reduce its loss by at most $`Db\le s/128`$. For the edited word to pass, the original candidate must have $`V(x)<13s/128`$. Bounded differences therefore gives
```math
           \Pr_w[\text{some such edit passes}]\le e^{-s/(6144D)} .
```
This calculation requires independence of planted **bits** only. Clause failures can be correlated through shared sites.

Give the generator $t$ adaptive binary observations of the missing polarities (even arbitrary Boolean functions of them) and a list of at most $T$ candidates per transcript. Allow postselection by their actual signed losses, arbitrary computation on the public data, and arbitrary informed edits within the preceding bound. For fixed private coins the transcript tree has at most $2^t$ leaves, and each specified word at each leaf has the preceding unconditional bound. Union over all its leaf candidates and average over its coins. There is a signing on which the probability of **any** passing edited candidate is at most
```math
                T2^t e^{-s/(6144D)} .
```
Any extra input information used to *generate* later candidates, including verifier feedback, must count toward the transcript. Scoring and selecting from the final list can use the full input. For $`t\le s/(12288D)`$ and polynomial $T$, the bound is exponentially small in $s$. In particular a list containing both signs of every rounding can fail in this model. For either cold printer, on a satisfying instance the actual source-pass event has mass at least $`1-2^{-18s}`$. If a physical proposal retains one of the edited source words and fills the remaining named bits arbitrarily, Cauchy–Schwarz on this event gives
```math
  C(\pi\Vert Q)\ \ge\ \frac{(1-2^{-18s})^2}{T2^t\exp[-s/(6144D)]}.
```
The reciprocal is infinite if the event has zero proposal mass. This is a lower bound for proposals in the stated information model. [Native loss, completion and cold probability](sat-loss-at-five-row-private-junctions.md)

These very same public frames also allow a far-NO signing. Choose each missing polarity by an independent fair row coin. For fixed $x$, its failures have law $`\mathop{\mathrm{Bin}}\nolimits(M_x,1/2)`$. Its mean is at least $15s/128$, so falling below $13s/128$ has probability at most $`\exp[-2(s/64)^2/M_x]\le e^{-s/2048}`$. A union over all $2^q$ words again costs less than this exponential saving. Thus for sufficiently large members one can fix a signing with minimum loss at least $`13s/128>3s/32`$. The frames and scopes alone are identical on these two original promises.

For a positive control on precisely these scopes and signings, compute any full row basis of the unsigned ternary incidence matrix over $`\mathbb F_2`$. Query the forbidden parity on its rows and solve the opposite parity equations. Every solution extends those equations to all rows because the entire system is consistent with $w$. Hence every solution satisfies every OR clause, at a cost of at most $q$ one-bit reads and polynomial arithmetic. On these examples sign-blind basis *selection* followed by reading the missing parities succeeds. The obstruction concerns generating a word from the pair frame without enough polarity information. It also leaves the general case of inconsistent opposite-parity equations open.

The [checker](../experiments/check_signed_triangle_source_verifier.py) exhausts the cut identity and native attaining fillings, enumerates hidden polarities and full-basis completions on a finite dense control, and tests the exact first moments and adaptive-query counting step. The finite control uses repeated scopes to balance all four frames exactly. The logarithmic-girth existence and exponential bounds above are analytic.

    python3 -B experiments/check_signed_triangle_source_verifier.py
