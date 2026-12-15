# Which shared gates meet every accepting proof?

One can restrict active Fusion counting to an accepting proof chosen separately for each witness. On the actual shared affine elimination circuit this changes which sets of eight ANDs suffice. With weak literal requirements a candidate defeating even this choice gives an ordinary decision circuit within a factor of two. With exact literals a **minimum read-once monotone circuit** can defeat the proof on every positive despite computing the wrong function. It makes exponentially few mistakes on uniform inputs. Its intended target can cost almost quadratically more.

The unrestricted [SIZE obligation](../OBLIGATIONS.md) is unchanged. The weak result gives a particularly direct equivalent test for it. The general method still needs evidence against every circuit at every polynomial budget.

## What can be charged

Take a nonconstant decision problem with positives $X$ and negatives $Y$, and a single-output binary AND/OR circuit $C$ with both input signs, constants and unrestricted reuse. Count binary gates. Internal negations in other conventions cost a factor at most two by computing both signs throughout. For a positive $x$, a witness accepts a trace family $F$ on $Y$, upward closed, rejecting the empty set and accepting the full set and each input literal true at $x$. Exact witnesses also reject the opposite literals. A private sample of negatives works by restricting the trace to it.

On $`C(x)=1`$ keep the output, both children of each kept AND and **one true child** of each kept OR, recursively. Shared gates are charged at most once. The choice may depend on $x$, $F$ and the entire circuit. It may be randomized. A charge occurs at a kept AND whose two child traces are accepted but whose own trace is rejected. On $`C(x)=0`$ charge nothing. This last convention gives the candidate every opportunity to fail already on a positive.

A law passes for this candidate at budget $s$ if under some choices each individual gate pays with probability below $`1/s`$. On any correct candidate of size at most $s$ the union bound would give a positive chance to keep an accepting proof without a charge. That is impossible. Absence of charges propagates acceptance up the retained proof, yet the output trace is empty. The same argument yields the following criterion for an **arbitrary** candidate of that size.

* Some law passes if and only if some admissible witness sees either a false output or a true proof all of whose traces are accepted. In the reverse direction use a point mass.
* In particular, for a fixed witness and proof, having no charge is equivalent to acceptance of every retained trace. A chosen tree may use the same name several times. If it works, choose one of its successful continuations at each repeated name. Acyclicity preserves success at the output.

This uses the same propagation as [Pich, Section 4.1, page 23](https://users.ox.ac.uk/~coml0742/papers/approxj.pdf#page=23), whose preservation test there uses all gate pairs. [Oliveira, August 2018, page 12](https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/approximation-method-fusion-note.pdf#page=12) allows a law depending on the circuit. Here we restrict the payment to the proof that the law chooses. These comparisons establish neither independent priority nor a counterexample to either formal polynomial completeness theorem.

## A direct decision circuit

Use the original negative trace $`Y_g=\{y\in Y:g(y)=1\}`$ of each name $g$. Prune the original circuit with a predicate $`k_g(x)`$ at every name. First recompute a gate on its already pruned children, then AND the result with $`k_g(x)`$. At a source apply the same test directly. Call the output $`C'(x)`$. It is true exactly when an accepting proof survives all the tests, by induction on depth. The tests always use the **original** traces even when earlier names were pruned.

**Weak witnesses.** Assume every literal true at a positive occurs at some negative. Use $`k_g=[Y_g\ne\varnothing]`$, a nonuniform constant. This keeps exactly the traces of the greatest weak family, all nonempty traces. The assumption ensures this family is licensed. If no law passes, $C$ accepts all $X$ and $`C'`$ rejects all $X$. But on any $`y\in Y`$ every true name passes its own test, so $`C'(y)=C(y)`$. Thus

```math
f=C\land\neg C'.
```

Pruning costs no extra gates in the second copy, since a killed gate is replaced by zero. Compute the opposite sign of that copy by De Morgan duality. The total is at most $`2s+1`$. In particular, if $C$ uses only positive literals and the all-one word is positive, then $`C'`$ is monotone and false at the top, hence zero everywhere. **This candidate already computes the target.** The literal assumption holds throughout the full proper SAT catalogue once there are at least two distinct triples, by requiring every clause on a different triple.

**Exact witnesses.** Assume every restriction of a positive to at most two positions occurs on a negative. This holds on SAT with at least three distinct triples. At name $g$ use

```math
k_g(x)=\bigwedge_{j=1}^n [\exists y\in Y_g:\ y_j=x_j].
```

This is the [greatest exact family](charging-only-true-gates-on-sat-permissions.md#reconstruction-by-the-greatest-exact-family). Each test is a subcube, possibly empty. A successful proof under any exact family survives these tests, and conversely a surviving proof works for the greatest one. All tests pass at a negative whenever the corresponding gate is true. The same decision identity follows if no law passes. Choose blocks of $`\max(1,\lfloor\frac12\log_3 n\rfloor)`$ input positions and precompute all subcube tests in each block by adding one literal or skipping the position. There are at most $`\sqrt n`$ final tests per full block for all large $n$, and the prefix cost per block has that same order. At each gate use one per block. Sources need no test on positives or negatives by the literal assumption. The total size is

```math
O\left((s+n)n/\ln(2+n)\right).
```

This cost includes the complement of the second circuit. The subcubes may be specified nonuniformly.

## The large loss with exact literals is attainable

Take $`m\ge3`$ and three groups of $m$ raw bits $`a_i,b_i,c_i`$. Put $`G_i=a_i\land b_i`$ and $`W=\bigwedge_j c_j`$. Let $E$ be any bipartite edge set on the two copies of $`\{1,\ldots,m\}`$ containing the diagonal. Compare

```math
C=W\lor\bigvee_i G_i,\qquad
f_E=W\lor\bigvee_i\left(
  G_i\land\left(\bigvee_{k\ne i} a_k\lor\bigvee_{ij\in E}c_j\right)\right).
```

The candidate accepts every positive. Its $`3m-1`$ gates are minimal for its own output by essentiality and the binary fan-in bound. Every input of the target is also essential, as seen on single row and diagonal column settings. Every two-position setting extends to a negative by filling the other bits with zero. Exact witnesses therefore exist at every positive.

At a positive any proof using $W$ incurs a charge since $W$ has empty trace. If it uses $`G_i`$ then either another $a$-bit is true or the row has a true neighboring $c$-bit. Indeed if no other $a$-bit is true, positivity must come from this row or from $W$, and the diagonal handles $W$. Every negative satisfying $`G_i`$ has zero at the indicated bit. Exactness and upward closure reject $`G_i`$, while the two leaves are accepted. Thus the row AND itself pays. This argument excludes **every** accepting proof, even when multiple terms are true. In contrast, a weak witness can use a row proof whenever one is present, since every row alone is true on some negative.

Writing $`d_i`$ for the degree of row $i$, the only mistakes are false positives with just one $a$-bit, its paired $b$-bit, and no neighboring $c$-bit. Their uniform probability is

```math
\sum_i 2^{-m-1-d_i}\le m\,2^{-m-2}.
```

On the input with just $`a_i,b_i,c_j`$ set, the function recovers membership of $`ij`$ in $E$. Thus there are $`2^{m(m-1)}`$ distinct targets. Counting binary gate descriptions gives $`\Omega(m^2/\ln m)`$ gates for almost all of them. The pruning bound gives the matching upper order. This strengthens the [earlier graph test](choosing-a-distribution-after-seeing-every-gate.md#a-counterexample-at-the-same-budget) in the direction needed for chosen proofs. The present candidate can err only on negatives. Requiring a one-sided candidate that never errs on negatives would change the question. Under that requirement any incorrect candidate misses some positive, a free escape for the chosen-proof rule whenever that positive admits a witness.

## Lists fixed in advance

Let $`A_s`$ be the least list size in the [active rule on all true gates](how-many-laws-pay-for-the-active-readout.md), and $`P_s`$ the corresponding least size when the proof chooses its accepting branches. Use either convention for input literals, the same on both sides. For every $s$,

```math
P_s\le A_s\le P_{4s}.
```

The first inequality just restricts charges. For the second, compute every paid gate of an old candidate and its opposite by dual rails, at cost at most $`2s`$. Form the OR of the two signs of each paid name and take the AND over the results. This costs less than $`2s`$ more, using the constant one for an empty conjunction. Every accepting proof at $x$ must visit every original gate true at $x$, because exactly one rail in its clause is true. Preserve the old gate computations on their original rails. The candidate always answers one. A list working on these circuits bounds every old active probability by $`1/(4s)`$, proving the inequality.

One can also prescribe an output $H$ that accepts every positive, at the added cost of its circuit and one AND, by conjoining it to the construction. On the [altered permission family](how-many-laws-pay-for-the-active-readout.md#quantifiers-and-labels) take $`H=B\lor 1_U`$. This preserves the affine answers and only adds the unmarked table entries to the altered positives. The cost is $`o(s)`$. Thus even after the branch choices the list order on that family remains

```math
\Theta\left(D\ln D\,/\,\ln(2+M/(D\ln D))\right)
```

in the earlier interval $`C_0s\le D\le c_0 s^2`$ after increasing the lower constant. Use the lower bound at $`\lfloor D/5\rfloor`$ and the upper at $D$. The comparison permits arbitrary rewiring after seeing the list. It does not permit the counting proof to simplify the circuit before charging gates. Semantic simplification removes the extra conjunct entirely. The read-once example does not use this device.

## Actual shared elimination

[The replay](../experiments/cutting_every_accepting_certificate_in_shared_elimination.py) uses the two [shared elimination circuits](charging-only-true-gates-on-sat-permissions.md#two-circuit-checks), the same 362 positive and 662 negative restrictions and the respective greatest families. For each positive and selected set of AND names, delete the gates where that witness would pay **in the original computation**, then recompute the root. A surviving proof exists exactly when the pruned root is true. Testing subsets in increasing cardinality gives the following counts under both layouts.

| Acceptance | Active loss sites | Minimum sites covering all positives | Minimum sets covering all positives | Of those, sets hitting every proof |
|---|---:|---:|---:|---:|
| Exact | 12 | 8 | 4 | 2 |
| Weak | 19 | 5 | 15 | 1 |

The same nine extra binary gates reduce both optima to one, charging the root of every proof. Run `python3 -B experiments/cutting_every_accepting_certificate_in_shared_elimination.py`. It also checks every graph on three and four rows with the diagonal fixed, and four six-row graphs. Of 4,096 four-row targets the false positive counts range from 32 through 256 of 4,096 inputs. The unbounded circuit count is written.

[ChoosingOneAcceptingCertificate.lean](../lean/ChoosingOneAcceptingCertificate.lean) checks chosen-proof propagation, the two necessary acceptance predicates, preservation at negative inputs and the difference identity under the blocking hypothesis. Lean 4.19.0 with `--trust=0 -DwarningAsError=true` and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` reports at most `propext`, `Classical.choice` and `Quot.sound`. The earlier greatest-family proof supplies exact sufficiency. The implementation costs and outer quantifiers are handwritten. No class assumption is used.

## The remaining SAT test and a clean replay

For clarity, the weak version leaves the following exact question on full signed SAT. For every fixed exponent $k$, are there arbitrarily large catalogue lengths $n$ with this property for **every** circuit of size at most $`n^k`$ that accepts every satisfiable input? There must exist a satisfiable input and one accepting proof on it for which **each visited name** is true on *some* unsatisfiable input. Different names may need different unsatisfiable inputs. In particular the output name needs one.

The forward reduction from SIZE uses the $`2s+1`$ bound with the exponent increased by one for large $n$. Conversely a correct circuit has no such proof, so the requested property implies SIZE. On the affine promise, shared elimination already makes it false for large exponents. Requiring one common negative for every name would fail even for an expansion of the constant one computed as the conjunction, over all input bits, of that bit OR its complement. Every accepting proof then fixes all input bits. The individual negative choices are part of the open question.

The following commands replay the eight Lean files and seven finite programs on the [signed research snapshot](https://github.com/amcnamara/__research/commit/f86f476e2600f56da78ef47186bcf1fa9fb4301c). They assume the pinned mathlib checkout and compiled dependencies in the sibling `math` workspace, Lean 4.19.0 on the path and Python with Z3 4.15.4. The 35 printed axiom reports use only the standard axioms listed above. A clean project build of these modules still leaves the surrounding asymptotic arguments to review.

```sh
python3 -B - <<'PY'
import os
import subprocess as sp
import tempfile
from pathlib import Path

os.environ["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.19.0"
base = Path("../math").resolve()
rev = "f86f476e2600f56da78ef47186bcf1fa9fb4301c"
assert sp.check_output(["git", "rev-parse", "HEAD"], text=True,
                       cwd=base/".lake/packages/mathlib").strip() == \
       "c44e0c8ee63ca166450922a373c7409c5d26b00b"
deps = sp.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                       cwd=base, text=True).strip().split(":")
with tempfile.TemporaryDirectory() as temp:
    root = Path(temp)
    proc = sp.Popen(["git", "archive", rev, "lean", "experiments"],
                    stdout=sp.PIPE)
    sp.run(["tar", "-xf", "-"], cwd=root, stdin=proc.stdout, check=True)
    assert proc.wait() == 0
    os.environ["LEAN_PATH"] = ":".join([str(root/"lean")] +
                                      [str(base/p) for p in deps])
    for name in """CompactFusionMasks ActiveFusionProjection
            ActiveFusionProbability MaximalPermissionChanges ChargedFeaturePairs
            OneTableForManyActiveLaws ActiveLossOnFewNegativeMatches
            ChoosingOneAcceptingCertificate""".split():
        sp.run(["lean", "--trust=0", "-DwarningAsError=true",
                "-o", name+".olean", name+".lean"], cwd=root/"lean", check=True)
    for name in """sharing_boolean_elimination_under_the_affine_permission_guard
            a_mask_walk_inside_one_fixed_affine_sat_candidate
            changing_only_maximal_negative_sat_permissions
            reading_two_literals_of_a_shared_permission_circuit
            testing_the_same_gate_budget_in_the_fusion_rule
            matching_random_shares_on_genuine_sat_permissions
            cutting_every_accepting_certificate_in_shared_elimination""".split():
        sp.run(["python3", "-B", name+".py"], cwd=root/"experiments", check=True)
PY
```
