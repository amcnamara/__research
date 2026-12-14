# One changing voter and the shared Hall restriction

**Exactly 605 of 1,764 pairs of rules for the common answers pass the first shared restriction.** This counts rules, not completions. Changing the physical holes can change the common answer in at most one voting position on each branch. The two branches may use different voters. All such pairs using only the two majority favorites are still possible here.

## Inputs and test

Prescribe the [majority opening](a-majority-after-the-last-of-five-hall-squares.md#the-comparison-on-the-actual-permissions) at prices four and five. Each of five ordered blocks is a three-by-three array of positive cross permissions, numbered in row-major order from zero. On a positive graph name a sixteen-clique on the two shores of fifteen vertices. Its decisive block supplies at least four local names. With exactly four all twelve outside names are forced. We allow surplus and arbitrary negative outputs. A change of any names on a descending chain, including a voluntary change, costs one. The height counts constant runs, including the initial one.

Write $`P_j`$ for mask 511 with bit $j$ cleared. A voting position can give bit zero via either $`P_0,P_4`$ or bit one via either $`P_1,P_3`$. The last four blocks, called the tail here, have three voting positions and a nonvoter. Fix one physical choice for each bit of each position. This gives a box with sixteen profiles. We use all 256 boxes. Also allow all tail restrictions preserving price four. In each position these are the sixteen masks in the earlier checker's CLOSED set. Each has either one of the four punctures above it or two giving opposite bits.

Test the first masks $`g_0=485`$, $`g_1=500`$ and their intersection $m=484$. They have prices 3, 3 and 2. Their entire local menus of four-sets are respectively $(39,45,60)$, $(39,54,60)$ and $(39,60)$, as decimal six-bit words with rows first. No five-set fits. A local favorite of a tail puncture is the unique report there surviving every price-four restriction. At holes $0,4,1,3$ these are $54,45,46,53$ respectively, with no surplus alternative.

The following finite test uses necessary consequences of a 27-run selector with that opening.

* Respect the sum of prices as floor and all comparable inequalities. A changed full word needs a strict level drop. Include comparisons with the opening. At $`g_b`$ the eight profiles with voter majority $b$ in each box have level at most 20, one above the floor. Indeed the prescribed five square losses followed by $509,493,485$ or $509,508,500$ cost seven changes. The first two names along those paths are respectively $54,46$ or $45,46$ and the second name is lost at the third mask.
* Enforce the [seven agreeing reports](two-returns-to-a-live-first-hall-block.md#a-majority-forbids-a-common-departure-to-the-nonvoter) on each adverse eight. Their common answer is in the first block or is a majority favorite of a voter. In the latter case the exception is among the two profiles with that voter in the minority. The original argument allows arbitrary aligned holes since it uses only distinct favorites and the ban on both aligned endpoints attaining the floor with identical companions.
* Enforce that ban here and the [seven-of-eight bound](a-second-change-at-price-four-on-six-hall-blocks.md#a-bound-using-only-pairs-of-coordinates). On varying any three tail positions between the aligned choices, at least two profiles must achieve two levels above the floor, even with the fourth tail mask restricted.

We ask which ordered pairs of **maps from boxes to common full reports** can pass these tests. No test at still lower first masks or at lower tail prices is presumed.

## One physical choice can matter

Fix $b$. Changing just the physical minority choice of a voter preserves six profiles of the adverse eight. Changing either nonvoter choice preserves four. Thus neither can affect the common answer, as each box has at most one exception. This leaves the Boolean cube of three physical majority choices.

Changing majority choice $i$ leaves two shared profiles, both with $i$ in the minority. If the common answer changes, [the two shared inputs](two-physical-holes-for-the-same-hall-vote.md#only-two-orders) must give the two distinct answers in one order or the other. This spends the exception in both boxes. Two changing edges incident with one cube vertex would require exceptions with different minority voters. Hence the map has sensitivity at most one.

The standard minimum-degree bound also gives this classification, by applying [Ambainis and Vihrovs, Corollary 1](https://eccc.weizmann.ac.il/report/2014/077/revision/2/download/#page=5) to each nonempty fiber. Directly, move a changing edge one parallel step through a square. Neither endpoint can change on this step, so the same ordered pair appears on the opposite edge. Repeating shows that a nonconstant map depends on exactly one voter $i$. Both answers are either in the first block or on $i$, since any voting answer has its exception at that voter. A constant answer must be in the first block, as each voter's two favorites differ.

This gives three constants and three choices of $i$ with $4^2-3$ nonconstant ordered pairs each. All 42 maps occur at the single branch. Of these, 23 use no first answer lost at $m$, including two constants.

## Which pairs fail

Call a map surviving if all its common answers remain legal on passage from its branch to $m$ at their original tail profiles. **Both maps must survive or one must be a surviving constant.**

At $m$ every tail has level at most 20 by an adverse ancestor. A high profile at $m$, meaning level 20, must therefore retain every adverse ancestor's actual report.

If both maps can lose their answer, choose physical majority holes witnessing both losses in a single box. The choices for the two bits are independent. Only the two exceptions can then be high. Two disjoint triples, one at each setting of the nonvoter, require at least four high profiles.

Suppose one map loses its answer and the other survives but changes with voter $i$. Fix a box giving the lost common answer. Vary only the physical majority choice of $i$ for the surviving branch, giving common answers $U,V$ respectively. For each choice, fix position $i$ to the intersection of its two punctures and vary the remaining triple at $m$. A high profile there needs agreement with both single settings of $i$ on their respective adverse branches.

* When both other voters favor the losing branch, both settings of $i$ are in its adverse eight. At least one has the lost name.
* When both favor the surviving branch, at most one of the two nonvoter settings can be high. With $i$ in that majority the report is the common answer. With $i$ in the minority the two settings give $U,V$ in opposite slots, in some order.
* Thus each triple needs a high profile where the other voters disagree. Its parent at the losing setting of $i$ must be the exception. At the surviving setting of $i$ the answer is forced, since $i$ is in that majority.

The four possible mixed parents on the losing side are **identical inputs** for either physical choice on the surviving side. At most one can be exceptional, because the common losing answer is the same in both boxes. Its actual word would have to be both $U$ and $V$. This excludes 798 further pairs after the first 361.

## Tables attaining the comparison

For each surviving pair of maps in the sense of the stated alternative, use the following rule on each adverse eight. A constant gives that report. For a changing voter $i$ use its corresponding common answer when $i$ votes with the majority. When it votes against, choose the first or second of its two possible answers according to the nonvoter bit. This gives exactly seven agreements. The original [eleven-run selector](a-return-saves-one-inversion-on-two-three-by-three-hall-blocks.md) gives these very choices on the designated voter and nonvoter punctures for the all-favorite map, after exchanging the first two local columns of the designated voter for branch one.

At a tail restriction, collect the reports on the adverse single-puncture profiles above it. At $`g_b`$ use just branch $b$. At $m$ use both.

1. If the collection is empty, take first word 39 at level 21. This occurs only at a branch with the other majority resolved.
2. If exactly one distinct report occurs and remains legal, take it at level 20.
3. Otherwise take first word 39 at level 19.

Restrictions add reports or remove legal options. Equal levels therefore retain names. The level-21 case has all earlier opening labels at least 22. The checker verifies all aligned floor comparisons at each branch. At $m$ the floor is 18.

To see why the required high triples exist at $m$, first suppose one map is a surviving constant. Make two varying voters give it their majority. Both choices at the third varying position work. Otherwise both maps survive. If the nonvoter is fixed, take the two unanimous voting triples. If a voter is fixed, let the other two voters agree on $b$. For each $b$ at least one nonvoter setting works. Only a map depending on the fixed voter needs attention. If a majority puncture lies above its fixed mask, match that answer using the nonvoter. Otherwise one of the two answers remains legal, since a first answer survives and at least one of the two majority favorites survives at every closed mask. Choose the corresponding nonvoter bit. The same two-voter prescription for the opposite majority gives level 21 at each branch.

Thus $`23^2+2\cdot19\cdot2=605`$ pairs pass. The [source check](../experiments/check_hall_voting_holes_at_the_shared_first_mask.py) verifies 262,144 one-coordinate comparisons per first mask and 4,096 triples per table. On the 605 joint tables at $m$, exactly two high profiles occur in 74,496 of the 2,478,080 triple tests. Run with Python, NumPy and assertions enabled. [HallVoterCoordinate.lean](../lean/HallVoterCoordinate.lean) checks parallel propagation and the contradictory exceptional word from the stated local premises. Lean 4.19 at trust zero reports all three declarations axiom-free.

The labels bound a finite comparison. The five-block gap of 27 to 28 runs remains, as does 32 versus 33 after five singleton permissions. The next extension must accommodate losses below this restriction or a simultaneous fall in a tail price. This restricted named-witness test gives no bound on unrestricted polynomial-time decision.
