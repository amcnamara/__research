# Can weighted perfect matchings compute the warm sum?

Weighted perfect matchings give an established polynomial-time method for evaluating suitable planar networks. A holographic reduction can change the Boolean basis on connected components while preserving the contracted scalar. This offers a symbolic way to compute some physical partition sums without measuring their low bits. We tested a local replacement in which one Boolean edge joins each external pin to a binary constraint. Even one soft OR clause defeats a common, single-sector replacement of its three components. [Valiant on holographic algorithms](https://doi.org/10.1137/070682575) · [Cai and Gorenstein on matchgate signatures](https://theoryofcomputing.org/articles/v010a007/)

## Four settings of two physical pins

Give each input bit a pin that can request zero or one. A correct pin contributes weight one and a violated pin contributes z. Add a binary OR with the same weights for satisfaction and violation. Sum over both actual bits. The four results, indexed by the two requested values, form a 2×2 table R. All four entries are positive for positive z. Lean calculates

$$
\det R = (1-z^2)^2(z-1).
$$

For every 0 < z < 1 the determinant is nonzero. This includes the entire range of the warm residue experiment. The test uses the soft local factors of a Boolean clause model. Agreement of a CNF with a verifier at zero energy alone would not establish agreement of their full finite-temperature sums. [Table and determinant](../PhysicalPnp/MatchingReadout.lean) · [Warm residue](warm-readout.md)

## The restriction imposed by a perfect matching

For a matchgate, a boundary bit specifies whether its terminal vertex is deleted. Any perfect matching of the remaining graph covers its vertices in pairs. The number deleted must therefore have the same parity as the original number of vertices. This argument works with arbitrary edge weights and survives cancellations. At a one-bit interface, a single gadget can have support on only one of the two bit values. At two bits it can have support on the even inputs or on the odd inputs. `deleted_parity` proves the counting step using mathlib's perfect matchings. [Graph and interface proofs](../PhysicalPnp/MatchingReadout.lean)

Use a common binary gadget and let each pin independently choose its own unary gadget. If all four settings produce a nonzero result, every pair of supported labels must have the parity allowed by the middle gadget. Fixing the right setting shows the left label has to be the same for both left settings. Fixing the left setting gives the same conclusion on the right. All four readings then factor into a left scalar, one common middle scalar, and a right scalar. Their determinant is zero.

This rules out any such substitution preserving the readings, even with complex internal weights and independent choices of the two pin encodings. In the warm range 2/5 ≤ z ≤ 1/2 the magnitude of the true determinant is at least 9/32. Lean also excludes approximations by real rational readings with absolute error at most 1/128 in every entry. [Exact and robust obstructions](../PhysicalPnp/MatchingReadout.lean)

The proof uses a single component of definite parity at each one-bit interface. Every Boolean two-bit factor can be split algebraically into its even and odd parts, whose sum is the original factor. `two_sectors` checks this bypass at the level of support. An algorithm using a sum of matching networks or multiple interface bits would have to control its total number of terms, encoding size and runtime. A direct rewrite of this particular clause is easy. Existing planar counting classifications give a broader boundary for specified Boolean constraint libraries. The four-setting test here singles out a concrete observable and a constant error tolerance. [Parity decomposition](../PhysicalPnp/MatchingReadout.lean) · [Cai, Lu and Xia on planar counting CSP](https://arxiv.org/abs/1008.0683)
