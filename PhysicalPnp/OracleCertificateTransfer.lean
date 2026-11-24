import PhysicalPnp.OracleEffective
import PhysicalPnp.OracleOrdinaryVerifier
import PhysicalPnp.OptimalCertificates

/-! An ordinary polynomial verifier for either answer of the explicit
separating memory has a consequence for ordinary P versus NP. With an
ordinary polynomial membership decider, its sparse unary search language
has an ordinary verifier with one possible accepting certificate per input. -/
namespace PhysicalPnp.OracleCertificateTransfer

open OraclePhysical OracleOrdinaryVerifier OptimalCertificates

/-- The complement machine flips the output of each halting transition.
It has the same live states, moves, tape contents, and clock as the
original machine. Applying the construction twice gives the converse. -/
theorem complement_iff (L : Language) : InP (complement L) ↔ InP L := by
  refine ⟨fun decider => ?_,p_complement⟩
  simpa only [twice] using p_complement decider

theorem either_certificate {a : Oracle} (separation : ¬ Native.InP a (language a))
    (certificate : InNP a ∨ InCoNP a) : ¬ PEqualsNP := by
  intro equality
  apply excludes_equality separation _ equality
  rcases certificate with marks | nonmarks
  · exact (equality a).mpr marks
  · exact (complement_iff a).mp ((equality (complement a)).mpr nonmarks)

theorem effective_criterion (B : ℕ) (marks : List Word) :
    (InNP (OracleEffective.effective B marks) ∨ InCoNP (OracleEffective.effective B marks)) →
      ¬ PEqualsNP := either_certificate (OracleEffective.separates B marks).2

theorem tally_outside (B : ℕ) (marks : List Word) :
    ¬ InP (language (OracleEffective.effective B marks)) :=
  fun decide => (OracleEffective.separates B marks).2 (PaddedOracle.ordinary_p _ decide)

/-- A bounded certificate accepted by an ordinary deterministic verifier. -/
def Accepts (V : Machine) (p : Polynomial ℕ) (x w : Word) : Prop :=
  (V.run (V.initial x w) (p.eval x.length)).control = .halt true

/-- Ordinary unambiguous NP, with the same finite machine, certificate
bound, totality condition and time convention as ordinary NP. -/
def InUP (L : Language) : Prop :=
  ∃ (V : Machine) (s p : Polynomial ℕ),
    (∀ x w : Word, w.length ≤ s.eval x.length →
      ∃ b, (V.run (V.initial x w) (p.eval x.length)).control = .halt b) ∧
    (∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ s.eval x.length ∧ Accepts V p x w) ∧
    ∀ x u v : Word, u.length ≤ s.eval x.length → v.length ≤ s.eval x.length →
      Accepts V p x u → Accepts V p x v → u = v

theorem up_subset_np {L : Language} (unambiguous : InUP L) : InNP L := by
  obtain ⟨V,s,p,total,models,_⟩ := unambiguous
  exact ⟨V,s,p,total,models⟩

/-- Exact acceptance on the original shared input-and-witness tape,
including wrong lengths and non-unary inputs. -/
theorem accepts_iff (D : Machine) (p : Polynomial ℕ) (a : Oracle)
    (decides : ∀ w, (D.run (D.initial w []) (p.eval w.length)).control = .halt (a w))
    (x w : Word) :
    Accepts (verifier D) (arrangement+p) x w ↔
      x = unary x.length ∧ w.length = x.length ∧ a w = true := by
  rw [Accepts,verifies D p a decides]
  by_cases good : Good x w
  · simp only [if_pos good,Control.halt.injEq]
    exact ⟨fun h => ⟨good.1,good.2,h⟩,fun h => h.2.2⟩
  · rw [if_neg good]
    simp only [Control.halt.injEq,Bool.false_eq_true,false_iff]
    exact fun h => good ⟨h.1,h.2.1⟩

/-- Uniqueness even compares unrestricted candidate words. An accepting
computation already enforces the exact length of the certificate. -/
theorem accepts_unique (D : Machine) (p : Polynomial ℕ) (a : Oracle)
    (decides : ∀ w, (D.run (D.initial w []) (p.eval w.length)).control = .halt (a w))
    (sparse : Sparse a) (x u v : Word)
    (hu : Accepts (verifier D) (arrangement+p) x u)
    (hv : Accepts (verifier D) (arrangement+p) x v) : u = v := by
  obtain ⟨_,ulen,umark⟩ := (accepts_iff D p a decides x u).mp hu
  obtain ⟨_,vlen,vmark⟩ := (accepts_iff D p a decides x v).mp hv
  exact sparse u v (ulen.trans vlen.symm) umark vmark

theorem sparse_verified {a : Oracle} (sparse : Sparse a) (implementation : InP a) :
    InUP (language a) := by
  obtain ⟨D,p,decides⟩ := implementation
  refine ⟨verifier D,Polynomial.X,arrangement+p,fun x w _ => ⟨_,verifies D p a decides x w⟩,?_,
    fun x u v _ _ hu hv => accepts_unique D p a decides sparse x u v hu hv⟩
  intro x
  by_cases hx : x = unary x.length
  · rw [language,if_pos hx,slice_iff]
    simp only [Polynomial.eval_X,accepts_iff D p a decides]
    exact exists_congr fun w => ⟨fun h => ⟨h.1.le,hx,h⟩,fun h => h.2.2⟩
  · simp [language,hx,accepts_iff D p a decides]

/-- The same explicit memory with the empty prefix. A polynomial ordinary
membership decider would give an ordinary unambiguous unary language
outside ordinary P. The P exclusion itself is unconditional. -/
theorem unambiguous_tally (implementation : InP (OracleEffective.effective 0 [])) :
    InUP (language (OracleEffective.effective 0 [])) ∧
      ¬ InP (language (OracleEffective.effective 0 [])) :=
  ⟨sparse_verified (OracleEffective.sparse_empty 0) implementation,tally_outside 0 []⟩

end PhysicalPnp.OracleCertificateTransfer
