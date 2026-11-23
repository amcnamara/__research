import PhysicalPnp.ClauseLocalAffineBlock
import PhysicalPnp.ParityBasisCut
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.CharP.Two

/-! The intersection of all necessary parity equations cuts out a local
relation exactly when it is closed under ternary XOR. The separation argument
works in every dimension. Only the runtime enumeration is restricted to three. -/
namespace PhysicalPnp.ClauseLocalAffine

open ClauseWalsh (parity)
open ParityCutRank (Space bit word)

/-- Every coordinate character that is constant on the accepted rows. -/
def Hull (f : Bits n→Bool) (x : Bits n) :=
  ∀ (s : Finset (Fin n)) (b : Bool),(∀u,f u=true → parity s u=b) → parity s x=b

theorem hull_of_mem (f : Bits n→Bool) (x : Bits n) (hx : f x=true) : Hull f x :=
  fun _ _ valid=>valid x hx

theorem parity_xor3 (s : Finset (Fin n)) (x y z : Bits n) :
    parity s (xor3 x y z)=((parity s x ^^ parity s y) ^^ parity s z) := by
  apply bit.injective
  simp only [ParityCutRank.bit_add,ParityBasis.bit_parity,xor3,Finset.sum_add_distrib]

theorem parity_closed (s : Finset (Fin n)) (b : Bool) : Closed (fun x=>decide (parity s x=b)) := by
  intro x y z hx hy hz
  simp only [decide_eq_true_eq] at hx hy hz ⊢
  rw [parity_xor3,hx,hy,hz]; cases b <;> rfl

theorem hull_closed (f : Bits n→Bool) (x y z : Bits n) (hx : Hull f x) (hy : Hull f y) (hz : Hull f z) :
    Hull f (xor3 x y z) := by
  intro s b valid
  rw [parity_xor3,hx s b valid,hy s b valid,hz s b valid]; cases b <;> rfl

private theorem word_xor3 (x y z : Bits n) : word n (xor3 x y z)=word n x+word n y+word n z := by
  funext i
  change bit ((x i ^^ y i) ^^ z i)=bit (x i)+bit (y i)+bit (z i)
  simp only [ParityCutRank.bit_add]

private theorem translated_closed (f : Bits n→Bool) (closed : Closed f) (u v w : Space n)
    (hu : f ((word n).symm u)=true) (hv : f ((word n).symm v)=true) (hw : f ((word n).symm w)=true) :
    f ((word n).symm (u+v+w))=true := by
  obtain ⟨x,rfl⟩ := (word n).surjective u
  obtain ⟨y,rfl⟩ := (word n).surjective v
  obtain ⟨z,rfl⟩ := (word n).surjective w
  simp only [←word_xor3,Equiv.symm_apply_apply] at *
  exact closed x y z hu hv hw

private def shifted (f : Bits n→Bool) (o : Bits n) (present : f o=true) (closed : Closed f) : Submodule (ZMod 2) (Space n) where
  carrier := {u | f ((word n).symm (u+word n o))=true}
  zero_mem' := by simpa using present
  add_mem' := by
    intro u v hu hv
    let a := word n o
    have twice : a+a=0 := by funext i; exact CharTwo.add_self_eq_zero (a i)
    have accepted := translated_closed f closed (u+a) (v+a) a hu hv (by simpa [a] using present)
    have reorder : (u+a)+(v+a)+a=u+v+a+(a+a) := by abel
    rwa [reorder,twice,add_zero] at accepted
  smul_mem' := by
    intro c u hu
    obtain ⟨b,rfl⟩ := bit.surjective c
    cases b
    · simpa using present
    · simpa using hu

/-- A binary linear functional is exactly a parity mask, found by its values
on the coordinate basis. -/
private theorem mask_of_dual (L : Space n →ₗ[ZMod 2] ZMod 2) :
    ∃s : Finset (Fin n),∀x : Bits n,L (word n x)=bit (parity s x) := by
  classical
  let s := Finset.univ.filter (fun i : Fin n=>L (Pi.single i 1)≠0)
  refine ⟨s,fun x=>?_⟩
  have expand : L (word n x)=∑i,L (Pi.single i (bit (x i))) := by
    change _=∑i,L (Pi.single i ((word n x) i))
    rw [←map_sum,Finset.univ_sum_single]
  rw [expand,ParityBasis.bit_parity,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have binary (v : ZMod 2) : v=0 ∨ v=1 := by revert v; decide
  rcases binary (L (Pi.single i 1)) with h|h <;> cases b : x i <;> simp [b,h]

theorem separates (f : Bits n→Bool) (closed : Closed f) (x : Bits n) (outside : f x=false) :
    ∃ (s : Finset (Fin n)) (b : Bool),(∀u,f u=true → parity s u=b) ∧ parity s x≠b := by
  classical
  by_cases nonempty : ∃o,f o=true
  · obtain ⟨o,ho⟩ := nonempty
    let T := shifted f o ho closed
    have external : word n x-word n o∉T := by
      change ¬f ((word n).symm (word n x-word n o+word n o))=true
      simp [outside]
    obtain ⟨L,miss,zero⟩ := Submodule.exists_dual_map_eq_bot_of_nmem external inferInstance
    obtain ⟨s,formula⟩ := mask_of_dual L
    have vanish (u : Bits n) (hu : f u=true) : L (word n u)=L (word n o) := by
      apply sub_eq_zero.mp
      rw [←map_sub]
      apply (Submodule.mem_bot (R:=ZMod 2)).mp
      rw [←zero]
      exact ⟨word n u-word n o,by simpa [T,shifted] using hu,rfl⟩
    refine ⟨s,parity s o,fun u hu=>bit.injective ((formula u).symm.trans ((vanish u hu).trans (formula o))),?_⟩
    intro same
    apply miss
    rw [map_sub,formula x,formula o,same,sub_self]
  · push_neg at nonempty
    exact ⟨∅,true,fun u h=>(nonempty u h).elim,by simp⟩

theorem exact_iff_closed (f : Bits n→Bool) : (∀x,Hull f x ↔ f x=true) ↔ Closed f := by
  constructor
  · intro exact x y z hx hy hz
    exact (exact _).mp (hull_closed f x y z (hull_of_mem f x hx) (hull_of_mem f y hy) (hull_of_mem f z hz))
  · intro closed x
    refine ⟨?_,hull_of_mem f x⟩
    intro hx
    cases eq : f x
    · obtain ⟨s,b,h,nx⟩ := separates f closed x eq
      exact (nx (hx s b h)).elim
    · rfl

end PhysicalPnp.ClauseLocalAffine
