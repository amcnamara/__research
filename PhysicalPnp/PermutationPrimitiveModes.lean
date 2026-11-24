import PhysicalPnp.PermutationPrimitiveWave
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Trace

/-! The primitive eigenspace of a controlled permutation has one complex
coefficient per connected sector. Reading the amplitude at one fixed
anchor gives a linear equivalence and hence the multiplicity of the line. -/
namespace PhysicalPnp.PermutationPrimitiveWave

open Equiv Equiv.Perm

noncomputable def modes (p : Perm V) (z : ℂ) : Submodule ℂ (V→ℂ) where
  carrier := {f | IsWave p z f}
  zero_mem' := by intro x; simp
  add_mem' := by intro f g hf hg x; change f (p x)+g (p x)=_; rw [hf,hg]; simp [mul_add]
  smul_mem' := by intro c f hf x; change c*f (p x)=z*(c*f x); rw [hf]; ring

theorem anchored [Finite V] (p : Perm V) (z : ℂ) (base : V) (tour : p.IsCycleOn Set.univ)
    (hit : Present p z) : ∃f,IsWave p z f ∧ f base=1 := by
  obtain ⟨g,⟨x,live⟩,wave⟩:=hit
  obtain ⟨k,hx⟩:=(tour.2 (Set.mem_univ base) (Set.mem_univ x)).exists_nat_pow_eq
  have nz : g base≠0 := by
    intro zero
    rw [←hx,wave_pow _ _ _ wave,zero,mul_zero] at live
    contradiction
  refine ⟨fun v=>g v/g base,fun v=>?_,div_self nz⟩
  change g (p v)/g base=z*(g v/g base)
  rw [wave,mul_div_assoc]

theorem anchor_multiple [Finite V] (p : Perm V) (z : ℂ) (base : V) (tour : p.IsCycleOn Set.univ)
    (f g : V→ℂ) (hw : IsWave p z f) (gw : IsWave p z g) (one : g base=1) :
    ∀v,f v=f base*g v := by
  intro v
  obtain ⟨k,rfl⟩:=(tour.2 (Set.mem_univ base) (Set.mem_univ v)).exists_nat_pow_eq
  rw [wave_pow _ _ _ hw,wave_pow _ _ _ gw,one,mul_one,mul_comm]

noncomputable def sectorEquiv [Fintype V] (q : A→Perm V) (z : ℂ) (base : V)
    (primitive : IsPrimitiveRoot z (Fintype.card V)) :
    modes (controlled q) z ≃ₗ[ℂ] ({a // (q a).IsCycleOn Set.univ}→ℂ) := by
  classical
  have pos := Fintype.card_pos_iff.mpr ⟨base⟩
  let good := fun a=>(q a).IsCycleOn Set.univ
  have unit (a : Subtype good) := anchored (q a.val) z base a.property ((present_iff _ z pos primitive).2 a.property)
  let g (a : Subtype good) := Classical.choose (unit a)
  have wave (a : Subtype good) : IsWave (q a.val) z (g a) := (Classical.choose_spec (unit a)).1
  have one (a : Subtype good) : g a base=1 := (Classical.choose_spec (unit a)).2
  let put (c : Subtype good→ℂ) (v : A×V) := if h:good v.1 then c ⟨_,h⟩*g ⟨_,h⟩ v.2 else 0
  have valid (c : Subtype good→ℂ) : put c∈modes (controlled q) z := by
    rintro ⟨a,v⟩
    change put c (a,(q a) v)=z*put c (a,v)
    by_cases h:good a
    · simp only [put,h,dif_pos]
      rw [show g ⟨a,h⟩ ((q a) v)=z*g ⟨a,h⟩ v from wave ⟨a,h⟩ v]
      ring
    · simp [controlled,put,h]
  refine { toFun := fun f a=>f.val (a.val,base)
           invFun := fun c=>⟨put c,valid c⟩
           map_add' := fun _ _=>rfl
           map_smul' := fun _ _=>rfl
           left_inv := ?_
           right_inv := ?_ }
  · intro f
    apply Subtype.ext
    funext v
    obtain ⟨a,v⟩:=v
    have localWave : IsWave (q a) z (fun x=>f.val (a,x)) := fun x=>f.property (a,x)
    by_cases h:good a
    · simpa only [put,h,dif_pos] using
        (anchor_multiple _ z base h _ (g ⟨a,h⟩) localWave (wave ⟨a,h⟩) (one ⟨a,h⟩) v).symm
    · change put (fun i : Subtype good=>f.val (i.val,base)) (a,v)=f.val (a,v)
      simp only [put,h,dif_neg]
      apply Classical.byContradiction
      intro nz
      exact h (cycle_of_present _ z primitive ⟨fun x=>f.val (a,x),⟨v,Ne.symm nz⟩,localWave⟩)
  · intro c
    funext a
    change put c (a.val,base)=c a
    have h : good a.val:=a.property
    simp [put,h,one]

end PhysicalPnp.PermutationPrimitiveWave
