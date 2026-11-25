import PhysicalPnp.WiringCurvePhases
import PhysicalPnp.SharingCircleNative

/-! The three public seam ports can carry any permutation. The exact
contraction tests three phases and multiplies by the common number of
extensions through the copy gadgets. -/
namespace PhysicalPnp.WiringCurve

open SharingCircle
open private rotate_mod from PhysicalPnp.SharingCircle

def survivors (σ : Order n) : Finset (Fin 3) := Finset.univ.filter fun p=>Reduced (rot n) σ (phase p)

theorem phase_count (r : ℕ) {σ : Order (3*r+3)} (arc : Arc σ) :
    Fintype.card (Core (rot _) σ)=(survivors σ).card := by
  let f (p : ↥(survivors σ)) : Core (rot _) σ := ⟨phase p.val,(Finset.mem_filter.mp p.property).2⟩
  have inj : Function.Injective f := fun p q eq=>Subtype.ext (phase_injective r (congrArg Subtype.val eq))
  have onto : Function.Surjective f := by
    intro a; obtain ⟨p,hp⟩:=phases_exhaustive r arc a
    refine ⟨⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp ▸ a.property⟩⟩,Subtype.ext hp.symm⟩
  simpa using (Fintype.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm

theorem arc_count (r : ℕ) {σ : Order (3*r+3)} (arc : Arc σ) :
    Fintype.card (Full (rot _) σ)=(survivors σ).card * 4^(r+1) := by
  rw [full_count,phase_count r arc,show 3*r+3-(3*r+3)/3=2*(r+1) by omega,pow_mul]
  rfl

theorem arc_sat (r : ℕ) {σ : Order (3*r+3)} (arc : Arc σ) :
    HistoryCNF.BinarySAT (word (rot _) σ) ↔ (survivors σ).Nonempty := by
  rw [word_iff];constructor
  · rintro ⟨a,ok⟩; obtain ⟨p,hp⟩:=phases_exhaustive r arc ⟨a,ok⟩
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp ▸ ok⟩⟩
  · rintro ⟨p,hp⟩;exact ⟨_,(Finset.mem_filter.mp hp).2⟩

def seamMap (m : ℕ) (π : Order 3) : Order (m+3) :=
  finSumFinEquiv.symm.trans (((Equiv.refl (Fin m)).sumCongr π).trans finSumFinEquiv)
def ports (r : ℕ) (π : Order 3) : Order (3*r+3) := (seamMap (3*r) π).trans (straight _)
def file (r : ℕ) (π : Order 3) := word (rot _) (ports r π)

theorem ports_head (r : ℕ) (π : Order 3) : Arc (ports r π) := by
  intro i;change ports r π (finSumFinEquiv (Sum.inl i))=_;simp [ports,seamMap]

private theorem ports_tail (r : ℕ) (π : Order 3) (i : Fin 3) :
    ports r π (Fin.natAdd (3*r) i)=straight _ (Fin.natAdd (3*r) (π i)) := by
  change ports r π (finSumFinEquiv (Sum.inr i))=_;simp [ports,seamMap]

private theorem tail_phase (r : ℕ) (j p : Fin 3) :
    phase p (straight _ (Fin.natAdd (3*r) j))=decide ((j.val+2)%3=p.val) := by
  let i:=Fin.natAdd (3*r) j
  have div:3∣3*r+3:=by omega
  have r₁:=rotate_mod div i
  have r₂:=rotate_mod div (rot _ i)
  have val : i.val=3*r+j.val:=rfl
  change decide ((rot _ (rot _ i)).val%3=p.val)=_
  rw [r₂,←Nat.mod_add_mod (rot _ i).val 3 1,r₁,Nat.mod_add_mod,val]
  rw [show 3*r+j.val+1+1=3*r+(j.val+2) by omega,Nat.mul_add_mod]

def allowed (π : Order 3) : Finset (Fin 3) := Finset.univ.filter fun p=>
  ∀j : Fin 3,decide (((π j).val+2)%3=p.val)=decide ((j.val+2)%3=p.val)

theorem seam_phases (r : ℕ) (π : Order 3) : survivors (ports r π)=allowed π := by
  ext p;simp only [survivors,allowed,Finset.mem_filter,Finset.mem_univ,true_and]
  have reg:=phase_straight (3*r+3) (by omega) p
  constructor
  · intro h j;have eq:=h (Fin.natAdd (3*r) j);have old:=reg (Fin.natAdd (3*r) j)
    rw [ports_tail] at eq
    rw [tail_phase] at eq old
    cases a:decide (((π j).val+2)%3=p.val) <;> cases b:decide ((j.val+2)%3=p.val) <;> simp_all
  · intro h i;have old:=reg i
    suffices eq:phase p (ports r π i)=phase p (straight _ i) by rw [eq];exact old
    refine Fin.addCases (fun t=>congrArg (phase p) (ports_head r π t)) (fun t=>?_) i
    rw [ports_tail,tail_phase,tail_phase];exact h t

theorem seam_count (r : ℕ) (π : Order 3) :
    Fintype.card (Full (rot _) (ports r π))=(allowed π).card * 4^(r+1) := by
  rw [arc_count r (ports_head r π),seam_phases]

theorem identity_phases : allowed (1 : Order 3)=Finset.univ := by decide +kernel
theorem swap_phases : allowed (Equiv.swap (0 : Fin 3) 1)={1} := by decide +kernel
theorem rotation_phases : allowed (rot 3)=∅ := by decide +kernel

theorem matched_counts (r : ℕ) :
    Fintype.card (Full (rot _) (ports r (Equiv.swap 0 1)))=4^(r+1) ∧
    Fintype.card (Full (rot _) (ports r (rot 3)))=0 ∧
    (file r (Equiv.swap 0 1)).length=(file r (rot 3)).length := by
  simp [seam_count,swap_phases,rotation_phases,file,same_length (rot _) (ports r (Equiv.swap 0 1)) (ports r (rot 3))]

theorem old_reader_misses (r : ℕ) : HistoryCNF.BinarySAT (file r (Equiv.swap 0 1)) ∧
    Reader.read (file r (Equiv.swap 0 1))=false := by
  constructor
  · rw [file,arc_sat r (ports_head r _),seam_phases,swap_phases];simp
  · apply Bool.eq_false_iff.mpr
    intro yes
    rw [file,Reader.checked,eval_iff] at yes
    have h:0∈survivors (ports r (Equiv.swap 0 1)):=Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,reduced_of_checks _ yes⟩
    rw [seam_phases,swap_phases] at h
    simp at h

end PhysicalPnp.WiringCurve
