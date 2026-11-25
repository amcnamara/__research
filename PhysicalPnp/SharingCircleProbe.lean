import PhysicalPnp.SharingCirclePropagation
import PhysicalPnp.SharingCircleNative
import PhysicalPnp.SharingCircleSize

/-! On the same original negative word, at most nine numerical names can
be derived by unit propagation from the three-use variable at address 12.
The full ordinary single-head reader also handles the matched positive word. -/

namespace PhysicalPnp.SharingCircle.Probe

open Std.Sat Propagation

private theorem safe_map (c : CNF.Clause α) (f : α→β) (inj : Function.Injective f)
    (p : α→Option Bool) (q : β→Option Bool) (agree : ∀i,q (f i)=p i) (safe : Safe p c) :
    Safe q (c.relabel f) := by
  rcases safe with ⟨l,mem,ok⟩|⟨u,um,v,vm,ne,a,b⟩
  · exact Or.inl ⟨_,List.mem_map_of_mem (f:=fun l : α×Bool=>(f l.1,l.2)) mem,(agree _).trans ok⟩
  · exact Or.inr ⟨_,List.mem_map_of_mem (f:=fun l : α×Bool=>(f l.1,l.2)) um,
      _,List.mem_map_of_mem (f:=fun l : α×Bool=>(f l.1,l.2)) vm,
      fun h=>ne (inj h),(agree _).trans a,(agree _).trans b⟩

private def number (u : Site n) : ℕ := (finProdFinEquiv u).val

def rawSnapshot (n : ℕ) (v : ℕ) : Option Bool :=
  if h:v<n*4 then snapshot (finProdFinEquiv.symm ⟨v,h⟩) else none

def rawSeed (v : ℕ) : Option Bool := if v=12 then some true else none

def source (r : ℕ) : CNF ℕ := (coded (rot (3*r+12)) (twisted (3*r+9))).relabel Fin.val

theorem parse (r : ℕ) : HistoryCNF.parse (matched (r+3) false)=some (source r) :=
  HistoryCNF.parse_serialize _

private theorem agrees (u : Site n) : rawSnapshot n (number u)=snapshot u := by
  unfold number rawSnapshot
  rw [dif_pos (finProdFinEquiv u).isLt]
  exact congrArg snapshot (finProdFinEquiv.symm_apply_apply u)

theorem stable (r : ℕ) : ∀c∈source r,Safe (rawSnapshot (3*r+12)) c := by
  intro c hit
  obtain ⟨d,dh,rfl⟩:=List.mem_map.mp hit
  obtain ⟨t,th,rfl⟩:=List.mem_map.mp dh
  have inj : Function.Injective (number (n:=3*r+12)):=Fin.val_injective.comp finProdFinEquiv.injective
  have law:=safe_map t number inj _ _ agrees (twisted_safe (3*r+9) (by omega) _ th)
  simpa only [CNF.Clause.relabel,List.map_map,Function.comp_def,number] using law

private theorem seed_ok (r : ℕ) : Refines rawSeed (rawSnapshot (3*r+12)) := by
  intro v b known
  by_cases eq:v=12
  · subst v
    have address : number (origin (3*r))=12:=rfl
    rw [←address,agrees]
    have value : snapshot (origin (3*r))=some true:=rfl
    rw [value]
    simpa only [rawSeed,if_pos rfl] using known
  · simp [rawSeed,eq] at known

theorem negative (r : ℕ) : ¬HistoryCNF.BinarySAT (matched (r+3) false) ∧
    (∀v b,Derived (source r) rawSeed v b → v∈[4,8,12,16,13,17,21,14,15]) ∧
    ¬∃c∈source r,∀l∈c,Derived (source r) rawSeed l.1 (!l.2) := by
  refine ⟨fun h=>Bool.noConfusion ((matched_iff _ false).mp h),?_,no_conflict _ _ _ (seed_ok r) (stable r)⟩
  intro v b proof
  have forced:=bounds_derivation _ _ _ (seed_ok r) (stable r) proof
  unfold rawSnapshot at forced
  split at forced
  · rename_i h
    let i : Fin ((3*r+12)*4):=⟨v,h⟩
    have nz : snapshot (finProdFinEquiv.symm i : Site (3*r+12))≠none := fun eq => by rw [eq] at forced; contradiction
    simpa only [Equiv.apply_symm_apply] using (support _).mp nz
  · contradiction

end PhysicalPnp.SharingCircle.Probe
