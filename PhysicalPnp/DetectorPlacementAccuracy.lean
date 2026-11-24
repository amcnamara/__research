import PhysicalPnp.DetectorPlacementPhysical

/-! Exact optimization over both the installed sites and their joint quantum
effect. A budgeted layout trading the compulsory anchor for the beacon loses
exactly one pulse on every file. Hence the known inverse-size gap is sharp
on every negative input, even when it contains an empty clause or no names. -/
namespace PhysicalPnp.DetectorPlacement

open Std.Sat DetectorPlacementMeasurement

def spare (x : Fin n→Bool) : Pattern n :=
  insert beacon (Finset.univ.image (fun i => signal (i,x i)))

theorem spare_size (x : Fin n→Bool) : (spare x).card=n+1 := by
  have inj : Function.Injective (fun i : Fin n => (Sum.inl (i,x i) : Site n)) :=
    fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).1
  simp [spare,signal,beacon,Finset.card_image_of_injective _ inj]

theorem spare_misses (F : CNF (Fin n)) (x : Fin n→Bool) : missed (padded F) (spare x)=1 := by
  let rest := ((List.finRange n).map pair ++ F.map row) ++
    List.replicate (2^seedBits F-(patterns F).length) filler
  have eq : padded F = {anchor} :: rest := by simp [rest,padded,patterns,List.append_assoc]
  have light : beacon ∈ spare x := Finset.mem_insert_self ..
  have good : missed rest (spare x)=0 := by
    apply (missed_zero_iff ..).mpr
    intro p hp
    have alt : ((∃i,pair i=p) ∨ (∃c∈F,row c=p)) ∨ p=filler := by
      rcases List.mem_append.mp hp with old|extra
      · exact Or.inl (by simpa only [List.mem_append,List.mem_map,List.mem_finRange,true_and] using old)
      · exact Or.inr (List.mem_replicate.mp extra).2
    rcases alt with (⟨i,rfl⟩|⟨c,_,rfl⟩)|rfl
    · refine ⟨signal (i,x i),Finset.mem_inter.mpr ⟨?_,?_⟩⟩
      · cases h : x i <;> simp [pair]
      · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    · exact ⟨beacon,Finset.mem_inter.mpr ⟨Finset.mem_insert_self ..,light⟩⟩
    · exact ⟨beacon,Finset.mem_inter.mpr ⟨by simp [filler],light⟩⟩
  have dark : Disjoint ({anchor} : Pattern n) (spare x) := by simp [spare,anchor,signal,beacon]
  have one : missed ({anchor} :: rest) (spare x)=missed rest (spare x)+1 := by simp [missed,dark]
  rw [eq,one,good]

def available (F : CNF (Fin n)) : Set ℝ :=
  {g | ∃ S : Pattern n, S.card≤n+1 ∧ ∃ E,gap (padded F) S E=g}

noncomputable def best (F : CNF (Fin n)) : ℝ :=
  if ∃ x,F.eval x=true then 1 else 1-1/((padded F).length : ℝ)

theorem optimal (F : CNF (Fin n)) : IsGreatest (available F) (best F) := by
  by_cases yes : ∃ x,F.eval x=true
  · rw [best,if_pos yes]
    obtain ⟨S,cap,E,off,on_⟩ := (perfect_iff_sat F).mpr yes
    refine ⟨⟨S,cap,E,by simp [gap,off,on_]⟩,?_⟩
    rintro g ⟨T,_,D,rfl⟩
    exact (gap_le _ _ (padded_ne_nil F) D).trans (sub_le_self _ (by positivity))
  · rw [best,if_neg yes]
    let x := fun _ : Fin n => false
    refine ⟨⟨spare x,(spare_size x).le,anyLit _,?_⟩,?_⟩
    · simp [optimal_gap _ _ (padded_ne_nil F),spare_misses]
    · rintro g ⟨S,cap,E,rfl⟩
      exact no_margin F yes S cap E

theorem estimate_decides (F : CNF (Fin n)) (z : ℝ)
    (accurate : |z-best F| < 1/(2*((padded F).length : ℝ))) :
    (1-1/(2*((padded F).length : ℝ)) < z) ↔ ∃ x,F.eval x=true := by
  have M : (0:ℝ)<(padded F).length := by exact_mod_cast List.length_pos_iff.mpr (padded_ne_nil F)
  have twice : 2*(1/(2*((padded F).length : ℝ))) = 1/((padded F).length : ℝ) := by field_simp
  by_cases yes : ∃ x,F.eval x=true
  · simp only [best,if_pos yes,abs_lt] at accurate
    exact ⟨fun _=>yes,fun _=>by linarith⟩
  · simp only [best,if_neg yes,abs_lt] at accurate
    exact ⟨fun h=>False.elim (by linarith),fun h=>(yes h).elim⟩

@[simp] theorem recover_layout (x : Fin n→Bool) : value (layout x)=x := by
  funext i
  cases h : x i <;> simp [value,h]

/-- Every perfect, budgeted layout specifies one original witness and every
witness specifies one such layout. Measurements are existentially quantified. -/
theorem layout_count (F : CNF (Fin n)) :
    (Finset.univ.filter (fun S : Pattern n=>passes F S)).card=(ClauseFrontierForest.models F).card := by
  have image : (ClauseFrontierForest.models F).image layout =
      Finset.univ.filter (fun S : Pattern n=>passes F S) := by
    ext S
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,passes_iff]
    constructor
    · rintro ⟨x,present,rfl⟩
      exact ⟨(layout_size x).le,(layout_iff F x).mpr (Finset.mem_filter.mp present).2⟩
    · rintro ⟨cap,hit⟩
      obtain ⟨eq,yes⟩ := rigid F S cap hit
      exact ⟨value S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩,eq⟩
  have inj : Function.Injective (layout (n:=n)) := fun _ _ eq => by simpa using congrArg value eq
  rw [←image,Finset.card_image_of_injective _ inj]

end PhysicalPnp.DetectorPlacement
