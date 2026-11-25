import PhysicalPnp.WiringCrossedReadout

/-! Exact positive-integer extension counts for all crossed programs with
a nonempty ring. Boundary bits distinguish the two products in the sum. -/
namespace PhysicalPnp.WiringCrossed

open SharingCircle WiringCurve

abbrev Paths (ps : Program k) (b : Bool) := (j : Fin k) → ↥(choices (ps j) b)

def glued (ps : Program k) (u : Σ b : Bool, Paths ps b) : Core (rot _) (wires ps) :=
  ⟨join (fun j=>(u.2 j).val),by
    apply (sections ps _).mpr
    intro j
    have parts (j) := (Finset.mem_filter.mp (u.2 j).property).2
    have localBits (j : Fin k) : sectionBits (join (fun i=>(u.2 i).val)) j=(u.2 j).val :=
      funext (join_pos _ j)
    simpa only [localBits,(parts (rot k j)).1] using (parts j).2⟩

private theorem glued_injective (ps : Program k) (nonempty : 0<k) : Function.Injective (glued ps) := by
  rintro ⟨b,x⟩ ⟨c,y⟩ eq
  have equal (j : Fin k) (s : Fin 12) : (x j).val s=(y j).val s := by
    simpa only [glued,join_pos] using congrArg (fun a : Core (rot _) (wires ps)=>a.val (pos j s)) eq
  let j0 : Fin k := ⟨0,nonempty⟩
  have left := (Finset.mem_filter.mp (x j0).property).2.1
  have right := (Finset.mem_filter.mp (y j0).property).2.1
  obtain rfl : b=c := left.symm.trans ((equal j0 0).trans right)
  congr 1
  funext j
  exact Subtype.ext (funext (equal j))

private theorem glued_surjective (ps : Program k) : Function.Surjective (glued ps) := by
  intro a
  have parts := (sections ps a.val).mp a.property
  obtain ⟨b,first⟩:=constant_boundary (fun j=>sectionBits a.val j 0) (fun j=>conserve _ _ _ (parts j))
  have choose (j : Fin k) : sectionBits a.val j∈choices (ps j) b :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,first j,by simpa [first] using parts j⟩
  refine ⟨⟨b,fun j=>⟨_,choose j⟩⟩,Subtype.ext (funext fun i=>?_)⟩
  obtain ⟨⟨j,s⟩,rfl⟩:=(addresses k).surjective i
  exact join_pos (sectionBits a.val) j s

theorem core_count (ps : Program k) (nonempty : 0<k) :
    Fintype.card (Core (rot _) (wires ps))= (∏j,count (ps j) false)+(∏j,count (ps j) true) := by
  rw [←Fintype.card_congr (Equiv.ofBijective _ ⟨glued_injective ps nonempty,glued_surjective ps⟩),
      Fintype.card_sigma,Fintype.sum_bool]
  simp [Paths,count,Fintype.card_pi,Nat.add_comm]

theorem model_count (ps : Program k) (nonempty : 0<k) :
    Fintype.card (Full (rot _) (wires ps))=((∏j,count (ps j) false)+(∏j,count (ps j) true))*2^(8*k) := by
  rw [full_count,core_count ps nonempty,show 12*k-12*k/3=8*k by omega]

end PhysicalPnp.WiringCrossed
