import PhysicalPnp.WiringTripleRouting

/-! Executable witness transport in both directions. The examples cover an
empty input, a forced repeated port, and an inconsistent triple. -/
namespace PhysicalPnp.WiringTripleRouting
open SharingCircle (Triple)

def encodeModel (F : List (Triple V)) (a : V→Bool) : Fin (30*F.length)→Bool :=
  extend F a ∘ (number F.length).symm

def decodeModel [DecidableEq V] (F : List (Triple V)) (x : Fin (30*F.length)→Bool) : V→Bool :=
  project F (x ∘ number F.length)

theorem encodeModel_ok [DecidableEq V] (F : List (Triple V)) (a : V→Bool)
    (model : ∀t∈F,t.Holds a) : SharingCircle.Reduced (rail F) (copy F) (encodeModel F a) := by
  simp only [rail,copy,compile_eq,reduced_iff,encodeModel]
  simpa [Function.comp_def] using extend_good F a model

theorem decodeModel_ok [DecidableEq V] (F : List (Triple V)) (x : Fin (30*F.length)→Bool)
    (model : SharingCircle.Reduced (rail F) (copy F) x) : ∀t∈F,t.Holds (decodeModel F x) := by
  apply project_good
  simpa only [rail,copy,compile_eq,reduced_iff] using model

theorem roundtrip_occurrence [DecidableEq V] (F : List (Triple V)) (a : V→Bool)
    (model : ∀t∈F,t.Holds a) (o : Occ F.length) :
    decodeModel F (encodeModel F a) (name F o)=a (name F o) := by
  simpa [decodeModel,encodeModel,Function.comp_def,extend,anchor] using
    project_on F (extend F a) (extend_good F a model) o

theorem empty [DecidableEq V] : HistoryCNF.BinarySAT (word ([] : List (Triple V))) :=
  (word_iff _).mpr ⟨fun _=>false,by simp⟩

theorem all_equal [DecidableEq V] (u : V) : ¬HistoryCNF.BinarySAT (word [⟨u,u,u⟩]) := by
  rw [word_iff]
  rintro ⟨a,h⟩
  have row := h ⟨u,u,u⟩ (by simp)
  cases e:a u <;> simp [Triple.Holds,e] at row

theorem two_equal [DecidableEq V] (u v : V) (sep : u≠v) : HistoryCNF.BinarySAT (word [⟨u,u,v⟩]) := by
  refine (word_iff _).mpr ⟨fun w=>decide (w=v),?_⟩
  simpa only [List.mem_singleton,forall_eq] using (show
    (Triple.mk u u v).Holds (fun w=>decide (w=v)) by simp [Triple.Holds,sep])

end PhysicalPnp.WiringTripleRouting
