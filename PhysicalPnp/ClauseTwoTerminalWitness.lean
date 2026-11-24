import PhysicalPnp.ClauseTwoTerminalFlow
import PhysicalPnp.ClauseMatchedPairsSyndromeWitness

/-! Keep the ordered physical switch tape. Its two sections recover the
original variable settings and the occurrence settings at their named sites. -/
namespace PhysicalPnp.ClauseTwoTerminal

open ClauseSyndrome (Signal Choice Cell reading outputs)
open ClauseMatchedPairs.Syndrome (combined labels)
open private reading_labels reading_map from PhysicalPnp.ClauseMatchedPairsSyndromeWitness
open scoped symmDiff

def choices (v : ℕ) (ks : List Choice) : Fin v→Choice := labels (List.finRange v) (ks.take v)

private theorem separate (cs ds : List (Cell r)) (ks : List Choice) (t : Signal r)
    (ok : reading (cs++ds) ks=some t) :
    ∃a b, reading cs (ks.take cs.length)=some a ∧ reading ds (ks.drop cs.length)=some b ∧ a ∆ b=t := by
  induction cs generalizing ks t with
  | nil => exact ⟨∅,t,rfl,ok,by simp⟩
  | cons c cs ih =>
    cases ks with
    | nil => simp [reading] at ok
    | cons j js =>
      obtain ⟨s,tail,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨a,b,left,right,rfl⟩ := ih js s tail
      exact ⟨c.read j ∆ a,b,by simp [reading,left],right,by simp [symmDiff_assoc]⟩

private theorem same_extras (W : Wiring v c q) (ids : List (Fin q)) (y z : Fin q→Choice)
    (eq : ∀ k∈ids, y k=z k) : extraTally W y ids=extraTally W z ids := by
  induction ids with
  | nil => rfl
  | cons k ks ih => simp [extraTally,eq k List.mem_cons_self,ih (fun i hi=>eq i (List.mem_cons_of_mem _ hi))]

private theorem read_extras (W : Wiring v c q) (ids : List (Fin q)) (ks : List Choice)
    (no : ids.Nodup) (s : Signal (Size v c q)) (ok : reading (occurrences W ids) ks=some s) :
    extraTally W (labels ids ks) ids=s := by
  induction ids generalizing ks s with
  | nil => cases ks <;> simp_all [occurrences,reading,extraTally]
  | cons k ids ih =>
    cases ks with
    | nil => simp [occurrences,reading] at ok
    | cons j js =>
      obtain ⟨a,rest,rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨fresh,nd⟩ := List.nodup_cons.mp no
      have old := ih js nd a rest
      have agree : extraTally W (labels (k::ids) (j::js)) ids=extraTally W (labels ids js) ids := by
        apply same_extras; intro i hi
        have ne : i≠k := fun e=>fresh (e ▸ hi)
        simp [labels,ne]
      rw [extraTally,agree,old]
      simp [labels]

theorem recover_tally (W : Wiring v c q) (ids : List (Fin q)) (nd : ids.Nodup) (ks : List Choice)
    (s : Signal (Size v c q)) (ok : reading (cells W ids) ks=some s) :
    tally W ids (choices v ks) (labels ids (ks.drop v))=s := by
  obtain ⟨a,b,left,right,rfl⟩ := separate _ _ ks s ok
  simp only [List.length_map,List.length_finRange] at left right
  exact congrArg₂ (· ∆ ·) (reading_labels (rootCell W ids) (List.finRange v) (ks.take v)
    (List.nodup_finRange _) a left) (read_extras W ids _ nd b right)

theorem write (W : Wiring v c q) (ids : List (Fin q)) (x : Fin v→Choice) (y : Fin q→Choice) :
    reading (cells W ids) ((List.finRange v).map x ++ ids.map y)=some (tally W ids x y) := by
  have tail : reading (occurrences W ids) (ids.map y)=some (extraTally W y ids) := by
    induction ids with
    | nil => rfl
    | cons k ids ih => simp [occurrences,reading,ih,extraTally]
  exact ClauseSyndrome.reading_append _ _ _ _ _ _ (reading_map _ _ _) tail

theorem attainable (W : Wiring v c q) (ids : List (Fin q)) (nd : ids.Nodup) (s : Signal (v+c)) :
    code q s∈outputs (cells W ids) ↔
      ∃x y, consistent W ids x y ∧ marks W x y ids=s := by
  constructor
  · intro h
    obtain ⟨ks,read⟩ := (ClauseSyndrome.reachable ..).mp h
    exact ⟨_,_,(tally_iff W ids nd _ _ s).mp (recover_tally W ids nd ks _ read)⟩
  · rintro ⟨x,y,valid,eq⟩
    exact (ClauseSyndrome.reachable ..).mpr ⟨_,by rw [write,(tally_iff W ids nd x y s).mpr ⟨valid,eq⟩]⟩

end PhysicalPnp.ClauseTwoTerminal
