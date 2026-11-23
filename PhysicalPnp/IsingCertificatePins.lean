import PhysicalPnp.IsingPinnedFeasibility

/-! Presence and data tracks of a bounded verifier witness occupy numbered
formula variables. A partial query leaves every history coordinate free. -/
namespace PhysicalPnp.IsingCertificatePins

open IsingPinnedFeasibility (Feasible Matches read Improves)
open ParsimoniousCNF (verifierCNF verifierModelsEquiv)

abbrev Track (w : ℕ) := Bool × Fin w
abbrev Vars (V : Machine) (w t : ℕ) := HistoryCNF.variableCount (HistoryCNF.siteCount V) w (t+t+1)

def coordinate (V : Machine) (w t : ℕ) (q : Track w) : Fin (Vars V w t) :=
  HistoryCNF.numbering _ _ _ (if q.1 then HistoryCNF.dataBit q.2 else HistoryCNF.present q.2)

def record (c : Thermal.Certificate w) (q : Track w) :=
  if q.1 then if h : q.2.val<c.1.val then c.2 ⟨q.2.val,h⟩ else false
  else decide (q.2.val<c.1.val)

def pins (V : Machine) (w t : ℕ) (p : Track w→Option Bool) (i : Fin (Vars V w t)) : Option Bool :=
  match (HistoryCNF.numbering (HistoryCNF.siteCount V) w (t+t+1)).symm i with
  | .inl k => p (false,k)
  | .inr (.inl k) => p (true,k)
  | .inr (.inr _) => none

theorem coordinate_injective (V : Machine) (w t : ℕ) : Function.Injective (coordinate V w t) := by
  rintro ⟨f,i⟩ ⟨g,j⟩ same
  have eq := (HistoryCNF.numbering (HistoryCNF.siteCount V) w (t+t+1)).injective same
  cases f <;> cases g <;> simp_all [HistoryCNF.present,HistoryCNF.dataBit]

theorem track_count (w : ℕ) : Fintype.card (Track w)=2*w := by simp [Track]

theorem at_coordinate (V : Machine) (w t : ℕ) (p : Track w→Option Bool) (q : Track w) :
    pins V w t p (coordinate V w t q)=p q := by
  rcases q with ⟨f,i⟩
  cases f <;> simp [pins,coordinate,HistoryCNF.dataBit,HistoryCNF.present]

theorem pins_iff (V : Machine) (w t : ℕ) (p : Track w→Option Bool) (a : Fin (Vars V w t)→Bool) :
    Matches (pins V w t p) a ↔ ∀q b,p q=some b → a (coordinate V w t q)=b := by
  constructor
  · exact fun h q b val => h _ b (by rw [at_coordinate,val])
  · intro h i b hit
    let keys := HistoryCNF.numbering (HistoryCNF.siteCount V) w (t+t+1)
    obtain ⟨key,rfl⟩ := keys.surjective i
    change (match keys.symm (keys key) with
      | .inl j => p (false,j)
      | .inr (.inl j) => p (true,j)
      | .inr (.inr _) => none)=some b at hit
    rw [keys.symm_apply_apply] at hit
    rcases key with j|j|g
    · exact h (false,j) b hit
    · exact h (true,j) b hit
    · contradiction

theorem model_bit (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (c : Thermal.AcceptingCertificates V x w t) (q : Track w) :
    ((verifierModelsEquiv V x w t total).symm c).val (coordinate V w t q)=record c.val q := by
  let keys := HistoryCNF.numbering (HistoryCNF.siteCount V) w (t+t+1)
  change ParsimoniousCNF.assignment V.device (HistoryCNF.siteIndex V) x (t+t+1) c.val
    (keys.symm (keys (if q.1 then HistoryCNF.dataBit q.2 else HistoryCNF.present q.2)))=_
  rw [keys.symm_apply_apply]
  rcases q with ⟨f,i⟩
  cases f <;> rfl

theorem numbered_record (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (a : ParsimoniousCNF.Models (verifierCNF V x w t)) (q : Track w) :
    a.val (coordinate V w t q)=record ((verifierModelsEquiv V x w t total) a).val q := by
  have eq := model_bit V x w t total ((verifierModelsEquiv V x w t total) a) q
  simpa only [Equiv.symm_apply_apply] using eq

theorem read_record (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (s : IsingTwoTrackVerifier.State (verifierCNF V x w t)) (better : Improves _ s) (q : Track w) :
    read (verifierCNF V x w t) s (coordinate V w t q)=
      record (IsingImprovement.certificateOfImprovement V x w t total s better).val q := by
  rw [IsingPinnedFeasibility.read_model _ s better]
  exact numbered_record V x w t total _ q

theorem feasible_iff (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (p : Track w→Option Bool) : Feasible (verifierCNF V x w t) (pins V w t p) ↔
      ∃ c : Thermal.AcceptingCertificates V x w t,∀q b,p q=some b → record c.val q=b := by
  rw [IsingPinnedFeasibility.feasible_iff]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨verifierModelsEquiv V x w t total a,fun q b val => ?_⟩
    rw [← numbered_record]
    exact (pins_iff V w t p a.val).mp h q b val
  · rintro ⟨c,h⟩
    refine ⟨(verifierModelsEquiv V x w t total).symm c,(pins_iff V w t p _).mpr (fun q b val => ?_)⟩
    rw [model_bit]
    exact h q b val

end PhysicalPnp.IsingCertificatePins
