import PhysicalPnp.AnchoredPhaseReaderSearch
import PhysicalPnp.AnchoredPhaseGrid

/-! With the shared switch fixed, one full polarity of grid edges survives.
All original singleton pins may be freely interspersed with those rows. -/
namespace PhysicalPnp.AnchoredPhaseReader
open Std.Sat (CNF)
open ClausePairBlindRestriction (restrict)
open AnchoredPhaseGrid (phase formula site)

/-- Each nonsingleton row carries its own constant polarity, including a
literal at the same shared variable. The reader searches for this variable. -/
def Gated (F : CNF α) (u : α) := ∀c∈F,c.length≠1 → ∃s,(u,s)∈c ∧ ∀l∈c,l.2=s

theorem gated_relabel (F : CNF α) (u : α) (f : α→β) (g : Gated F u) : Gated (F.relabel f) (f u) := by
  rintro c mem nonunit
  obtain ⟨d,inF,rfl⟩ := List.mem_map.mp mem
  obtain ⟨s,hit,uniform⟩ := g d inF (by simpa [CNF.Clause.relabel] using nonunit)
  refine ⟨s,List.mem_map.mpr ⟨(u,s),hit,rfl⟩,?_⟩
  rintro v mv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp mv
  exact uniform l hl

theorem gated_units (F : CNF α) (u : α) (ps : List (Lit α)) (g : Gated F u) :
    Gated (ps.map (fun l => [l]) ++ F) u := by
  intro c mem nu
  rcases List.mem_append.mp mem with first|orig
  · obtain ⟨l,_,rfl⟩ := List.mem_map.mp first
    exact (nu rfl).elim
  · exact g c orig nu

theorem gated_branch [DecidableEq α] (F : CNF α) (u : α) (b : Bool) (g : Gated F u) :
    Monochrome (restrict F u b) (!b) := by
  intro c mem nonunit l inC
  obtain ⟨d,old,picked⟩ := List.mem_filterMap.mp mem
  unfold ClausePairBlindRestriction.row at picked
  split at picked
  · contradiction
  next miss =>
    obtain rfl := Option.some.inj picked
    obtain ⟨original,free⟩ := List.mem_filter.mp inC
    by_cases one : d.length=1
    · obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp one
      obtain rfl := List.mem_singleton.mp original
      have different : l.1≠u := of_decide_eq_true free
      exact (nonunit (by simp [different])).elim
    · obtain ⟨s,switch,all⟩ := g d old one
      have diff : s≠b := fun eq => miss (eq ▸ switch)
      have eq : s= !b := by cases s <;> cases b <;> simp_all
      exact (all l original).trans eq

theorem gated_known [DecidableEq α] (F : CNF α) (u : α) (g : Gated F u) : (solve F).known=true := by
  by_cases hit : u∈keys F
  · exact complete_at F u hit fun b => mono_unate _ (!b) (gated_branch F u b g)
  · apply complete_basic F
    apply mono_unate F false
    intro c hc nu l hl
    obtain ⟨s,inside,_⟩ := g c hc nu
    exact (hit (List.mem_map.mpr ⟨(u,s),List.mem_flatten.mpr ⟨c,hc,inside⟩,rfl⟩)).elim

theorem raw_gated (w : Word) (F : CNF ℕ) (u : ℕ) (parsed : HistoryCNF.parse w=some F) (g : Gated F u) :
    read w=some (HistoryCNF.binarySATLanguage w) := by
  have known := gated_known F u g
  have bit := fun b (h : read w=some b) => (read_sound w b h).symm
  cases e : solve F with
  | unknown => simp [e,Result.known] at known
  | yes xs =>
    have h : read w=some true := by simp [read,raw,parsed,e,Result.bit]
    have sat : HistoryCNF.BinarySAT w := (bit true h).mp rfl
    rwa [(HistoryCNF.binarySATLanguage_correct _).mpr sat]
  | no =>
    have h : read w=some false := by simp [read,raw,parsed,e,Result.bit]
    have no : ¬HistoryCNF.BinarySAT w := fun sat => Bool.noConfusion ((bit false h).mpr sat)
    have notOn : HistoryCNF.binarySATLanguage w=false := Bool.eq_false_iff.mpr fun yes => no ((HistoryCNF.binarySATLanguage_correct w).mp yes)
    rwa [notOn]

theorem grid_gated (m : ℕ) : Gated (formula m) (phase m) := by
  intro c mem _
  obtain ⟨e,_,either⟩ := List.mem_flatMap.mp mem
  have rows (b : Bool) : ∃s,(phase m,s)∈AnchoredPhaseGrid.row e b ∧ ∀l∈AnchoredPhaseGrid.row e b,l.2=s := by
    refine ⟨b,by simp [AnchoredPhaseGrid.row],?_⟩
    intro l hl
    simp only [AnchoredPhaseGrid.row,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl|rfl <;> rfl
  rcases List.mem_cons.mp either with rfl | h
  · exact rows true
  · obtain rfl := List.mem_singleton.mp h; exact rows false

theorem grid_pinned (m : ℕ) (ps : List (Lit (AnchoredPhaseGrid.Var m))) (f : AnchoredPhaseGrid.Var m→ℕ)
    (w : Word) (input : HistoryCNF.parse w=some (CNF.relabel f (ps.map (fun l => [l]) ++ formula m))) :
    read w=some (HistoryCNF.binarySATLanguage w) :=
  raw_gated w _ (f (phase m)) input (gated_relabel _ _ f (gated_units _ _ ps (grid_gated m)))

theorem grid_file (m : ℕ) : read (AnchoredPhaseGrid.file m)=some true := by
  have exact := grid_pinned m [] Fin.val _ (HistoryCNF.parse_serialize _)
  have accepted : HistoryCNF.BinarySAT (AnchoredPhaseGrid.file m) := by
    apply (HistoryCNF.serialize_sat_iff _).mpr
    refine ⟨AnchoredPhaseGrid.assignment false (fun _ => true),(AnchoredPhaseGrid.eval_iff ..).mpr ?_⟩
    intro p q _ joined
    simp at joined
  change read (AnchoredPhaseGrid.file m)=some (HistoryCNF.binarySATLanguage (AnchoredPhaseGrid.file m)) at exact
  rw [(HistoryCNF.binarySATLanguage_correct _).mpr accepted] at exact
  exact exact

end PhysicalPnp.AnchoredPhaseReader
