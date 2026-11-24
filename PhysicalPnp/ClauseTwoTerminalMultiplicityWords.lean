import PhysicalPnp.ClauseTwoTerminalSharedBoundary

/-! A simultaneous four-pin boundary word and its successful switch tape
determine one another. On an emitted wiring the tape is uniquely its ordered
root settings followed by its ordered occurrence settings. -/
namespace PhysicalPnp.ClauseTwoTerminal.Multiplicity

open ClauseSyndrome (Choice Signal reading)
open Pins (Row Common mark localRead flux)
open private size_read from PhysicalPnp.ClauseTwoTerminalTicket

abbrev Words (P : Public) := {zs : List Row // Common P zs}
abbrev Tapes (cs : List (ClauseSyndrome.Cell r)) (t : Signal r) := {ks : List Choice // reading cs ks=some t}

def asRows (P : Public) (t : Tapes P.board P.target) : Words P :=
  ⟨t.val.map mark,Option.isSome_iff_exists.mpr ⟨_,(Pins.local_iff ..).mpr rfl⟩,
    by simpa only [Pins.flux_marked] using t.property⟩

noncomputable def rowsEquiv (P : Public) : Tapes P.board P.target ≃ Words P :=
  Equiv.ofBijective (asRows P) ⟨by
    intro u v same
    apply Subtype.ext
    have eq:=congrArg (fun s : Words P=>(localRead s.val).value) same
    change (localRead (u.val.map mark)).value=(localRead (v.val.map mark)).value at eq
    exact Option.some.inj (((Pins.local_iff ..).mpr (rfl:u.val.map mark=u.val.map mark)).symm.trans
      (eq.trans ((Pins.local_iff ..).mpr rfl))),by
    intro zs
    obtain ⟨ks,found,hit⟩:=Pins.lift P zs.val zs.property
    exact ⟨⟨ks,hit⟩,Subtype.ext ((Pins.local_iff ..).mp found).symm⟩⟩

abbrev Settings (v q : ℕ) := (Fin v→Choice) × (Fin q→Choice)

def tape (x : Settings v q) : List Choice := List.ofFn x.1 ++ List.ofFn x.2

theorem tape_read (W : Wiring v c q) (x : Settings v q) :
    reading (cells W (List.finRange q)) (tape x)=some (tally W (List.finRange q) x.1 x.2) := by
  simpa only [tape,List.ofFn_eq_map] using write W (List.finRange q) x.1 x.2

private theorem of_size (ks : List Choice) (length : ks.length=d) : ∃f : Fin d→Choice,List.ofFn f=ks := by
  subst d; exact ⟨ks.get,List.ofFn_get _⟩

private theorem tape_onto (ks : List Choice) (length : ks.length=v+q) : ∃x : Settings v q,tape x=ks := by
  obtain ⟨x,first⟩:=of_size (ks.take v) (d:=v) (by simp [length])
  obtain ⟨y,last⟩:=of_size (ks.drop v) (d:=q) (by simp [length])
  exact ⟨(x,y),by simp [tape,first,last]⟩

private theorem tape_injective : Function.Injective (tape (v:=v) (q:=q)) := by
  rintro ⟨x,y⟩ ⟨u,w⟩ e
  change List.ofFn x++List.ofFn y=List.ofFn u++List.ofFn w at e
  have f:=congrArg (List.take v) e
  have g:=congrArg (List.drop v) e
  rw [List.take_left' (List.length_ofFn (f:=x)),List.take_left' (List.length_ofFn (f:=u))] at f
  rw [List.drop_left' (List.length_ofFn (f:=x)),List.drop_left' (List.length_ofFn (f:=u))] at g
  exact Prod.ext (List.ofFn_injective f) (List.ofFn_injective g)

abbrev Physical (W : Wiring v c q) :=
  {x : Settings v q // tally W (List.finRange q) x.1 x.2=code q Finset.univ}

noncomputable def tapeEquiv (W : Wiring v c q) : Physical W ≃
    Tapes (cells W (List.finRange q)) (code q Finset.univ) :=
  Equiv.ofBijective (fun x=>⟨tape x.val,(tape_read W x.val).trans (congrArg some x.property)⟩) ⟨by
    intro x y e; exact Subtype.ext (tape_injective (congrArg Subtype.val e)),by
    intro ks
    have le:=size_read _ _ _ ks.property
    rw [slots,List.length_finRange] at le
    obtain ⟨x,e⟩:=tape_onto ks.val le
    have hit:=ks.property
    rw [←e,tape_read] at hit
    exact ⟨⟨x,Option.some.inj hit⟩,Subtype.ext e⟩⟩

noncomputable def wordEquiv (F : LocalReferenceSpin.Formula n) : Physical (wiring F) ≃ Words (publish F) :=
  (tapeEquiv (wiring F)).trans ((Equiv.subtypeEquivRight (fun ks=>show
    reading (panel F) ks=some (demand F) ↔ reading (publish F).board ks=some (publish F).target by
    rw [published_board,published_target])).trans (rowsEquiv _))

theorem word_rows (F : LocalReferenceSpin.Formula n) (s : Physical (wiring F)) :
    ((wordEquiv F) s).val=(tape s.val).map mark := rfl

end PhysicalPnp.ClauseTwoTerminal.Multiplicity
