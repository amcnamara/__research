import PhysicalPnp.ClauseTwoTerminalMultiplicity

/-! A particular original variable can be read directly on the first pin
of its named root row. Pinning these visible bits to a prescribed assignment
retains exactly the multiplicity obtained from its true literal occurrences. -/
namespace PhysicalPnp.ClauseTwoTerminal.Multiplicity

open LocalReferenceSpin (Formula)
open Pins (Row)

def rootBit (zs : List Row) (i : ℕ) : Bool := (zs[i]?.map Row.first).getD false

def rootData (F : Formula n) (zs : Words (publish F)) (i : Fin n) := rootBit zs.val i.succ.val

abbrev RootFiber (F : Formula n) (a : Fin n→Bool) := {z : Words (publish F) // rootData F z=a}

theorem read_roots (F : Formula n) (a : Fin (n+1)→Bool) (p : Selections (wiring F) a) (i : Fin (n+1)) :
    rootBit ((commonEquiv F) ⟨a,p⟩).val i.val=a i := by
  change rootBit ((wordEquiv F) (physical (wiring F) a p)).val i.val=_
  rw [word_rows]
  change (((List.ofFn (side ∘ a)++List.ofFn (program (wiring F) a p)).map Pins.mark)[i.val]?.map Row.first).getD false=_
  rw [List.getElem?_map,List.getElem?_append_left (by simp),List.getElem?_ofFn,dif_pos i.isLt]
  cases h : a i <;> simp [h,side,Pins.mark]

/-- The two choices of the dummy remain distinguishable for every fixed
original data word. The set of allowed occurrence selections ignores it. -/
noncomputable def rootEquiv (F : Formula n) (a : Fin n→Bool) :
    (Bool × Selections (wiring F) (Fin.cons false a)) ≃ RootFiber F a := by
  let W:=wiring F
  let make (x : Bool × Selections W (Fin.cons false a)) : RootFiber F a :=
    ⟨commonEquiv F ⟨Fin.cons x.1 a,x.2⟩,funext fun i=>read_roots F (Fin.cons x.1 a) x.2 i.succ⟩
  apply Equiv.ofBijective make
  constructor
  · rintro ⟨b,p⟩ ⟨d,q⟩ hit
    have signal:=(commonEquiv F).injective (congrArg Subtype.val hit)
    have same : b=d := congrArg (fun w : Σu,Selections W u=>w.1 0) signal
    subst d
    exact Prod.ext rfl (eq_of_heq (Sigma.mk.inj signal).2)
  · rintro ⟨zs,dec⟩
    obtain ⟨⟨f,p⟩,rfl⟩:=(commonEquiv F).surjective zs
    have tail (i : Fin n) : f i.succ=a i := (read_roots F f p i.succ).symm.trans (congrFun dec i)
    have split : ∃d : Bool,Fin.cons d a=f := ⟨f 0,funext (Fin.cases rfl (fun i=>(tail i).symm))⟩
    obtain ⟨b,rfl⟩:=split
    exact ⟨(b,p),Subtype.ext rfl⟩

theorem root_count (F : Formula n) (a : Fin n→Bool) : Nat.card (RootFiber F a)=
    2*(if F.eval a then 2^(F.flatten.countP (fun l=>a l.1 == l.2)-F.length) else 0) := by
  rw [←Nat.card_congr (rootEquiv F a),Nat.card_prod,fixed]
  simp

end PhysicalPnp.ClauseTwoTerminal.Multiplicity
