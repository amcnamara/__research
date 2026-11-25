import PhysicalPnp.RingTapeSourceWriter

/-! Explicit one-head bounds for the whole dense source stage. The quartic expression
counts compiled cursor instructions on the normalized word. The tape bound includes
both passes, origin returns, fresh displays, and writing the output delimiter. -/
namespace PhysicalPnp.RingTapeSource.Machine
open HistoryWriter.Stream RingTape MachineReduction

def ticks (L : ℕ) := 50*L^4+43*L^3+18*L^2+21*L+2

theorem instruction_bound (n : ℕ) : writer.clock.eval n=ticks n := by
  let compare := ((n+2)+((n+2)+4))+(2+n*22)
  let visit := ((n+4)+(((compare+3)+0)+1))+0+1
  let search := 1+(2+n*(visit+2))
  let mark := (n+4)+(((search+(search+3))+0)+1)
  let ranked := 2+n*(mark+2)
  change 2+n*((n+4)+(((3+(ranked+1))+((n+4)+4))+1)+2)=_
  dsimp [ranked,mark,search,visit,compare,ticks]
  ring

def headSteps (instructions : ℕ) := 1+2*(instructions+1)^2
def deadline (L : ℕ) := headSteps (3*L+12)+headSteps (ticks (L+11))

local instance : Fintype writer.Label := writer.finiteLabel

noncomputable def normalizer := compiler RingTapeSource.program (some (.scan .top))
noncomputable def normalDisplay := display RingTapeSource.program (some (.scan .top))
noncomputable def densePass := compiler writer.code writer.entry
noncomputable def denseDisplay := display writer.code writer.entry
noncomputable def sourceMachine := compose normalizer densePass normalDisplay
noncomputable def sourceDisplay := HistoryWriter.composedDisplay normalizer densePass normalDisplay denseDisplay

theorem writes_within (x : Word) : ∃ t≤deadline x.length,
    let c:=sourceMachine.run (sourceMachine.initial x []) t
    c.control=.halt true ∧ Fresh sourceMachine sourceDisplay (render (WiringSATTriples.source x).formula) c := by
  obtain ⟨a,ha,b,p,out⟩:=RingTapeSource.executes x
  obtain ⟨u,hu,d1,f1⟩:=halts RingTapeSource.program (some (.scan .top)) x b a p
  let y:=normalize x
  have f1' : Fresh normalizer normalDisplay y (normalizer.run (normalizer.initial x []) u) := by
    change Fresh normalizer normalDisplay (normalize x) _
    rw [←out]
    exact f1
  obtain ⟨s,hs,walk⟩:=writer.executes y (zero Reg)
  obtain ⟨v,hv,d2,f2⟩:=halts writer.code writer.entry y _ s walk
  have eq : (writer.run y (zero Reg)).out=render (WiringSATTriples.source x).formula :=
    (writer_output y).trans (packedBytes_eq x)
  obtain ⟨t,ht,h⟩:=HistoryWriter.comp_run normalizer densePass normalDisplay denseDisplay x y _
    u v true true d1 f1' d2 (eq ▸ f2)
  refine ⟨t,ht.trans (Nat.add_le_add ?_ ?_),h⟩
  · apply hu.trans
    rw [show 1+(a+1)*(2*a+2)=headSteps a by unfold headSteps;ring]
    unfold headSteps
    gcongr
  · apply hv.trans
    rw [show 1+(s+1)*(2*s+2)=headSteps s by unfold headSteps;ring]
    have bySize : y.length≤x.length+11 := le_trans (normalize_length x) (by omega)
    rw [instruction_bound] at hs
    have mono : ticks y.length≤ticks (x.length+11) := by unfold ticks;gcongr
    have bound:=hs.trans mono
    unfold headSteps
    gcongr

end PhysicalPnp.RingTapeSource.Machine

namespace PhysicalPnp.RingTapeSource

private theorem flat_limit (es : List Event) (keys : List ℕ) :
    (es.flatMap (Event.emit keys)).length≤es.length*(keys.length+2) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have one : (e.emit keys).length≤keys.length+2 := by
      cases e with
      | quiet | control => simp [Event.emit]
      | name v b =>
        have le:=List.idxOf_le_length (a:=v) (l:=keys)
        simp [Event.emit,unary];omega
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem packed_length (w : Word) : (packedBytes w).length≤(max 11 w.length)*(max 11 w.length+2) := by
  let x:=normalize w
  let es:=events BinarySATGrammar.State.top x
  have len : es.length=x.length := by simp [es,Machine.events_map]
  have keys : (es.filterMap Event.key).dedup.length≤es.length :=
    (List.dedup_sublist _).length_le.trans (List.length_filterMap_le _ _)
  apply (flat_limit es _).trans
  have lim : x.length≤max 11 w.length:=normalize_length w
  have k:=le_trans keys (len.le.trans lim)
  exact Nat.mul_le_mul (len.le.trans lim) (Nat.add_le_add_right k _)

end PhysicalPnp.RingTapeSource
