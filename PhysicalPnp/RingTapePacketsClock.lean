import PhysicalPnp.RingTapePacketsNative
/-! The exact source clock of the fixed finite printer gives an explicit
quartic single-head deadline on every itinerary spelling. -/
namespace PhysicalPnp.RingTapePackets.Native
open HistoryWriter HistoryWriter.Nested HistoryWriter.RecordCode
private theorem cost_text (w : Word) (L : ℕ) : (text (R:=Cursor) w).cost.eval L = w.length := by
  induction w with
  | nil=>simp [text,batch,Script.cost]
  | cons b w ih=>
    change ((1:Polynomial ℕ)+(text (R:=Cursor) w).cost).eval L=_
    simp [ih,Nat.add_comm]
private theorem cost_literal (l : Port×Bool) (L : ℕ) :
    (literal l).cost.eval L=6*L+8+(lanePrefix l.1.2 false).length := by
  have four : (lanePrefix l.1.2 true).length=4 := by
    obtain ⟨⟨k,i⟩,v⟩:=l
    fin_cases i <;> rfl
  simp only [literal,address,slice,Script.cost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_zero,Polynomial.eval_one,cost_text,List.length_cons,List.length_nil,four,
    Polynomial.eval_ofNat]
  omega

private theorem sum_linear (xs : List A) (f g : A→ℕ) (k : ℕ) :
    (xs.map (fun i=>k*f i+g i)).sum=k*(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil=>simp
  | cons a l ih=>simp only [List.map_cons,List.sum_cons,ih];ring

private theorem cost_batch (ps : List (Script Cursor)) (L : ℕ) :
    (batch ps).cost.eval L=(ps.map (fun p=>p.cost.eval L)).sum := by
  induction ps <;> simp_all [batch,Script.cost]

private def extra (l : Port×Bool) := (lanePrefix l.1.2 false).length

private theorem cost_row (c : Std.Sat.CNF.Clause Port) (L : ℕ) :
    (rowProgram c).cost.eval L=(6*L+8)*c.length+(2+(c.map extra).sum) := by
  have one : (c.map fun _=>1).sum=c.length := by induction c <;> simp_all [Nat.add_comm]
  have h:=sum_linear c (fun _=>1) extra (6*L+8)
  simp only [one,mul_one] at h
  simp only [rowProgram,cost_batch,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost_text,
    List.length_singleton,List.map_map,Function.comp_def,cost_literal,Nat.add_zero]
  change _+(_+_)=_
  rw [show (c.map (fun x=>6*L+8+(lanePrefix x.1.2 false).length)).sum=_ from h]
  omega

theorem station_cost (L : ℕ) : (table template).cost.eval L=162*L+300 := by
  have count : (template.map List.length).sum=27 := by decide
  let lut (l : Port×Bool) := (![0,2,4,4] : Fin 4 → ℕ) l.1.2
  have bits2 : Nat.bits 2=[false,true] := (Nat.bit0_bits 1 (by decide)).trans (by simp)
  have bits3 : Nat.bits 3=[true,true] := (Nat.bit1_bits 1).trans (by simp)
  have ex : extra=lut := by
    funext l
    obtain ⟨⟨k,i⟩,v⟩:=l
    fin_cases i <;> simp [extra,lanePrefix,tokens,bits2,bits3,lut]
  have offset : (template.map (fun c=>2+(c.map extra).sum)).sum=84 := by rw [ex];decide
  simp only [table,cost_batch,List.map_map,Function.comp_def,cost_row,sum_linear,count,offset]
  omega

theorem stream_cost (L : ℕ) : streamClock.eval L=(L+1)*(170*L+310) := by
  simp only [streamClock,roundClock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_ofNat,station_cost]
  ring

open HistoryWriter.Stream MachineReduction

noncomputable def machine := compiler (repeatCode round) (some .test)
noncomputable def displayBit := display (repeatCode round) (some .test)

def deadline (L : ℕ) := 1+2*((L+1)*(170*L+310)+1)^2

theorem writes_within (x : Word) :
    ∃ t ≤ deadline x.length,
      (machine.run (machine.initial x []) t).control=.halt true ∧
      Fresh machine displayBit (expand x) (machine.run (machine.initial x []) t) := by
  obtain ⟨t,ht,b,path,out⟩:=executes x
  rw [stream_cost] at ht
  obtain ⟨u,hu,halt,fresh⟩:=halts (repeatCode round) (some .test) x b t path
  refine ⟨u,hu.trans ?_,halt,out ▸ fresh⟩
  rw [show 1+(t+1)*(2*t+2)=1+2*(t+1)^2 by ring]
  unfold deadline
  gcongr

theorem itinerary_within (e p : SharingCircle.Order n) :
    let x:=itinerary e p
    ∃ t ≤ deadline x.length,
      (machine.run (machine.initial x []) t).control=.halt true ∧
      Fresh machine displayBit (SharingCircle.word e p) (machine.run (machine.initial x []) t) := by
  simpa only [expand_itinerary] using writes_within (itinerary e p)

end PhysicalPnp.RingTapePackets.Native
