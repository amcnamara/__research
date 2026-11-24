import PhysicalPnp.OracleCertificateEnumerationProgram
import PhysicalPnp.FixedSearchPrefixEncoding

/-! A finite register controller for recovering a full SAT mask from one fixed
ordinary prefix decider. Its six stacks are physically compiled by the
single-head stack machine. Only the two zipper stacks are visible to the
embedded decider, so its writes cannot destroy the file or a preceding choice. -/
namespace PhysicalPnp.FixedSearchNative

open OracleCertificateEnumeration hiding Mode graph Runs after
open OracleCertificateEnumeration.Parallel

inductive Mode (q a : ℕ) where
  | load | loadBack | choose | file | fileBack | trialMark | prefixBits | marker | restore
  | simulate (state : Fin (q+1)) | west (next : Control q) (saved : Symbol a)
  | clean (answer : Bool)
  deriving DecidableEq, Fintype

def resume (p : Control q) : Mode q a ⊕ Bool :=
  match p with | .live i => .inl (.simulate i) | .halt b => .inl (.clean b)

def graph (D : Machine) : Graph Reg (Symbol D.workSymbols) (Mode D.extraStates D.workSymbols)
  | .load,o => match o .raw with
    | some a => (.inl .load,edits (a:=pop) (b:=push (bit false)) (d:=push a))
    | none => (.inl .loadBack,edits)
  | .loadBack,o => match o .temp with
    | some a => (.inl .loadBack,edits (a:=push a) (d:=pop))
    | none => (.inl .choose,edits)
  | .choose,o => match o .unary with
    | none => (.inr true,edits (c:=push delim))
    | some _ => (.inl .file,edits (b:=pop) (f:=push delim))
  | .file,o => match o .raw with
    | some a => (.inl .file,edits (a:=pop) (d:=push a) (f:=push a))
    | none => (.inl .fileBack,edits (f:=push (bit false)))
  | .fileBack,o => match o .temp with
    | some a => (.inl .fileBack,edits (a:=push a) (d:=pop))
    | none => (.inl .trialMark,edits (f:=push (bit false)))
  | .trialMark,_ => (.inl .prefixBits,edits (f:=push (bit true)))
  | .prefixBits,o => match o .count with
    | some a => (.inl .marker,edits (c:=pop) (d:=push a) (f:=push a))
    | none => (.inl .restore,edits)
  | .marker,_ => (.inl .prefixBits,edits (f:=push (bit true)))
  | .restore,o => match o .temp with
    | some a => (.inl .restore,edits (c:=push a) (d:=pop))
    | none => (.inl (.simulate 0),edits)
  | .simulate i,o =>
    let op := D.transition i ((o .right).getD blank)
    match op.move with
    | .stay => (resume op.control,edits (f:=put op.write))
    | .right => (resume op.control,edits (e:=push op.write) (f:=pop))
    | .left => (.inl (.west op.control ((o .left).getD blank)),edits (e:=pop) (f:=put op.write))
  | .west p a,_ => (resume p,edits (f:=push a))
  | .clean v,o => if (o .left).isNone && (o .right).isNone then
      (.inl .choose,edits (c:=push (bit (!v))))
    else (.inl (.clean v),edits (e:=pop) (f:=pop))

def Runs (D : Machine) (q : Mode D.extraStates D.workSymbols ⊕ Bool) (a : Stack.Bank Reg (Symbol D.workSymbols))
    (budget : ℕ) (k : Mode D.extraStates D.workSymbols ⊕ Bool) (b : Stack.Bank Reg (Symbol D.workSymbols)) :=
  ∃t≤budget,Path (graph D) q a t k b

theorem Runs.zero (D : Machine) (q a) : Runs D q a 0 q a := ⟨0,by omega,.nil _ _⟩

theorem Runs.one (D : Machine) (q a k b) (step : next (graph D) q a=(k,b)) :
    Runs D (.inl q) a 1 k b := by
  refine ⟨1,le_rfl,.step ?_⟩
  rw [step]
  exact .nil _ _

theorem Runs.join {D : Machine} {q k j a b c t u} (first : Runs D q a t k b) (rest : Runs D k b u j c) :
    Runs D q a (t+u) j c := by
  obtain ⟨s,hs,one⟩ := first
  obtain ⟨r,hr,two⟩ := rest
  exact ⟨s+r,Nat.add_le_add hs hr,one.join two⟩

theorem Runs.mono {D : Machine} {q a t k b u} (h : Runs D q a t k b) (budget : t≤u) : Runs D q a u k b :=
  let ⟨s,hs,run⟩ := h
  ⟨s,hs.trans budget,run⟩

macro "prefix_tick" : tactic =>
  `(tactic | (apply Runs.one; simp [next,graph,bank,edits,bit,List.replicate_succ]))

private theorem load (D : Machine) (raw tmp : Word) (n : ℕ) :
    Runs D (.inl .load) (bank raw n [] tmp [] []) (raw.length+1)
      (.inl .loadBack) (bank [] (n+raw.length) [] (raw.reverse++tmp) [] []) := by
  induction raw generalizing tmp n with
  | nil => simp; prefix_tick
  | cons a raw ih =>
    have one : Runs D (.inl .load) (bank (a::raw) n [] tmp [] []) 1
        (.inl .load) (bank raw (n+1) [] (a::tmp) [] []) := by prefix_tick
    simpa [List.append_assoc,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using one.join (ih (a::tmp) (n+1))

private theorem loadBack (D : Machine) (raw tmp : Word) (n : ℕ) :
    Runs D (.inl .loadBack) (bank raw n [] tmp [] []) (tmp.length+1)
      (.inl .choose) (bank (tmp.reverse++raw) n [] [] [] []) := by
  induction tmp generalizing raw with
  | nil => simp; prefix_tick
  | cons a tmp ih =>
    have one : Runs D (.inl .loadBack) (bank raw n [] (a::tmp) [] []) 1
        (.inl .loadBack) (bank (a::raw) n [] tmp [] []) := by prefix_tick
    simpa [List.append_assoc,Nat.add_comm,Nat.add_assoc] using one.join (ih (a::raw))

/-- Count physical input bits into a unary remaining-work register while restoring the file. -/
theorem enter (D : Machine) (x : Word) :
    Runs D (.inl .load) (Stack.load Reg.raw bit x) (2*x.length+2)
      (.inl .choose) (bank x.reverse x.length [] [] [] []) := by
  have ini : Stack.load Reg.raw (bit (a:=D.workSymbols)) x = bank x.reverse 0 [] [] [] [] := by
    funext r; cases r <;> simp [Stack.load,bank,row]
  rw [ini]
  have one := load D x.reverse [] 0
  have two := loadBack D [] x x.length
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil,Nat.zero_add] at one two
  exact (one.join two).mono (by omega)

end PhysicalPnp.FixedSearchNative
