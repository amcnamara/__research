import PhysicalPnp.HistoryWriterStreamCompiler
import PhysicalPnp.HistoryBoundaryNative
import Mathlib.Tactic

/-! A native writer for a programmed binary affine map. One cursor reads
the raw public word; the writer resets it before the next output row.
Each row coefficient and offset is fixed in finite control. -/
namespace PhysicalPnp.VerifierMaskParityWriter

open HistoryWriter.Stream

def bit : Mark→Bool | .bit b=>b | _=>false
def bitAt (x : Word) (i : ℕ) := bit (layout x [] i)

theorem bitAt_fin (x : Word) (i : Fin x.length) : bitAt x i=x[i.val] := by
  rw [bitAt,HistoryBoundaryNative.input_mark x [] i]
  rfl

def parity (bits : Word) : Bool := bits.foldr Bool.xor false

def arguments (x : Word) (r : Fin L→Bool) : Word :=
  List.ofFn (fun j : Fin L=>r j && bitAt x j)

def value (matrix : Fin m→Fin L→Bool) (offset : Fin m→Bool) (x : Word) : Word :=
  List.ofFn (fun i=>offset i ^^ parity (arguments x (matrix i)))

inductive Phase (L m : ℕ)
  | scan (i : Fin m) (j : Fin (L+1)) (acc : Bool)
  | emit (i : Fin m) (out : Bool)
  deriving Fintype

def first (L : ℕ) (offset : Fin m→Bool) (i : ℕ) : Option (Phase L m) :=
  if h : i<m then some (.scan ⟨i,h⟩ 0 (offset ⟨i,h⟩)) else none

def graph (matrix : Fin m→Fin L→Bool) (offset : Fin m→Bool) : Graph Unit (Phase L m)
  | .scan i j a=>if h : j.val<L then .point () (fun v=>.bump
      (some (.scan i ⟨j.val+1,by omega⟩ (a ^^ (matrix i ⟨j.val,h⟩ && bit v.raw)))))
    else .point () (fun _=>.reset (some (.emit i a)))
  | .emit i out=>.emit out (first L offset (i.val+1))

private def bank (i : ℕ) (w : Word) : Bank Unit := ⟨fun _=>i,w⟩

private theorem set_bank (i k : ℕ) (w : Word) : set (bank i w) () k=bank k w := by
  unfold HistoryWriter.Stream.set bank
  congr

private theorem one {R Q : Type} [DecidableEq R] {G : Graph R Q} {x : Word} {q : Q}
    {b c : Bank R} {p : Option Q} (h : next x b (G q)=(p,c)) : Path G x (some q) b 1 p c := by
  apply Path.step
  rw [h]
  exact .nil _ _

private theorem scan (matrix : Fin m→Fin L→Bool) (offset : Fin m→Bool) (x : Word) (i : Fin m)
    (j : Fin (L+1)) (a : Bool) (out : Word) :
    Path (graph matrix offset) x (some (.scan i j a)) (bank j.val out)
      (L-j.val+1) (some (.emit i (a ^^ parity ((arguments x (matrix i)).drop j.val)))) (bank 0 out) := by
  generalize hk : L-j.val=k
  induction k generalizing j a with
  | zero=>
    have eq : j.val=L := by have:=j.isLt; omega
    have end_ : (arguments x (matrix i)).drop j.val=[] :=
      List.drop_eq_nil_of_le (by simp [arguments,eq])
    rw [end_]
    simp only [parity,List.foldr_nil,Bool.xor_false]
    exact one (by simp [graph,show ¬j.val<L by omega,next,set_bank])
  | succ k ih=>
    have h : j.val<L := by omega
    let jj : Fin (L+1):=⟨j.val+1,by omega⟩
    let v:=matrix i ⟨j.val,h⟩ && bitAt x j.val
    have step : Path (graph matrix offset) x (some (.scan i j a)) (bank j.val out) 1
        (some (.scan i jj (a ^^ v))) (bank jj.val out) :=
      one (by simp [graph,h,next,view,bank,bitAt,v,jj,HistoryWriter.Stream.set]; rfl)
    have tail:=ih jj (a ^^ v) (by dsimp [jj]; omega)
    have split : (arguments x (matrix i)).drop j.val=
        v::(arguments x (matrix i)).drop jj.val := by
      rw [List.drop_eq_getElem_cons (show j.val<(arguments x (matrix i)).length by simpa [arguments] using h)]
      simp [arguments,v,jj]
    rw [split]
    simpa [parity,Bool.xor_assoc,Nat.add_comm 1] using step.append tail

private theorem rows (matrix : Fin m→Fin L→Bool) (offset : Fin m→Bool) (x : Word)
    (i : ℕ) (fit : i≤m) (out : Word) :
    Path (graph matrix offset) x (first L offset i) (bank 0 out)
      ((m-i)*(L+2)) none (bank 0 (out++(value matrix offset x).drop i)) := by
  generalize hk : m-i=k
  induction k generalizing i out with
  | zero=>
    have eq : i=m := by omega
    subst i
    simp only [first,lt_self_iff_false,dif_neg,not_false_eq_true,Nat.zero_mul]
    have empty : (value matrix offset x).drop m=[] := List.drop_eq_nil_of_le (by simp [value])
    rw [empty,List.append_nil]
    exact .nil _ _
  | succ k ih=>
    have inside : i<m := by omega
    let j : Fin m:=⟨i,inside⟩
    let o:=offset j ^^ parity (arguments x (matrix j))
    have oneRow : Path (graph matrix offset) x (first L offset i) (bank 0 out)
        (L+1) (some (.emit j o)) (bank 0 out) := by
      simpa [first,inside,j,o] using scan matrix offset x j 0 (offset j) out
    have send : Path (graph matrix offset) x (some (.emit j o)) (bank 0 out) 1
        (first L offset (i+1)) (bank 0 (out++[o])) := one rfl
    have rest:=ih (i+1) (by omega) (out++[o]) (by omega)
    have split : (value matrix offset x).drop i=o::(value matrix offset x).drop (i+1) := by
      rw [List.drop_eq_getElem_cons (show i<(value matrix offset x).length by simpa [value] using inside)]
      simp [value,o,j]
    rw [split]
    convert (oneRow.append send).append rest using 1
    · ring
    · simp [List.append_assoc]

/-- All input words run on the same programmed native machine, including
words shorter than its input dimension (off-end data are read as false). -/
theorem native (matrix : Fin m→Fin L→Bool) (offset : Fin m→Bool) (x : Word) :
    ∃u≤1+(m*(L+2)+1)*(2*(m*(L+2))+2),
      let M:=compiler (graph matrix offset) (first L offset 0)
      let c:=M.run (M.initial x []) u
      c.control=.halt true ∧ MachineReduction.Fresh M (display (graph matrix offset) (first L offset 0))
        (value matrix offset x) c := by
  apply halts _ _ x (bank 0 (value matrix offset x)) (m*(L+2))
  simpa [zero,bank] using rows matrix offset x 0 (Nat.zero_le _) []

theorem writes (matrix : Fin m→Fin L→Bool) (offset : Fin m→Bool) :
    MachineReduction.Writes (value matrix offset) := by
  refine HistoryWriter.Stream.writes (graph matrix offset) (first L offset 0) _
    (Polynomial.C (m*(L+2))) (fun x=>⟨m*(L+2),by simp,bank 0 (value matrix offset x),?_,rfl⟩)
  simpa [zero,bank] using rows matrix offset x 0 (Nat.zero_le _) []

theorem phase_count (L m : ℕ) : Fintype.card (Phase L m)=2*m*(L+1)+2*m := by
  let e : Phase L m ≃ ((Fin m×Fin (L+1)×Bool) ⊕ (Fin m×Bool)) :=
    ⟨fun | .scan i j b=>.inl (i,j,b) | .emit i b=>.inr (i,b),
      fun | .inl (i,j,b)=>.scan i j b | .inr (i,b)=>.emit i b,
      fun z=>by cases z <;> rfl,fun z=>by rcases z with ⟨_,_,_⟩ | ⟨_,_⟩ <;> rfl⟩
  rw [Fintype.card_congr e]
  simp
  ring

end PhysicalPnp.VerifierMaskParityWriter
