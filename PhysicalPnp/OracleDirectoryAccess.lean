import PhysicalPnp.OracleDirectory
import PhysicalPnp.HistoryWriterStreamCompiler
import PhysicalPnp.FirstSymbolControl

/-! A uniform single-tape reader for a supplied directory. On the public
word consisting of n false bits, one true delimiter and the file, three
unary cursors compute the triangular offset by nested forward scans. The
finite program compiles to an ordinary unit-speed tape machine. -/

namespace PhysicalPnp.OracleDirectory.Access

open HistoryWriter.Stream

def frame (n : ℕ) (data : Word) := List.replicate n false ++ true::data

inductive Register where | outer | inner | pointer deriving Fintype, DecidableEq
inductive Label where | seek | outer | inner | advance | inspect | emit (b : Bool) deriving Fintype, DecidableEq

def graph : Graph Register Label
  | .seek=>.point .pointer (fun v=>match v.raw with
    | .bit false=>.bump (some .seek) | .bit true=>.bump (some .outer) | _=>.stay none)
  | .outer=>.point .outer (fun v=>if v.raw = .bit false then .bump (some .inner) else .stay (some .inspect))
  | .inner=>.point .inner (fun v=>if v.right (some .outer) then .bump (some .advance) else .reset (some .outer))
  | .advance=>.point .pointer (fun _=>.bump (some .inner))
  | .inspect=>.point .pointer (fun v=>match v.raw with | .bit b=>.stay (some (.emit b)) | _=>.stay (some (.emit false)))
  | .emit b=>.emit b none

private def bank (a i p : ℕ) (s : Word := []) : Bank Register :=
  ⟨fun r=>match r with | .outer=>a | .inner=>i | .pointer=>p,s⟩

@[simp] private theorem get_o (a i p : ℕ) : (bank a i p).reg .outer=a := rfl
@[simp] private theorem get_i (a i p : ℕ) : (bank a i p).reg .inner=i := rfl
@[simp] private theorem get_p (a i p : ℕ) : (bank a i p).reg .pointer=p := rfl

private theorem set_o (a i p k : ℕ) : set (bank a i p) .outer k=bank k i p := by
  unfold HistoryWriter.Stream.set bank
  congr 1
  funext r; cases r <;> rfl

private theorem set_i (a i p k : ℕ) : set (bank a i p) .inner k=bank a k p := by
  unfold HistoryWriter.Stream.set bank
  congr 1
  funext r; cases r <;> rfl

private theorem set_p (a i p k : ℕ) : set (bank a i p) .pointer k=bank a i k := by
  unfold HistoryWriter.Stream.set bank
  congr 1
  funext r; cases r <;> rfl

private theorem raw {x : Word} {k : ℕ} {b : Bool} (h : x[k]?=some b) : layout x [] (k:ℤ)=.bit b := by
  obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp h
  have small : k<(x.map Mark.bit).length := by simpa
  simp [layout,List.getElem?_append_left small,bound]

private theorem before (n : ℕ) (data : Word) (k : ℕ) (h : k<n) :
    layout (frame n data) [] (k:ℤ)=.bit false := by
  apply raw
  simp [frame,List.getElem?_append_left (show k<(List.replicate n false).length by simpa),h]

private theorem delimiter (n : ℕ) (data : Word) : layout (frame n data) [] (n:ℤ)=.bit true := by
  apply raw
  simp [frame,List.getElem?_append_right (show (List.replicate n false).length≤n by simp)]

private theorem data_bit (n j : ℕ) (data : Word) (b : Bool) (h : data[j]?=some b) :
    layout (frame n data) [] ((n+1+j:ℕ):ℤ)=.bit b := by
  apply raw
  rw [frame,List.getElem?_append_right (by simp; omega),List.length_replicate,
    show n+1+j-n=j+1 by omega,List.getElem?_cons_succ]
  exact h

private theorem one (x : Word) (q : Label) (s : Bank Register) (last : Option Label) (u : Bank Register)
    (h : next x s (graph q)=(last,u)) : Path graph x (some q) s 1 last u := by
  apply Path.step
  rw [h]
  exact .nil _ _

private theorem seek (n : ℕ) (data : Word) (k : ℕ) (h : k≤n) :
    Path graph (frame n data) (some .seek) (bank 0 0 0) k (some .seek) (bank 0 0 k) := by
  induction k with
  | zero=>exact .nil _ _
  | succ k ih=>
    apply (ih (by omega)).append
    apply one
    simp [graph,next,view,set_p,before n data k (by omega)]

private theorem walk (x : Word) (a P k : ℕ) (small : k≤a) :
    Path graph x (some .inner) (bank a 0 P) (2*k) (some .inner) (bank a k (P+k)) := by
  induction k with
  | zero=>simpa using (Path.nil (G:=graph) (x:=x) (some .inner) (bank a 0 P))
  | succ k ih=>
    have oneBit : Path graph x (some .inner) (bank a k (P+k)) 1 (some .advance) (bank a (k+1) (P+k)) := by
      apply one
      simp [graph,next,view,at_,show k<a by omega,set_i]
    have nextBit : Path graph x (some .advance) (bank a (k+1) (P+k)) 1 (some .inner) (bank a (k+1) (P+(k+1))) := by
      apply one
      simp [graph,next,set_p,Nat.add_assoc]
    convert ((ih (by omega)).append oneBit).append nextBit using 1

private theorem rounds (n : ℕ) (data : Word) (k : ℕ) (small : k≤n) :
    Path graph (frame n data) (some .outer) (bank 0 0 (n+1)) (2*offset k+2*k)
      (some .outer) (bank k 0 (n+1+offset k)) := by
  induction k with
  | zero=>exact .nil _ _
  | succ k ih=>
    let p := n+1+offset k
    have enter : Path graph (frame n data) (some .outer) (bank k 0 p) 1 (some .inner) (bank (k+1) 0 p) := by
      apply one
      simp [graph,next,view,set_o,before n data k (by omega)]
    have leave : Path graph (frame n data) (some .inner) (bank (k+1) (k+1) (p+(k+1))) 1
        (some .outer) (bank (k+1) 0 (p+(k+1))) := by
      apply one
      simp [graph,next,view,at_,set_i]
    have ran := (((ih (by omega)).append enter).append (walk (frame n data) (k+1) p (k+1) le_rfl)).append leave
    have same : n+1+offset (k+1)=p+(k+1) := by simp [offset,p,Nat.add_assoc]
    rw [same]
    convert ran using 1
    simp only [offset]; omega

/-- All four phases together execute exactly (n+2)^2 source instructions,
independently of the supplied data and cutoff. -/
theorem fetch_path (n : ℕ) (data : Word) (b : Bool) (atFlag : data[offset n]?=some b) :
    ∃s,Path graph (frame n data) (some .seek) (zero Register) ((n+2)^2) none s ∧ s.out=[b] := by
  let p := n+1+offset n
  have start : zero Register=bank 0 0 0 := by
    unfold zero bank; congr 1; funext r; cases r <;> rfl
  have enter : Path graph (frame n data) (some .seek) (bank 0 0 n) 1 (some .outer) (bank 0 0 (n+1)) := by
    apply one
    simp [graph,next,view,set_p,delimiter]
  have stop : Path graph (frame n data) (some .outer) (bank n 0 p) 1 (some .inspect) (bank n 0 p) := by
    apply one
    simp [graph,next,view,delimiter]
  have peek : Path graph (frame n data) (some .inspect) (bank n 0 p) 1 (some (.emit b)) (bank n 0 p) := by
    apply one
    have atP : layout (frame n data) [] (p:ℤ)=.bit b := data_bit _ _ _ _ atFlag
    simp [graph,next,view,atP]
  have emit : Path graph (frame n data) (some (.emit b)) (bank n 0 p) 1 none (bank n 0 p [b]) :=
    one _ _ _ _ _ rfl
  rw [start]
  have all := (((((seek n data n le_rfl).append enter).append (rounds n data n le_rfl)).append stop).append peek).append emit
  refine ⟨bank n 0 p [b],?_,rfl⟩
  convert all using 1
  rw [offset_twice]
  ring

/-- One finite transition table for every sparse memory, query and cutoff.
The first-symbol machine reads the single bit emitted by the cursor program. -/
noncomputable def reader : Machine :=
  MachineReduction.compose (compiler graph (some .seek)) FirstSymbolControl.verifier (display graph (some .seek))

def budget (n : ℕ) := let t := (n+2)^2; 2+(t+1)*(2*t+2)

noncomputable def polynomial : Polynomial ℕ :=
  let t := (Polynomial.X+2)^2
  2+(t+1)*(2*t+2)

theorem polynomial_eval (n : ℕ) : polynomial.eval n=budget n := by simp [polynomial,budget]

theorem native_bit (n : ℕ) (data : Word) (b : Bool) (atFlag : data[offset n]?=some b) :
    (reader.run (reader.initial (frame n data) []) (budget n)).control=.halt b := by
  obtain ⟨s,path,w⟩ := fetch_path n data b atFlag
  obtain ⟨u,limit,halt,fresh⟩ := halts graph (some .seek) (frame n data) s _ path
  rw [w] at fresh
  have finish := FirstSymbolControl.one_step [b] []
  obtain ⟨v,hv,read⟩ := MachineReduction.compose_runs _ _ _ _ _ u 1 _ _ halt fresh finish
  apply reader.halt_persists _ _ read
  dsimp only [budget]
  omega

theorem directory_flag (A : OraclePhysical.Oracle) (N n : ℕ) (inside : n≤N) :
    (reader.run (reader.initial (frame n (file A N)) []) (polynomial.eval n)).control=
      .halt (OraclePhysical.language A (OraclePhysical.unary n)) := by
  rw [polynomial_eval,OraclePhysical.unary_language]
  exact native_bit n _ _ (flag_at A N n inside)

/-- Specialize all representations and the public-tape read to the very oracle
for which native deterministic and existential polynomial clocks separate. -/
theorem same_oracle : ∃A : OraclePhysical.Oracle,OraclePhysical.Sparse A ∧
    OraclePhysical.Native.InNP A (OraclePhysical.language A) ∧ ¬OraclePhysical.Native.InP A (OraclePhysical.language A) ∧
    ∀N, (file A N).length=(N+1)*(N+2)/2 ∧ (∀w : Word,w.length≤N → membership (file A N) w=A w) ∧
      ∀n≤N,(reader.run (reader.initial (frame n (file A N)) []) (polynomial.eval n)).control=
        .halt (OraclePhysical.language A (OraclePhysical.unary n)) := by
  obtain ⟨A,sp,yes,no⟩ := OraclePhysical.Native.sparse_separation
  exact ⟨A,sp,yes,no,fun N=>⟨file_length A N,membership_correct A sp N,directory_flag A N⟩⟩

end PhysicalPnp.OracleDirectory.Access
