import PhysicalPnp.ReversibleLineComplexity
import PhysicalPnp.Verification
import PhysicalPnp.HistoryBoundaryPreparation

/-! A fixed reversible nearest-neighbor gate library verifies a public raw
file with one private literal-selection bit per file bit. A stationary
public track retains the file while the work track accumulates history.
The exposed output is the public file together with one origin bit. -/
namespace PhysicalPnp.VerifierProjectionLine

open ReversibleLine
open BinarySATMembership (verifier)
open HistoryBoundaryNative (input_mark past_input)

attribute [local irreducible] BinarySATMembership.verifier

private def paired (D : LocalDevice) (x w : Word) (i : ℕ) : Cell D.State :=
  ⟨Verification.loadPair D x w i,D.load false .blank,D.load false .blank⟩

private theorem paired_blank (D : LocalDevice) (x w : Word) (i : ℕ) (past : x.length+w.length < i) :
    paired D x w i=fresh (D.load false .blank) := by
  have out : (w.map Mark.bit)[i-(x.length+1)]?=none := List.getElem?_eq_none (by simp; omega)
  simp [paired,Verification.loadPair,past_input x w i (by omega),fresh,out,show i≠0 by omega]

private theorem paired_source (D : LocalDevice) (x w : Word) (n t j : ℕ) (fits : x.length+w.length≤n) :
    (paired D x w (sourceIndex n t j)).value=Verification.loadPair D x w (-(t:ℤ)+j) := by
  by_cases h : j<t
  · rw [sourceIndex,if_pos h,paired_blank D x w (n+t+1) (by omega)]
    have neg : -(t:ℤ)+j<0 := by omega
    simp [fresh,Verification.loadPair,layout,neg,ne_of_lt neg]
  · simp only [sourceIndex,if_neg h,paired]
    congr 1
    omega

theorem paired_circuit (D : LocalDevice) [DecidableEq D.State] (x w : Word) (n t : ℕ)
    (fits : x.length+w.length≤n) :
    D.read (run (circuit D n t) (paired D x w) 0).value =
        D.read (evolve D.tick (Verification.loadPair D x w) t 0) := by
  simp only [circuit,run_append,bringHome_eq]
  have eq:=cone_eq (D.load false .blank) D.tick t (sourceIndex n t) (firstFresh n t)
    (paired D x w) (Verification.loadPair D x w) (-(t:ℤ)) (source_before n t)
    (fun j _=>paired_source D x w n t j fits)
    (fun j h=>paired_blank D x w j (by unfold firstFresh at h; omega))
  simpa using congrArg D.read eq

/-- Both cells keep their own public mark; the old local gate acts only
on their verifier tracks. -/
private def withPublic (g : Gate A) : Gate (Mark×A) :=
  let e := Equiv.prodProdProdComm Mark A Mark A
  ⟨g.pos,e.trans (((Equiv.refl _).prodCongr g.table).trans e.symm)⟩

private def zip (h : Tape Mark) (x : Tape A) : Tape (Mark×A) := fun i=>(h i,x i)

private theorem keep_step (g : Gate A) (h : Tape Mark) (x : Tape A) :
    (withPublic g).perm (zip h x)=zip h (g.perm x) := by
  funext k
  by_cases hi : k=g.pos <;> by_cases hj : k=g.pos+1 <;>
    simp_all [Gate.perm,pairPerm,putPair,withPublic,Equiv.prodProdProdComm,zip]

private theorem keep_run (gs : List (Gate A)) (h : Tape Mark) (x : Tape A) :
    run (gs.map withPublic) (zip h x)=zip h (run gs x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => simp [keep_step,ih]

def deadline (n : ℕ) : ℕ := let t:=4*BinarySATVerifier.ticks n*(2*n+2); t+t+1

theorem deadline_eq (n : ℕ) : deadline n=BinarySATMembership.clock.eval n+BinarySATMembership.clock.eval n+1 := by
  rw [deadline,BinarySATMembership.clock_eval]

/-- The verifier input is laid out as n public bits, one delimiter, and n private bits. -/
def slots (n : ℕ) := space (2*n+1) (deadline n)
def instructions (n : ℕ) := program (2*n+1) (deadline n)

abbrev Alphabet := Mark × Cell verifier.Site
abbrev Config (n : ℕ) := Fin (slots n)→Alphabet

noncomputable def library (op : Opcode) : Equiv.Perm (Alphabet×Alphabet) :=
  (withPublic (Gate.mk 0 (table (verifier.device.load false .blank) verifier.device.tick op))).table

noncomputable def gates (n : ℕ) : List (Gate Alphabet) :=
  (instructions n).map (fun r=>⟨r.pos,library r.op⟩)

private theorem gates_eq (n : ℕ) : gates n=(circuit verifier.device (2*n+1) (deadline n)).map withPublic := by
  rw [←program_decode,gates,instructions,List.map_map]
  rfl

theorem resources (n : ℕ) : Fits (slots n) (gates n) ∧
    (gates n).length ≤ 6*slots n*(deadline n)^2+2*slots n ∧
    (instructions n).length=(gates n).length := by
  obtain ⟨cap,addresses⟩ := program_resources (2*n+1) (deadline n)
  refine ⟨fun g h=>?_,by simpa [gates,instructions,slots] using cap,by simp [gates]⟩
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
  exact addresses r hr

theorem slots_pos (n : ℕ) : 0<slots n := by unfold slots space firstFresh; omega

def origin (n : ℕ) : Fin (slots n) := ⟨0,slots_pos n⟩

private def wall (x : Word) : Tape Mark := fun i=>layout x [] i

noncomputable def initial (x w : Word) : Config x.length :=
  fun i=>zip (wall x) (paired verifier.device x w) i.val

noncomputable def evolution (n : ℕ) : Equiv.Perm (Config n) :=
  finitePerm _ _ (resources n).1

noncomputable def final (x w : Word) : Config x.length := evolution _ (initial x w)

def port (M : Machine) (s : Mark×Cell M.Site) : Bool := M.device.read s.2.value

noncomputable def read (x w : Word) : Bool := port verifier (final x w (origin _))

private theorem final_site (x w : Word) (i : Fin (slots x.length)) :
    final x w i=(wall x i.val,run (circuit verifier.device (2*x.length+1) (deadline x.length))
      (paired verifier.device x w) i.val) := by
  have eq:=congrFun (finite_eq _ _ (resources x.length).1 (zip (wall x) (paired verifier.device x w))) i
  refine eq.trans ?_
  rw [gates_eq,keep_run]
  rfl

/-- Inverse evolution recovers every prepared cell, including scratch and private data. -/
theorem undo (x w : Word) : (evolution x.length).symm (final x w)=initial x w :=
  (evolution x.length).symm_apply_apply _

theorem public_unchanged (x w : Word) (i : Fin (slots x.length)) : (final x w i).1=layout x [] i.val :=
  congrArg Prod.fst (final_site x w i)

private theorem observed (M : Machine) (x w : Word) (pub : Mark) (n t : ℕ) (fit : x.length+w.length≤n)
    {b : Bool} (halt : (M.run (M.initial x w) t).control=.halt b) :
    port M (pub,run (circuit M.device n (t+t+1)) (paired M.device x w) 0)=b := by
  unfold port
  rw [paired_circuit _ _ _ _ _ fit,Verification.machine_load_pair]
  exact M.origin_output x w t b halt

private theorem final_zero (x w : Word) : final x w (origin x.length)=
    (wall x 0,run (circuit verifier.device (2*x.length+1) (deadline x.length))
      (paired verifier.device x w) 0) := final_site x w (origin x.length)

theorem read_eq (x w : Word) (short : w.length≤x.length) : read x w=BinarySATVerifier.accepts x w := by
  have work := observed verifier x w (wall x 0) (2*x.length+1) _ (by omega) (BinarySATMembership.verifies x w short)
  rw [←deadline_eq] at work
  exact (congrArg (port verifier) (final_zero x w)).trans work

theorem fiber_iff (x : Word) : (∃w : Word,w.length=x.length ∧ read x w=true) ↔
    HistoryCNF.binarySATLanguage x=true := by
  rw [BinarySATGrammar.sat_iff]
  constructor
  · rintro ⟨w,len,yes⟩
    rw [read_eq x w len.le] at yes
    exact ⟨w,(BinarySATMembership.accepts_iff x w).mp yes⟩
  · rintro ⟨w,len,valid,consistent⟩
    exact ⟨w,len,(read_eq x w len.le).trans ((BinarySATMembership.accepts_iff x w).mpr ⟨len,valid,consistent⟩)⟩

end PhysicalPnp.VerifierProjectionLine
