import PhysicalPnp.ReversibleLineUniform
import PhysicalPnp.BackgroundUnary
import PhysicalPnp.FiniteObservation

/-!
# One bit of advice in the order of two fixed gates

An extra Boolean track starts blank on every site. Two adjacent permutations
use precisely the same pair of sites and occur exactly once each. Their order
sets the origin flag to the selected length-advice bit. This is a change to the
uniformity assumption on schedules; all gate tables and initial site encodings
are fixed. An ordinary uniform scan can check the unary spelling first.
-/

namespace PhysicalPnp.ReversibleLine.Schedule

variable {A : Type}

private def tracks (p : Equiv.Perm (A×A)) (q : Equiv.Perm (Bool×Bool)) :
    Equiv.Perm ((A×Bool)×(A×Bool)) :=
  let e := Equiv.prodProdProdComm A Bool A Bool
  e.trans ((p.prodCongr q).trans e.symm)

private def pass (g : Gate A) : Gate (A×Bool) :=
  ⟨g.pos,tracks g.table (Equiv.refl _)⟩

private def cleared (x : Tape A) : Tape (A×Bool) := fun j => (x j,false)

private theorem pass_eq (g : Gate A) (x : Tape A) :
    (pass g).perm (cleared x) = cleared (g.perm x) := by
  funext k
  by_cases hi : k=g.pos <;> by_cases hj : k=g.pos+1 <;>
    simp [Gate.perm,pairPerm,putPair,tracks,Equiv.prodProdProdComm,cleared,pass,hi,hj]

private theorem pass_run (gs : List (Gate A)) (x : Tape A) :
    run (gs.map pass) (cleared x)=cleared (run gs x) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => simp [pass_eq,ih]

private def toggleRight : Equiv.Perm (Bool×Bool) where
  toFun p := (p.1,!p.2)
  invFun p := (p.1,!p.2)
  left_inv p := by simp
  right_inv p := by simp

private def toggle (A : Type) : Gate (A×Bool) := ⟨0,tracks (Equiv.refl _) toggleRight⟩
private def exchange (A : Type) : Gate (A×Bool) := ⟨0,tracks (Equiv.refl _) (swapTable _)⟩

def order (A : Type) : Bool → List (Gate (A×Bool))
  | true => [toggle A,exchange A]
  | false => [exchange A,toggle A]

theorem order_perm (A : Type) (a b : Bool) : (order A a).Perm (order A b) := by
  cases a <;> cases b <;> first | exact List.Perm.refl _ | exact List.Perm.swap _ _ _

theorem order_count (A : Type) (b : Bool) : (order A b).length=2 := by cases b <;> rfl

theorem order_origin (x : Tape A) (b : Bool) : run (order A b) (cleared x) 0=(x 0,b) := by
  cases b <;> rfl

private theorem out_on_line (F : Family) (x : Word) :
    F.out x=F.read (run (F.gates x.length) (fun j => F.load (decide (j=0)) (layout x [] j)) 0) := by
  let f (j : ℕ) := F.load (decide (j=0)) (layout x [] j)
  have exactRun := congrFun (finite_eq (F.width x.length) (F.gates x.length) (F.fits x.length) f)
    (⟨0,F.positive _⟩ : Fin (F.width x.length))
  exact congrArg F.read exactRun

/-- The same old computation on its original track, with one length-dependent
permutation of two final records. -/
def install (F : Family) (bit : ℕ→Bool) : Family where
  Alphabet := F.Alphabet × Bool
  load o m := (F.load o m,false)
  read v := F.read v.1 && v.2
  width n := F.width n+2
  positive _ := by omega
  gates n := (F.gates n).map pass ++ order F.Alphabet (bit n)
  fits n := by
    apply (fits_append ..).mpr
    constructor
    · intro g hg
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
      change e.pos+1<F.width n+2
      have := F.fits n e he
      omega
    · cases bit n <;> simp [order,toggle,exchange]

theorem install_out (F : Family) (bit : ℕ→Bool) (x : Word) :
    (install F bit).out x=(F.out x && bit x.length) := by
  rw [out_on_line (install F bit),out_on_line F]
  let f (j : ℕ) := F.load (decide (j=0)) (layout x [] j)
  change (F.read (run (_ ++ _) (cleared f) 0).1 && (run (_ ++ _) (cleared f) 0).2)=_
  simp only [run_append,pass_run,order_origin]
  rfl

theorem install_depth (F : Family) (bit : ℕ→Bool) (n : ℕ) :
    ((install F bit).gates n).length=(F.gates n).length+2 := by
  simp [install,order_count]

theorem schedule_perm (F : Family) (a b : ℕ→Bool) (n : ℕ) :
    ((install F a).gates n).Perm ((install F b).gates n) :=
  (order_perm _ (a n) (b n)).append_left _

theorem install_bounded (F : Family) (bit : ℕ→Bool) (bounded : F.Bounded) :
    (install F bit).Bounded := by
  obtain ⟨w,d,res⟩ := bounded
  refine ⟨w+2,d+2,fun n => ?_⟩
  simpa only [install_depth,Polynomial.eval_add,Polynomial.eval_ofNat] using
    And.intro (Nat.add_le_add_right (res n).1 2) (Nat.add_le_add_right (res n).2 2)

def empty : Family where
  Alphabet := Mark
  load _ m := m
  read _ := true
  width n := n+1
  positive n := by omega
  gates _ := []
  fits n := fits_nil _

/-- Every length language has the same two gates with faithful raw-mark
loading and polynomial width, including length zero. -/
theorem length_advice (bit : ℕ→Bool) (x : Word) :
    (install empty bit).out x=bit x.length ∧
    ((install empty bit).gates x.length).length=2 ∧ (install empty bit).width x.length=x.length+3 := by
  rw [install_out,install_depth]
  simp [empty,Family.out,install]

theorem length_born (bit : ℕ→Bool) (x : Word) :
    let Q := Quantum.lift (install empty bit)
    Q.born x = (if bit x.length then 1 else 0) ∧ (Q.program x.length).length=2 := by
  exact ⟨by rw [Quantum.lift_born,(length_advice bit x).1],
    (Quantum.layers_depth ..).trans (length_advice bit x).2.1⟩

private theorem all_zero_inP : InP (fun x => x.all (!·)) := by
  let next (good b : Bool) := good && !b
  have fold (x : Word) (good : Bool) : x.foldl next good=(good && x.all (!·)) := by
    induction x generalizing good with
    | nil => simp
    | cons b x ih => simp [List.foldl,ih,next,Bool.and_assoc]
  simpa [fold] using FiniteObservation.scanner_inP true next id

/-- One uniform base circuit checks the unary spelling for every advice
sequence. The two final operations determine membership of each unary length. -/
theorem uniform_tally_base : ∃ C : Uniform.Description,
    let F := family C.device (fun n => evalClock n C.clock)
    F.Bounded ∧ ∀ bit : ℕ→Bool,
      (install F bit).Bounded ∧ ∀ x, (install F bit).out x=BackgroundAdvice.tally bit x := by
  obtain ⟨C,recognizes⟩ := (Uniform.inP_iff _).mp all_zero_inP
  let F := family C.device (fun n => evalClock n C.clock)
  have cap : F.Bounded := family_bounds _ _ C.clock.output (fun n => evalClock_eq n C.clock)
  have correct (x : Word) : F.out x=x.all (!·) :=
    (family_out ..).trans ((C.verdict_eq x).symm.trans ((C.decides_iff _).mp recognizes x))
  exact ⟨C,cap,fun b => ⟨install_bounded F b cap,fun x => by rw [install_out,correct]; rfl⟩⟩

theorem all_tallies : ∃ F : Family, F.Bounded ∧ ∀ (bit : ℕ→Bool),
    (install F bit).Bounded ∧ ∀ x, (install F bit).out x=BackgroundAdvice.tally bit x := by
  obtain ⟨C,h⟩ := uniform_tally_base
  exact ⟨_,h⟩

theorem tally_reversible (bit : ℕ→Bool) : InReversibleP (BackgroundAdvice.tally bit) := by
  obtain ⟨F,_,h⟩ := all_tallies
  exact ⟨install F bit,h bit⟩

theorem halting_schedule :
    Quantum.InQuantumLineP (BackgroundAdvice.tally BackgroundAdvice.haltsOnZero) ∧
    ¬ComputablePred (fun x => BackgroundAdvice.tally BackgroundAdvice.haltsOnZero x=true) :=
  ⟨Quantum.reversible_subset (tally_reversible _),BackgroundAdvice.halting_tally_undecidable⟩

end PhysicalPnp.ReversibleLine.Schedule
