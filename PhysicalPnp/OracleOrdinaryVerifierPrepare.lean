import PhysicalPnp.OracleOrdinaryVerifierCopy

/-! The complete preparation either rejects malformed inputs or reaches
the original membership machine on exactly the certificate. The bound
depends only on input length, including on an overlong certificate. -/
namespace PhysicalPnp.OracleOrdinaryVerifier
open ConeLoader Tape

private def lastCells (a : ℕ) (done : Word) : List (Cell a) :=
  (used a done.length).reverse ++ (.raw .delimiter :: done.map Cell.copied)

private def lastStage (D : Machine) (done ws : Word) :=
  F D ((done.length:ℤ)+1+done.length) (lastCells _ done) (rawBits _ ws) .excess

private theorem last_scan (D : Machine) (done ws : Word) :
    (table D).run (stage D done [] ws) (1+done.length)=lastStage D done ws := by
  let P:=table D
  let v : Cell D.workSymbols:=.raw .blank
  let sep : Cell D.workSymbols:=.raw .delimiter
  let U:=used D.workSymbols done.length
  let L:=done.map (Cell.copied (a:=D.workSymbols))
  let W:=rawBits D.workSymbols ws
  let p : ℤ:=done.length
  have a:=one_step (right P v p L (sep::(U++W)) .select .excess sep rfl)
  have b:=walk_right P v .excess U (fun t mem=>by
    have eq:=List.eq_of_mem_replicate mem; subst t; rfl) (p+1) (sep::L) W
  simpa [P,v,sep,U,L,W,p,stage,lastCells,lastStage,rawBits,used] using join a b

theorem excess (D : Machine) (done ws : Word) (b : Bool) :
    ((table D).run (stage D done [] (b::ws)) (1+done.length+1)).ctrl=.inr false := by
  rw [Table.run,last_scan]
  exact halt (table D) _ _ _ (rawBits _ (b::ws)) .excess (.raw (.bit b)) rfl

private theorem home_actions (D : Machine) (done : Word) : ∀c∈lastCells D.workSymbols done,
    (table D).act .home c=⟨.left,.inl .home,c⟩ := by
  intro c mem
  rcases List.mem_append.mp mem with h|h
  · obtain rfl:=List.eq_of_mem_replicate (List.mem_reverse.mp h)
    rfl
  · rcases List.mem_cons.mp h with e|e
    · subst c; rfl
    · obtain ⟨_,_,rfl⟩:=List.mem_map.mp e
      rfl

theorem handoff (D : Machine) (done : Word) :
    Linked D ((table D).run (stage D done [] []) (3*done.length+4)) (D.initial done.reverse []) := by
  let P:=table D
  let v : Cell D.workSymbols:=.raw .blank
  let C:=lastCells D.workSymbols done
  let p:ℤ:=done.length+1+done.length
  have a:=last_scan D done []
  have b:=one_step (left P v p C [] .excess .home v rfl)
  have c:=walk_left P v .home C (home_actions D done) (p-1) [] [v]
  simp only [List.append_nil] at c
  have d:=one_step (back_right P v (p-1-C.length) [] (C.reverse++[v]) .home (.simulate 0) v rfl)
  have total:=join (join (join a b) c) d
  have cnt : C.length=2*done.length+1 := by simp [C,lastCells,used]; omega
  have size : 3*done.length+4=(1+done.length+1+C.length)+1 := by omega
  have home : p-1-C.length+1=0 := by dsimp [p]; omega
  rw [size,total,home]
  simpa [C,lastCells,used,P,v,List.map_reverse,List.append_assoc] using ready D done.reverse done.length

def Good (x w : Word) := x=OraclePhysical.unary x.length ∧ w.length=x.length

instance (x w : Word) : Decidable (Good x w) := by unfold Good; infer_instance

def Prepared (D : Machine) (done xs ws : Word) (c : Frame (Mode D.extraStates) (Cell D.workSymbols)) :=
  if Good xs ws then Linked D c (D.initial (done.reverse++ws) []) else c.ctrl=.inr false

def preparationBudget (n remaining : ℕ) := (remaining+1)*(2*n+5)+3*n+5

/-- For an empty prefix the bound is quadratic in the original unary
length. Every too-short, too-long, or nonunary pair is actually rejected. -/
theorem prepare (D : Machine) (n : ℕ) (xs ws done : Word) (size : done.length+xs.length=n) :
    ∃t≤preparationBudget n xs.length,Prepared D done xs ws ((table D).run (stage D done xs ws) t) := by
  induction xs generalizing ws done with
  | nil=>
    cases ws with
    | nil=>
      refine ⟨3*done.length+4,?_,?_⟩
      · simp [preparationBudget] at *; omega
      · simpa [Prepared,Good,OraclePhysical.unary] using handoff D done
    | cons b ws=>
      refine ⟨1+done.length+1,?_,?_⟩
      · simp [preparationBudget] at *; omega
      · simpa [Prepared,Good,OraclePhysical.unary] using excess D done ws b
  | cons bit xs ih=>
    have nsize : done.length+xs.length+1=n := by simpa [Nat.add_assoc] using size
    cases bit with
    | true=>
      refine ⟨1,by unfold preparationBudget; omega,?_⟩
      have h:=halt (table D) (.raw .blank) (done.length:ℤ) (done.map Cell.copied)
        (rawBits _ (true::xs)++(.raw .delimiter :: (used _ done.length++rawBits _ ws)))
        .select (.raw (.bit true)) rfl
      simpa [Prepared,Good,OraclePhysical.unary,List.replicate_succ,Table.run,stage] using h
    | false=>
      cases ws with
      | nil=>
        refine ⟨1+xs.length+1+done.length+1,?_,?_⟩
        · unfold preparationBudget
          omega
        · simpa [Prepared,Good] using missing D done xs
      | cons b ws=>
        have size' : (b::done).length+xs.length=n := by simp; omega
        obtain ⟨u,hu,reached⟩:=ih ws (b::done) size'
        refine ⟨(2*(done.length+xs.length+1)+3)+u,?_,?_⟩
        · simp only [preparationBudget,List.length_cons,Nat.succ_mul] at hu ⊢
          omega
        · rw [Table.run_add,copy_round]
          simpa [Prepared,Good,OraclePhysical.unary,List.replicate_succ,List.append_assoc] using reached

end PhysicalPnp.OracleOrdinaryVerifier
