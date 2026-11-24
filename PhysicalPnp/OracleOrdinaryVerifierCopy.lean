import PhysicalPnp.OracleOrdinaryVerifierMachine

/-! Each matched bit pair uses one rightward and one leftward pass. The
left word stores the copied prefix in reverse head order. A consumed
certificate cell decodes to a blank when the membership computation starts. -/
namespace PhysicalPnp.OracleOrdinaryVerifier
open ConeLoader Tape

theorem one_step {P : Table Q A} {x y : Frame Q A} (h : P.step x=y) : P.run x 1=y := h

theorem join {P : Table Q A} {x y z : Frame Q A} {k l : ℕ} (h : P.run x k=y) (h' : P.run y l=z) :
    P.run x (k+l)=z := by rw [Table.run_add,h,h']

def crossed (a : ℕ) (done xs : Word) : List (Cell a) :=
  (used a done.length).reverse ++ (.raw .delimiter :: (rawBits a xs).reverse)

def digitPos (done xs : Word) : ℤ := ((done.length:ℤ)+1+xs.length)+1+done.length

def digitStage (D : Machine) (done xs ws : Word) :=
  F D (digitPos done xs) (crossed _ done xs ++ (.pending :: done.map Cell.copied)) (rawBits _ ws) .digit

theorem find_digit (D : Machine) (done xs ws : Word) :
    (table D).run (stage D done (false::xs) ws) (1+xs.length+1+done.length)=digitStage D done xs ws := by
  let P:=table D
  let v : Cell D.workSymbols:=.raw .blank
  let sep : Cell D.workSymbols:=.raw .delimiter
  let S:=rawBits D.workSymbols xs
  let U:=used D.workSymbols done.length
  let L:=done.map (Cell.copied (a:=D.workSymbols))
  let W:=rawBits D.workSymbols ws
  let p : ℤ:=done.length
  have a:=one_step (right P v p L (.raw (.bit false)::S++(sep::(U++W))) .select .sep .pending rfl)
  have b:=walk_right P v .sep S (fun t mem=>by
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem; rfl) (p+1) (.pending::L) (sep::(U++W))
  have c:=one_step (right P v (p+1+S.length) (S.reverse++ .pending::L)
    (sep::(U++W)) .sep .digit sep rfl)
  have d:=walk_right P v .digit U (fun t mem=>by
    have eq:=List.eq_of_mem_replicate mem; subst t; rfl)
    (p+1+S.length+1) (sep::(S.reverse++ .pending::L)) W
  have total:=join (join (join a b) c) d
  simpa [P,v,sep,S,U,L,W,p,stage,digitStage,crossed,digitPos,used,rawBits,List.append_assoc] using total

private theorem return_actions (D : Machine) (b : Bool) (done xs : Word) :
    ∀z∈crossed D.workSymbols done xs,
      (table D).act (.returnBit b) z=⟨.left,.inl (.returnBit b),z⟩ := by
  intro z mem
  rcases List.mem_append.mp mem with h|h
  · obtain rfl:=List.eq_of_mem_replicate (List.mem_reverse.mp h)
    rfl
  · rcases List.mem_cons.mp h with e|e
    · subst z; rfl
    · obtain ⟨_,_,rfl⟩:=List.mem_map.mp (List.mem_reverse.mp e)
      rfl

/-- The selected source bit and the next certificate bit exchange their
roles. All other symbols retain their values. -/
theorem copy_round (D : Machine) (done xs ws : Word) (b : Bool) :
    (table D).run (stage D done (false::xs) (b::ws)) (2*(done.length+xs.length+1)+3)=
      stage D (b::done) xs ws := by
  let P:=table D
  let v : Cell D.workSymbols:=.raw .blank
  let C:=crossed D.workSymbols done xs
  let L:=done.map (Cell.copied (a:=D.workSymbols))
  let W:=rawBits D.workSymbols ws
  let p:=digitPos done xs
  have a:=find_digit D done xs (b::ws)
  have bck:=one_step (left P v p (C++ .pending::L) (.raw (.bit b)::W) .digit (.returnBit b) .used rfl)
  have c:=walk_left P v (.returnBit b) C (return_actions D b done xs) (p-1) (.pending::L) (.used::W)
  have d:=one_step (back_right P v (p-1-C.length) (.pending::L) (C.reverse++ .used::W)
    (.returnBit b) .select (.copied b) rfl)
  have total:=join (join (join a bck) c) d
  have cnt : C.length=done.length+1+xs.length := by simp [C,crossed,used,rawBits]; omega
  rw [show 2*(done.length+xs.length+1)+3=((1+xs.length+1+done.length+1)+C.length)+1 by omega]
  convert total using 1
  simp only [stage,P,v,F,C,p,L,W,crossed,digitPos,rawBits,used,List.length_cons,List.map_cons,
    List.tail_cons,List.reverse_append,List.reverse_cons,List.reverse_reverse,List.reverse_replicate,
    List.length_append,List.length_reverse,List.length_cons,List.length_replicate,List.length_map,Nat.cast_add,
    Nat.cast_one,List.singleton_append,List.append_assoc,List.cons_append,List.nil_append]
  congr 2
  · omega
  · simp [List.replicate_succ',List.append_assoc]

theorem missing (D : Machine) (done xs : Word) :
    ((table D).run (stage D done (false::xs) []) (1+xs.length+1+done.length+1)).ctrl=.inr false := by
  rw [Table.run,find_digit]
  exact halt (table D) _ _ _ [] .digit (.raw .blank) rfl

end PhysicalPnp.OracleOrdinaryVerifier
