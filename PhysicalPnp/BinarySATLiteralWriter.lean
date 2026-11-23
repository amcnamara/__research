import PhysicalPnp.MachineReduction
import PhysicalPnp.BinarySATRaw

/-! A native expanding writer for one signed, self-delimiting literal. The
input is the actual little-endian digit word. Separate finite cell tracks
record the immutable input, the growing output, and two moving marks. -/
namespace PhysicalPnp.BinarySATLiteralWriter

open ConeLoader

structure Cell where
  original : Mark
  origin : Bool
  ret : Bool
  outputHead : Bool
  printed : Mark
  deriving Fintype

inductive Mode | boot | seed | read | seek (bit : Bool) | digit (bit : Bool) | mark | back | endSeek | delimiter | home
  deriving Fintype

def input (m : Mark) : Cell := ⟨m,false,false,false,.blank⟩

def table (sign : Bool) : Table Mode Cell where
  start := .boot
  input := input
  act
    | .boot,c => ⟨.right,.inl .seed,{c with origin:=true,printed:=.bit sign}⟩
    | .seed,c => ⟨.left,.inl .read,{c with outputHead:=true}⟩
    | .read,c => match c.original with
      | .bit b => ⟨.right,.inl (.seek b),{c with ret:=true}⟩
      | .delimiter => ⟨.stay,.inl .endSeek,c⟩
      | .blank => ⟨.stay,.inr false,c⟩
    | .seek b,c => if c.outputHead then ⟨.right,.inl (.digit b),{c with outputHead:=false,printed:=.bit true}⟩
      else ⟨.right,.inl (.seek b),c⟩
    | .digit b,c => ⟨.right,.inl .mark,{c with printed:=.bit b}⟩
    | .mark,c => ⟨.left,.inl .back,{c with outputHead:=true}⟩
    | .back,c => if c.ret then ⟨.right,.inl .read,{c with ret:=false}⟩ else ⟨.left,.inl .back,c⟩
    | .endSeek,c => if c.outputHead then ⟨.right,.inl .delimiter,{c with outputHead:=false,printed:=.bit false}⟩
      else ⟨.right,.inl .endSeek,c⟩
    | .delimiter,c => ⟨.left,.inl .home,{c with printed:=.delimiter}⟩
    | .home,c => if c.origin then ⟨.stay,.inr true,c⟩ else ⟨.left,.inl .home,c⟩

private def prefixTape (xs : List Mark) (i : ℤ) := if i<0 then .blank else xs[i.toNat]?.getD .blank

private theorem extend (xs : List Mark) (b : Mark) :
    prefixTape (xs++[b]) = Function.update (prefixTape xs) xs.length b := by
  funext i
  by_cases neg : i<0
  · have ne : i ≠ (xs.length:ℤ) := by omega
    simp [prefixTape,neg,Function.update_of_ne ne]
  by_cases eq : i=(xs.length:ℤ)
  · subst i; simp [prefixTape]
  by_cases less : i.toNat<xs.length
  · simp [prefixTape,neg,Function.update_of_ne eq,List.getElem?_append_left less]
  have past : (xs++[b]).length ≤ i.toNat := by simp; omega
  simp [prefixTape,neg,Function.update_of_ne eq,List.getElem?_eq_none past,List.getElem?_eq_none (Nat.le_of_not_gt less)]

private def mem (raw out : ℤ→Mark) (ret pointer : Option ℤ) (i : ℤ) : Cell :=
  ⟨raw i,decide (i=0),decide (ret=some i),decide (pointer=some i),out i⟩

private theorem addRet (raw out : ℤ→Mark) (ptr : Option ℤ) (i : ℤ) :
    Function.update (mem raw out none ptr) i {(mem raw out none ptr i) with ret:=true}=mem raw out (some i) ptr := by
  funext k; by_cases h : k=i <;> simp [mem,Function.update_apply,h,Ne.symm]

private theorem delRet (raw out : ℤ→Mark) (ptr : Option ℤ) (i : ℤ) :
    Function.update (mem raw out (some i) ptr) i {(mem raw out (some i) ptr i) with ret:=false}=mem raw out none ptr := by
  funext k; by_cases h : k=i <;> simp [mem,Function.update_apply,h,Ne.symm]

private theorem addPtr (raw out : ℤ→Mark) (ret : Option ℤ) (i : ℤ) :
    Function.update (mem raw out ret none) i {(mem raw out ret none i) with outputHead:=true}=mem raw out ret (some i) := by
  funext k; by_cases h : k=i <;> simp [mem,Function.update_apply,h,Ne.symm]

private theorem printPtr (raw out : ℤ→Mark) (ret : Option ℤ) (i : ℤ) (m : Mark) :
    Function.update (mem raw out ret (some i)) i {(mem raw out ret (some i) i) with outputHead:=false,printed:=m}=
      mem raw (Function.update out i m) ret none := by
  funext k; by_cases h : k=i <;> simp [mem,Function.update_apply,h,Ne.symm]

private theorem printAt (raw out : ℤ→Mark) (ret ptr : Option ℤ) (i : ℤ) (m : Mark) :
    Function.update (mem raw out ret ptr) i {(mem raw out ret ptr i) with printed:=m}=
      mem raw (Function.update out i m) ret ptr := by
  funext k; by_cases h : k=i <;> simp [mem,Function.update_apply,h]

private def live (a : ℤ → Cell) (p : ℤ) (q : Mode) : Frame Mode Cell := ⟨p,.inl q,a⟩

private theorem walk (P : Table Mode Cell) (a : ℤ → Cell) (p : ℤ) (q : Mode) (d : Direction) (k : ℕ)
    (acts : ∀ j : ℕ,j<k → let z := p+(j:ℤ)*d.offset; P.act q (a z)=⟨d,.inl q,a z⟩) :
    P.run (live a p q) k=live a (p+(k:ℤ)*d.offset) q := by
  induction k with
  | zero => simp [Table.run]
  | succ k ih =>
    rw [Table.run,ih (fun j hj => acts j (by omega))]
    simp [Table.step,live,acts k (by omega),Int.add_mul,add_assoc]

private def seekMode : Option Bool → Mode | none => .endSeek | some b => .seek b
private def afterPrint : Option Bool → Mode | none => .delimiter | some b => .digit b

private theorem findPtr (sign : Bool) (raw out : ℤ→Mark) (ret : Option ℤ) (p j : ℕ) (h : p≤j) (what : Option Bool) :
    let a := mem raw out ret (some j)
    (table sign).run (live a p (seekMode what)) (j-p+1)=
      live (mem raw (Function.update out (j:ℤ) (.bit what.isSome)) ret none) (j+1:ℕ) (afterPrint what) := by
  dsimp only
  let a := mem raw out ret (some j)
  have w := walk (table sign) a p (seekMode what) .right (j-p)
  simp only [Direction.offset,mul_one] at w
  have eq : (p:ℤ)+(j-p:ℕ)=(j:ℤ) := by omega
  rw [eq] at w
  have pass (k : ℕ) (hk : k<j-p) : (table sign).act (seekMode what) (a (p+k:ℕ))=⟨.right,.inl (seekMode what),a (p+k:ℕ)⟩ := by
    have ne : (j:ℤ) ≠ (p:ℤ)+(k:ℤ) := by omega
    cases what <;> simp [seekMode,table,a,mem,ne]
  rw [Table.run,w (by simpa using pass)]
  have found : (a j).outputHead=true := by simp [a,mem]
  cases what with
  | none =>
    simp only [Table.step,live,seekMode,table,found,if_true,Direction.offset,Nat.cast_succ,afterPrint]
    exact congrArg (fun m => live m ((j:ℤ)+1) .delimiter) (printPtr raw out ret j (.bit false))
  | some b =>
    simp only [Table.step,live,seekMode,table,found,if_true,Direction.offset,Nat.cast_succ,afterPrint]
    exact congrArg (fun m => live m ((j:ℤ)+1) (.digit b)) (printPtr raw out ret j (.bit true))

private theorem rewind (sign : Bool) (raw out : ℤ→Mark) (i p j : ℕ) (h : i≤p) :
    let a := mem raw out (some i) (some j)
    (table sign).run (live a p .back) (p-i+1)=live (mem raw out none (some j)) (i+1:ℕ) .read := by
  dsimp only
  let a := mem raw out (some i) (some j)
  have w := walk (table sign) a p .back .left (p-i)
  simp only [Direction.offset,mul_neg,mul_one] at w
  rw [show (p:ℤ) + -(p-i:ℕ) = i by omega] at w
  rw [Table.run,w (fun k hk => by
    have ne : (i:ℤ)≠(p:ℤ)+ -(k:ℤ) := by omega
    simp [a,table,mem,ne])]
  have hit : (a i).ret=true := by simp [a,mem]
  simp only [Table.step,live,table,hit,if_true,Direction.offset,Nat.cast_succ]
  exact congrArg (fun m => live m ((i:ℤ)+1) .read) (delRet ..)

private theorem home (sign : Bool) (raw out : ℤ→Mark) (p : ℕ) :
    let a := mem raw out none none
    (table sign).run (live a p .home) (p+1)=⟨0,.inr true,a⟩ := by
  dsimp only
  let a := mem raw out none none
  have w := walk (table sign) a p .home .left p
  simp only [Direction.offset,mul_neg,mul_one,add_neg_cancel] at w
  rw [Table.run,w (fun k hk => by
    have ne : (p:ℤ)+ -(k:ℤ)≠0 := by omega
    simp [a,table,mem,ne])]
  simp [Table.step,live,table,a,mem,Direction.offset,Function.update_eq_self]

private theorem thenRun {P : Table Mode Cell} {a b c : Frame Mode Cell} {u v : ℕ}
    (first : P.run a u=b) (next : P.run b v=c) : P.run a (u+v)=c := by rw [Table.run_add,first,next]

private def ready (raw : ℤ→Mark) (xs : List Mark) (i : ℕ) :=
  live (mem raw (prefixTape xs) none (some (2*i+1:ℕ))) i .read

private theorem two_prints (xs : List Mark) (u v : Mark) :
    prefixTape (xs++[u,v]) = Function.update (Function.update (prefixTape xs) xs.length u) (xs.length+1:ℕ) v := by
  rw [show xs++[u,v]=(xs++[u])++[v] by simp,extend,extend]
  simp

private theorem one_digit (sign b : Bool) (raw : ℤ→Mark) (xs : List Mark) (i : ℕ)
    (len : xs.length=2*i+1) (readBit : raw i=.bit b) :
    (table sign).run (ready raw xs i) (2*i+7)=ready raw (xs++[.bit true,.bit b]) (i+1) := by
  let j := 2*i+1
  let out := prefixTape xs
  let o₁ := Function.update out (j:ℤ) (.bit true)
  let o₂ := Function.update o₁ (j+1:ℕ) (.bit b)
  let R := some (i:ℤ)
  let a := mem raw out none (some (j:ℤ))
  have one : (table sign).run (ready raw xs i) 1=live (mem raw out R (some (j:ℤ))) (i+1:ℕ) (.seek b) := by
    have bit : (a i).original=.bit b := readBit
    change (table sign).step (live a i .read) = _
    simp only [Table.step,live,table,bit,Direction.offset,Nat.cast_succ]
    have eq : Function.update a i {(a i) with ret:=true}=mem raw out R (some (j:ℤ)) := addRet ..
    simpa only [bit] using congrArg (fun m => live m ((i:ℤ)+1) (.seek b)) eq
  have two := findPtr sign raw out R (i+1) j (by dsimp [j]; omega) (some b)
  change (table sign).run _ _=live (mem raw o₁ R none) (j+1:ℕ) (.digit b) at two
  have three : (table sign).run (live (mem raw o₁ R none) (j+1:ℕ) (.digit b)) 1 =
      live (mem raw o₂ R none) (j+2:ℕ) .mark := by
    change (table sign).step (live (mem raw o₁ R none) (j+1:ℕ) (.digit b))=_
    simp only [Table.step,live,table,Direction.offset,Nat.cast_succ]
    exact congrArg (fun m => live m ((j:ℤ)+1+1) .mark) (printAt ..)
  have four : (table sign).run (live (mem raw o₂ R none) (j+2:ℕ) .mark) 1 =
      live (mem raw o₂ R (some (j+2:ℕ))) (j+1:ℕ) .back := by
    change (table sign).step (live (mem raw o₂ R none) (j+2:ℕ) .mark)=_
    simp only [Table.step,live,table,Direction.offset,Nat.cast_succ,Int.add_neg_cancel_right]
    exact congrArg (fun m => live m ((j:ℤ)+1) .back) (addPtr ..)
  have five := rewind sign raw o₂ i (j+1) (j+2) (by dsimp [j]; omega)
  have full := thenRun (thenRun (thenRun (thenRun one two) three) four) five
  have written : o₂=prefixTape (xs++[.bit true,.bit b]) := by rw [two_prints,len]
  rw [written] at full
  convert full using 1
  congr 1; omega

private theorem finish (sign : Bool) (raw : ℤ→Mark) (xs : List Mark) (i : ℕ)
    (len : xs.length=2*i+1) (endInput : raw i=.delimiter) :
    (table sign).run (ready raw xs i) (3*i+6)=
      ⟨0,.inr true,mem raw (prefixTape (xs++[.bit false,.delimiter])) none none⟩ := by
  let j := 2*i+1
  let out := prefixTape xs
  let o₁ := Function.update out (j:ℤ) (.bit false)
  let o₂ := Function.update o₁ (j+1:ℕ) .delimiter
  let a := mem raw out none (some (j:ℤ))
  have one : (table sign).run (ready raw xs i) 1=live a i .endSeek := by
    have endAt : (a i).original=.delimiter := endInput
    change (table sign).step (live a i .read)=_
    simp [Table.step,live,table,endAt,Direction.offset]
  have two := findPtr sign raw out none i j (by dsimp [j]; omega) none
  change (table sign).run _ _=live (mem raw o₁ none none) (j+1:ℕ) .delimiter at two
  have three : (table sign).run (live (mem raw o₁ none none) (j+1:ℕ) .delimiter) 1 =
      live (mem raw o₂ none none) j .home := by
    change (table sign).step (live (mem raw o₁ none none) (j+1:ℕ) .delimiter)=_
    simp only [Table.step,live,table,Direction.offset,Nat.cast_succ,Int.add_neg_cancel_right]
    exact congrArg (fun m => live m j .home) (printAt ..)
  have full := thenRun (thenRun (thenRun one two) three) (home sign raw o₂ j)
  have written : o₂=prefixTape (xs++[.bit false,.delimiter]) := by rw [two_prints,len]
  rw [written] at full
  convert full using 1
  congr 1; dsimp [j]; omega

private def sourceAt (raw : ℤ→Mark) (i : ℕ) : Word → Prop
  | [] => raw i=.delimiter
  | b::bs => raw i=.bit b ∧ sourceAt raw (i+1) bs

private def outputBits (ds : Word) := (BinarySATRaw.digitsCode ds).map Mark.bit ++ [.delimiter]

private def work : ℕ → ℕ → ℕ
  | 0,i => 3*i+6
  | k+1,i => 2*i+7+work k (i+1)

private theorem loop (sign : Bool) (raw : ℤ→Mark) (ds : Word) (xs : List Mark) (i : ℕ) (len : xs.length=2*i+1)
    (source : sourceAt raw i ds) :
    (table sign).run (ready raw xs i) (work ds.length i)=
      ⟨0,.inr true,mem raw (prefixTape (xs++outputBits ds)) none none⟩ := by
  induction ds generalizing xs i with
  | nil => exact finish sign raw xs i len source
  | cons b bs ih =>
    have one := one_digit sign b raw xs i len source.1
    have more := ih (xs++[.bit true,.bit b]) (i+1) (by simp [len]; omega) source.2
    simpa [work,outputBits,BinarySATRaw.digitsCode,List.append_assoc] using thenRun one more

private theorem work_formula (k i : ℕ) : work k i=k^2+(2*i+9)*k+3*i+6 := by
  induction k generalizing i with
  | zero => simp [work]
  | succ k ih => rw [work,ih]; ring

private theorem source (x : Word) : sourceAt (layout x []) 0 x := by
  have suffix (xs : Word) (i : ℕ) (eq : ∀ j : ℕ,layout x [] (i+j:ℕ) = ((xs.map Mark.bit ++ [.delimiter])[j]?).getD .blank) :
      sourceAt (layout x []) i xs := by
    induction xs generalizing i with
    | nil => simpa [sourceAt] using eq 0
    | cons b bs ih =>
      exact ⟨by simpa using eq 0,ih (i+1) (fun j => by simpa [Nat.add_assoc,Nat.add_comm 1 j] using eq (j+1))⟩
  apply suffix x 0
  intro j; simp [layout]

private theorem boot (sign : Bool) (x : Word) :
    (table sign).run ((table sign).initial x) 2 = ready (layout x []) [.bit sign] 0 := by
  let raw := layout x []
  let start := input ∘ raw
  let printed := prefixTape [.bit sign]
  have first : Function.update start 0 {(start 0) with origin:=true,printed:=.bit sign}=mem raw printed none none := by
    funext k
    have print : printed = Function.update (fun _ => .blank) 0 (.bit sign) := by
      have h := extend [] (.bit sign)
      have none : prefixTape [] = fun _ => .blank := by funext z; simp [prefixTape]
      simpa [none] using h
    by_cases eq : k=0 <;> simp [Function.update_apply,eq,mem,start,input,Function.comp_def,print]
  change (table sign).step ((table sign).step (live start 0 .boot))=_
  have go : (table sign).step (live start 0 .boot) = live (mem raw printed none none) 1 .seed := by
    simp only [Table.step,live,table,Direction.offset,zero_add,first]
  rw [go]
  change live (Function.update (mem raw printed none none) 1 {(mem raw printed none none 1) with outputHead:=true}) 0 .read=_
  exact congrArg (fun m => live m 0 .read) (addPtr raw printed none 1)

def steps (n : ℕ) := 2 + work n 0

theorem steps_eq (n : ℕ) : steps n=n^2+9*n+8 := by rw [steps,work_formula]; ring

private theorem typed (sign : Bool) (x : Word) :
    (table sign).run ((table sign).initial x) (steps x.length) =
      ⟨0,.inr true,mem (layout x []) (layout (BinarySATRaw.literalCode (x,sign)) []) none none⟩ := by
  have h := loop sign (layout x []) x [.bit sign] 0 rfl (source x)
  have tape : prefixTape ([Mark.bit sign]++outputBits x)=layout (BinarySATRaw.literalCode (x,sign)) [] := by
    funext i; simp [prefixTape,outputBits,layout,BinarySATRaw.literalCode]
  have run := thenRun (boot sign x) h
  rw [tape] at run
  exact run

noncomputable def writer (sign : Bool) : Machine := (table sign).machine (Fintype.equivFin Mode) (Fintype.equivFin Cell)

open private readSymbol from PhysicalPnp.ConeLoaderTable
noncomputable def displayed (sign : Bool) (m : Symbol (writer sign).workSymbols) : Mark :=
  (readSymbol (table sign) (Fintype.equivFin Cell) m).printed

/-- The exact typed run writes the literal, including the closing digit
marker and the fresh input delimiter, and returns the head to square zero. -/
theorem emits (sign : Bool) (x : Word) :
    let c := (writer sign).run ((writer sign).initial x []) (x.length^2+9*x.length+8)
    c.control=.halt true ∧ MachineReduction.Fresh (writer sign) (displayed sign) (BinarySATRaw.literalCode (x,sign)) c := by
  rw [← steps_eq]
  let P := table sign
  let states := Fintype.equivFin Mode
  let alphabet := Fintype.equivFin Cell
  have h := typed sign x
  refine ⟨P.machine_halts states alphabet x _ true (congrArg Frame.ctrl h),
    (P.machine_pos states alphabet x _).trans (congrArg Frame.pos h),?_⟩
  have viewed := P.view_run states alphabet ((P.machine states alphabet).initial x []) (steps x.length)
  rw [P.view_initial] at viewed
  have eq := viewed.trans h
  funext i
  exact congrArg (fun c : Frame Mode Cell => (c.tape i).printed) eq

theorem writes_literal (sign : Bool) : MachineReduction.Writes (fun ds => BinarySATRaw.literalCode (ds,sign)) := by
  refine ⟨writer sign,displayed sign,Polynomial.X^2+9*Polynomial.X+8,rfl,?_⟩
  intro x
  exact ⟨_,by simp [Polynomial.eval_pow],true,emits sign x⟩

end PhysicalPnp.BinarySATLiteralWriter
