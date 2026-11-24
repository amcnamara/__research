import PhysicalPnp.MachineReduction

/-! Straight-line access schedules on a real single tape. An instruction can
move one square, or inspect the current immutable input mark and update the
finite register and the output track on that square. The instruction list
is compiled into the finite control. Its length is charged explicitly. -/

namespace PhysicalPnp.HistoryWriter.Schedule

open ConeLoader

inductive Op (S : Type) where
  | move (d : Direction)
  | act (next : S → Mark → S) (paint : S → Mark → Mark → Mark)

structure Store (S : Type) where
  pos : ℤ
  reg : S
  out : ℤ → Mark

def step (raw : ℤ → Mark) : Op S → Store S → Store S
  | .move d, s => {s with pos := s.pos+d.offset}
  | .act next paint, s => ⟨s.pos, next s.reg (raw s.pos),
      Function.update s.out s.pos (paint s.reg (raw s.pos) (s.out s.pos))⟩

def execute (code : List (Op S)) (raw : ℤ → Mark) (s : Store S) : Store S :=
  code.foldl (fun a o => step raw o a) s

@[simp] theorem execute_append (p q : List (Op S)) (raw : ℤ → Mark) (s : Store S) :
    execute (p++q) raw s = execute q raw (execute p raw s) := List.foldl_append

def initial (s : S) : Store S := ⟨0,s,fun _ => .blank⟩

def table (code : List (Op S)) (s₀ : S) :
    Table (Fin (code.length+1) × S) (Mark × Mark) where
  start := (0,s₀)
  input m := (m,.blank)
  act
    | (i,s),cell =>
      if h : i.val<code.length then
        let nextIndex : Fin (code.length+1) := ⟨i.val+1,by omega⟩
        match code[i.val] with
        | .move d => ⟨d,.inl (nextIndex,s),cell⟩
        | .act next paint => ⟨.stay,.inl (nextIndex,next s cell.1),(cell.1,paint s cell.1 cell.2)⟩
      else ⟨.stay,.inr true,cell⟩

private def frame {code : List (Op S)} (raw : ℤ→Mark) (i : Fin (code.length+1)) (s : Store S) :
    Frame (Fin (code.length+1) × S) (Mark × Mark) :=
  ⟨s.pos,.inl (i,s.reg),fun j=>(raw j,s.out j)⟩

private theorem map_update (raw out : ℤ→Mark) (i : ℤ) (v : Mark) :
    Function.update (fun j=>(raw j,out j)) i (raw i,v) =
      fun j=>(raw j,Function.update out i v j) := by
  funext j; by_cases h : j=i <;> simp [Function.update_apply,h]

private theorem single (code pre tail : List (Op S)) (o : Op S) (eq : code=pre++o::tail)
    (raw : ℤ→Mark) (s₀ : S) (s : Store S) :
    (table code s₀).step (frame (code:=code) raw ⟨pre.length,by subst code; simp; omega⟩ s) =
      frame (code:=code) raw ⟨pre.length+1,by subst code; simp⟩ (step raw o s) := by
  have h : pre.length<code.length := by subst code; simp
  have get : code[pre.length] = o := by subst code; simp
  cases o <;> simp [Table.step,frame,table,h,get,step,Direction.offset,map_update]

private theorem run_head (P : Table Q A) (s : Frame Q A) (n : ℕ) :
    P.run s (n+1) = P.run (P.step s) n := by
  simpa only [Nat.one_add,Table.run] using P.run_add s 1 n

private theorem loop (code pre todo : List (Op S)) (eq : code=pre++todo)
    (raw : ℤ→Mark) (s₀ : S) (s : Store S) :
    (table code s₀).run (frame (code:=code) raw ⟨pre.length,by subst code; simp; omega⟩ s) todo.length =
      frame (code:=code) raw (Fin.last _) (execute todo raw s) := by
  induction todo generalizing pre s with
  | nil => subst code; simp [execute,Table.run,Fin.last]
  | cons o tail ih =>
    change (table code s₀).run _ (tail.length+1)=_
    rw [run_head,single code pre tail o eq]
    have rest := ih (pre++[o]) (by simpa only [List.append_assoc,List.singleton_append] using eq)
      (step raw o s)
    simpa [execute] using rest

/-- The final halt is one additional transition after the last instruction. -/
theorem typed_run (code : List (Op S)) (s₀ : S) (x : Word) :
    let s := execute code (layout x []) (initial s₀)
    (table code s₀).run ((table code s₀).initial x) (code.length+1) =
      ⟨s.pos,.inr true,fun j=>(layout x [] j,s.out j)⟩ := by
  have done := loop code [] code rfl (layout x []) s₀ (initial s₀)
  simp only [List.nil_append,List.length_nil] at done
  change (table code s₀).step ((table code s₀).run (frame (code:=code) (layout x []) ⟨0,Nat.zero_lt_succ _⟩ (initial s₀)) code.length)=_
  rw [done]
  simp [Table.step,table,frame,Fin.last,Direction.offset]

def machine (sr : S ≃ Fin k) (code : List (Op S)) (s₀ : S) : Machine :=
  (table code s₀).machine
    (((Equiv.refl _).prodCongr sr).trans finProdFinEquiv)
    ((ConeLoader.markIndex.prodCongr ConeLoader.markIndex).trans finProdFinEquiv)

open private readSymbol from PhysicalPnp.ConeLoaderTable

def display (sr : S ≃ Fin k) (code : List (Op S)) (s₀ : S) :
    Symbol (machine sr code s₀).workSymbols → Mark :=
  Prod.snd ∘ readSymbol (table code s₀) ((ConeLoader.markIndex.prodCongr ConeLoader.markIndex).trans finProdFinEquiv)

theorem run (sr : S ≃ Fin k) (code : List (Op S)) (s₀ : S) (x : Word) :
    let s := execute code (layout x []) (initial s₀)
    let M := machine sr code s₀
    let c := M.run (M.initial x []) (code.length+1)
    c.control=.halt true ∧ c.pos=s.pos ∧ display sr code s₀ ∘ c.tape=s.out := by
  let P := table code s₀
  let states := ((Equiv.refl (Fin (code.length+1))).prodCongr sr).trans finProdFinEquiv
  let alphabet := (ConeLoader.markIndex.prodCongr ConeLoader.markIndex).trans finProdFinEquiv
  have done := typed_run code s₀ x
  refine ⟨P.machine_halts states alphabet x _ true (congrArg Frame.ctrl done),
    (P.machine_pos states alphabet x _).trans (congrArg Frame.pos done),?_⟩
  have v := P.view_run states alphabet ((P.machine states alphabet).initial x []) (code.length+1)
  rw [P.view_initial] at v
  funext i
  exact congrArg (fun c => (Frame.tape c i).2) (v.trans done)

theorem states (sr : S ≃ Fin k) (code : List (Op S)) (s₀ : S) :
    (machine sr code s₀).extraStates=(code.length+1)*k := rfl

theorem alphabet (sr : S ≃ Fin k) (code : List (Op S)) (s₀ : S) :
    (machine sr code s₀).workSymbols=16 := rfl

end PhysicalPnp.HistoryWriter.Schedule
