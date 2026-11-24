import PhysicalPnp.ShellGridWriterProgram

/-! The finite cursor loop implements one carry, moving each changing
coordinate by individual single-square instructions. A high digit is rewound
using its zero indicator. -/
namespace PhysicalPnp.ShellGridWriter
open ShellCursor ShellSerial
open private one leftPos work from PhysicalPnp.ShellCursorSizing

private theorem axis_succ (i : Fin k) (pos : 0 < i.succ.val) : axis i.succ pos=i := rfl

section
variable [DecidableEq R] (D : Device (d+1) A) (P : Program R (Square (d+1) A) Q)
variable (x w : Word) (hi : Fin (d+1)→Bool) (limit addr : ℕ) (bank : Bank R (Square (d+1) A))

private theorem rewind (i : Fin (d+1)) (reset : motion hi i=.clear) (ds : Fin (d+1)→ℕ) (n : ℕ) :
    Path (program D P) x w (.inl (.adjust hi i.succ))
      (Sizing.pack (regs limit addr (Function.update ds i n)) bank) (n+1)
      (.inl (.adjust hi i.castSucc)) (Sizing.pack (regs limit addr (Function.update ds i 0)) bank) := by
  have pos : 0 < i.succ.val := Nat.zero_lt_succ _
  induction n with
  | zero =>
    apply one
    simp only [step,program,dif_pos pos,axis_succ,reset,view,leftPos,work,regs,
      Function.update_self,decide_true,if_true]
    apply congrArg (Prod.mk _)
    simpa only [regs,Function.update_self] using stay (regs limit addr (Function.update ds i 0)) bank (.digit i)
      (.inl (.adjust hi i.castSucc) : Mode (d+1) A Q ⊕ Bool)
  | succ n ih =>
    apply Path.step
    simp only [step,program,dif_pos pos,axis_succ,reset,view,leftPos,work,regs,
      Function.update_self,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,if_false]
    have effect := digit_store limit addr (Function.update ds i (n+1)) bank i .left
      (.inl (.adjust hi i.succ) : Mode (d+1) A Q ⊕ Bool)
    simp only [Function.update_self,advance,Nat.add_sub_cancel,Function.update_idem] at effect
    rw [effect]
    exact ih

private theorem adjust_one (ds : Fin (d+1)→ℕ) (i : Fin (d+1)) :
    ∃ t ≤ ds i+1, Path (program D P) x w (.inl (.adjust hi i.succ))
      (Sizing.pack (regs limit addr ds) bank) t (.inl (.adjust hi i.castSucc))
      (Sizing.pack (regs limit addr (Function.update ds i ((motion hi i).apply (ds i)))) bank) := by
  have pos : 0 < i.succ.val := Nat.zero_lt_succ _
  cases op : motion hi i with
  | clear =>
    refine ⟨ds i+1,le_rfl,?_⟩
    have back:=rewind D P x w hi limit addr bank i op ds (ds i)
    simpa only [Function.update_eq_self,Motion.apply] using back
  | keep =>
    refine ⟨1,by omega,one ?_⟩
    simp only [step,program,dif_pos pos,axis_succ,op,view,leftPos,work,regs,Motion.apply,
      Function.update_eq_self]
    exact congrArg (Prod.mk _) (stay (regs limit addr ds) bank (.digit i) _)
  | bump =>
    refine ⟨1,by omega,one ?_⟩
    simp only [step,program,dif_pos pos,axis_succ,op,view,leftPos,work,regs,Motion.apply]
    exact congrArg (Prod.mk _) (digit_store limit addr ds bank i .right _)

private def updated (hi : Fin k→Bool) (l : ℕ) (ds : Fin k→ℕ) (i : Fin k) : ℕ :=
  if i.val < l then (motion hi i).apply (ds i) else ds i

private theorem updated_succ (hi : Fin k→Bool) (ds : Fin k→ℕ) (i : Fin k) :
    updated hi i.val (Function.update ds i ((motion hi i).apply (ds i))) =
    updated hi (i.val+1) ds := by
  funext j
  by_cases eq:j=i
  · subst j; simp [updated]
  · have ne:j.val≠i.val := fun h=>eq (Fin.ext h)
    have iff : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp [updated,Function.update_of_ne eq,iff]

private theorem turn (l : ℕ) (fit : l ≤ d+1) (ds : Fin (d+1)→ℕ)
    (bound : ∀i : Fin (d+1), i.val < l → ds i ≤ limit) :
    ∃t ≤ l*(limit+1), Path (program D P) x w (.inl (.adjust hi ⟨l,by omega⟩))
      (Sizing.pack (regs limit addr ds) bank) t (.inl (.adjust hi 0))
      (Sizing.pack (regs limit addr (updated hi l ds)) bank) := by
  induction l generalizing ds with
  | zero =>
    refine ⟨0,Nat.zero_le _,?_⟩
    have id : updated hi 0 ds=ds := by funext i; simp [updated]
    rw [id]; exact .nil _ _
  | succ j ih =>
    let i : Fin (d+1) := ⟨j,by omega⟩
    let v := (motion hi i).apply (ds i)
    obtain ⟨a,ha,first⟩:=adjust_one D P x w hi limit addr bank ds i
    have changes : ∀s : Fin (d+1), s.val < j → Function.update ds i v s ≤ limit := by
      intro s less
      have diff : s≠i := by intro eq; subst s; exact (Nat.lt_irrefl _) less
      rw [Function.update_of_ne diff]; exact bound s (by omega)
    obtain ⟨b,hb,rest⟩:=ih (by omega) (Function.update ds i v) changes
    have hiBound := bound i (by simp [i])
    refine ⟨a+b,by rw [Nat.succ_mul]; omega,?_⟩
    have glued:=first.join rest
    rw [show updated hi j (Function.update ds i v)=updated hi (j+1) ds from updated_succ hi ds i] at glued
    exact glued

/-- The whole odometer pass, including the one-instruction return or exit. -/
theorem advance_cell (p : Coord (d+1) m) (addr : ℕ) (bank : Bank R (Square (d+1) A)) :
    ∃t ≤ (d+1)*(m+2)+1, Path (program D P) x w (.inl (.adjust (upper p) (Fin.last (d+1))))
      (Sizing.pack (regs (m+1) addr (fun i=>(p i).val)) bank) t
      (.inl (if finished (upper p) then .body P.start else .low))
      (Sizing.pack (regs (m+1) addr (fun i=>(after p i).val)) bank) := by
  obtain ⟨t,bound,turns⟩:=turn D P x w (upper p) (m+1) addr bank (d+1) le_rfl
    (fun i=>(p i).val) (fun i _=>Nat.le_of_lt_succ (p i).isLt)
  have all : updated (upper p) (d+1) (fun i=>(p i).val)=(fun i=>(after p i).val) := by
    funext i; simp [updated,i.isLt,after]
  rw [all] at turns
  let ls:=regs (m+1) addr (fun i=>(after p i).val)
  have last : Path (program D P) x w (.inl (.adjust (upper p) 0))
      (Sizing.pack ls bank) 1 (.inl (if finished (upper p) then .body P.start else .low))
      (Sizing.pack ls bank) := by
    apply one
    simp only [step,program,Fin.val_zero,lt_self_iff_false,dif_neg,view,leftPos,work]
    exact congrArg (Prod.mk _) (stay ls bank .zero _)
  exact ⟨t+1,Nat.succ_le_succ bound,turns.join last⟩

end
end PhysicalPnp.ShellGridWriter
