import PhysicalPnp.ShellSerial

/-! The odometer driving the raw shell writer. Its increment decisions use
only upper-wall bits held in finite control. Axis zero is least significant. -/
namespace PhysicalPnp.ShellGridWriter

open ShellSerial

inductive Motion where
  | keep | clear | bump
deriving DecidableEq, Fintype

def Motion.apply : Motion→ℕ→ℕ
  | .keep,n=>n | .clear,_=>0 | .bump,n=>n+1

def carry (high : Fin k→Bool) (i : Fin k) := decide (∀j,j<i→high j=true)
def motion (high : Fin k→Bool) (i : Fin k) : Motion :=
  if carry high i then (if high i then .clear else .bump) else .keep

def finished (high : Fin k→Bool) := decide (∀i,high i=true)

def upper (p : Coord k m) (i : Fin k) : Bool := p i==Fin.last (m+1)
def lower (p : Coord k m) (i : Fin k) : Bool := p i==0

private theorem carry_succ (h : Fin (k+1)→Bool) (i : Fin k) :
    carry h i.succ=(h 0 && carry (Fin.tail h) i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [carry,decide_eq_true_eq,Bool.and_eq_true,Fin.forall_fin_succ,
    show (0 : Fin (k+1)) < i.succ from Nat.zero_lt_succ _,Fin.succ_lt_succ_iff,true_implies,Fin.tail]

def after (p : Coord k m) (i : Fin k) : Fin (m+2) :=
  ⟨(motion (upper p) i).apply (p i).val,by
    unfold motion
    split
    · split
      · simp [Motion.apply]
      · rename_i notHigh
        have ne : p i ≠ Fin.last (m+1) := fun eq=>notHigh (by simp [upper,eq])
        have val : (p i).val≠m+1 := fun h=>ne (Fin.ext h)
        have cap:=(p i).isLt
        simp [Motion.apply]; omega
    · exact (p i).isLt⟩

private theorem after_zero (p : Coord (k+1) m) : (after p 0).val=
    if p 0=Fin.last (m+1) then 0 else (p 0).val+1 := by
  by_cases eq : p 0=Fin.last (m+1) <;> simp [after,motion,carry,upper,eq,Motion.apply]

private theorem tail_after (p : Coord (k+1) m) :
    Fin.tail (after p)=if p 0=Fin.last (m+1) then after (Fin.tail p) else Fin.tail p := by
  funext i
  apply Fin.ext
  have tail : Fin.tail (upper p)=upper (Fin.tail p) := rfl
  by_cases eq : p 0=Fin.last (m+1)
  · simp only [if_pos eq]
    change (motion (upper p) i.succ).apply _=(motion (upper (Fin.tail p)) i).apply _
    rw [motion,carry_succ,tail,show upper p 0=true from by simp [upper,eq]]
    rfl
  · simp only [if_neg eq]
    change (motion (upper p) i.succ).apply _=_
    rw [motion,carry_succ,show upper p 0=false from by simp [upper,eq]]
    rfl

private theorem finished_succ (p : Coord (k+1) m) :
    finished (upper p)=(upper p 0 && finished (upper (Fin.tail p))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [finished,Bool.and_eq_true,decide_eq_true_eq,Fin.forall_fin_succ,upper,Fin.tail]

theorem advance_number (p : Coord k m) :
    ((number m k) (after p)).val+(if finished (upper p) then volume k m else 0)=
      ((number m k) p).val+1 := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [number_val,number_val,after_zero,tail_after,finished_succ]
    have tail:=ih (Fin.tail p)
    by_cases h : p 0=Fin.last (m+1)
    · simp only [if_pos h,show upper p 0=true from by simp [upper,h],Bool.true_and,h,Fin.val_last]
      cases done_ : finished (upper (Fin.tail p))
      · simp [done_] at tail ⊢
        rw [tail,Nat.add_mul]; omega
      · simp [done_] at tail ⊢
        have lifted:=congrArg (·*(m+2)) tail
        simpa [volume,pow_succ,Nat.add_mul,Nat.add_assoc] using lifted
    · simp [h,upper,Nat.add_assoc]

/-- With no wrap the counter increments the physical address by one. On
wrap the old tuple was the last tuple in the full box. -/
theorem advance_cases (p : Coord k m) :
    (finished (upper p)=false → ((number m k) (after p)).val=((number m k) p).val+1) ∧
    (finished (upper p)=true → ((number m k) p).val+1=volume k m) := by
  have eq:=advance_number p
  have cap:=((number m k) p).isLt
  constructor <;> intro h <;> simp [h] at eq <;> omega

theorem zero_number (m k : ℕ) : ((number m k) (fun _=>0)).val=0 := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [number_val]; change _*(m+2)+0=0; simpa using ih

abbrev Square (k : ℕ) (A : Type) := Option (Tags k × (A × A))

def tags (low high : Fin k→Bool) : Tags k := fun z=>if z.2 then high z.1 else low z.1

def square (D : Device (d+1) A) (low high : Fin (d+1)→Bool) (mark : Mark) : Square (d+1) A :=
  let flags:=tags low high
  let a:=D.load flags (if (List.finRange d).all (fun i=>low i.succ) then mark else .blank)
  if (List.finRange (d+1)).any (fun i=>low i || high i) then some (flags,a,a) else none

def entry (D : Device (d+1) A) (x w : Word) (p : Coord (d+1) m) : Square (d+1) A :=
  (site? p).map (fun s=>(walls s.val,load D x w s,load D x w s))

theorem entry_value (D : Device (d+1) A) (x w : Word) (p : Coord (d+1) m) :
    square D (lower p) (upper p) (layout x w (p 0).val)=entry D x w p := by
  unfold square entry site?
  change (if exposed p then _ else _) = _
  split <;> rfl

end PhysicalPnp.ShellGridWriter
