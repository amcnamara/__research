import PhysicalPnp.ShellSerialNative

namespace PhysicalPnp.ShellSerial.Native

open ShellCursor
open private selected pred once store_same from PhysicalPnp.ShellSerialNative

/-- A proof description of a partially written plane. Addresses outside the
visited prefix, including other regions of the tape, remain available. -/
def image (D : Device d A) (g : Layout d) (side : Bool) (mem : ℕ→Square d A) (k a : ℕ) :=
  if g.base ≤ a ∧ a < g.base+k then result D side (mem a) (neighbors g side mem (a-g.base)) else mem a

theorem image_zero (D : Device d A) (g : Layout d) (side : Bool) (mem : ℕ→Square d A) :
    image D g side mem 0=mem := by funext a; simp [image]

theorem image_observe (D : Device d A) (g : Layout d) (side : Bool) (mem : ℕ→Square d A) (k a : ℕ) :
    observe side (image D g side mem k a)=observe side (mem a) := by
  unfold image
  split
  · cases mem a <;> cases side <;> rfl
  · rfl

theorem image_write (D : Device d A) (g : Layout d) (side : Bool) (mem : ℕ→Square d A) (j : ℕ) :
    writeAt D g side j (image D g side mem j)=image D g side mem (j+1) := by
  have ns : neighbors g side (image D g side mem j) j=neighbors g side mem j := by
    funext z; exact image_observe .. 
  funext a
  by_cases eq:a=g.base+j
  · subst a
    simp [writeAt,ns,image,Nat.add_assoc]
  · simp only [writeAt,Function.update_of_ne eq,image]
    by_cases prior:g.base ≤ a ∧ a < g.base+j
    · simp [prior,show g.base ≤ a ∧ a <g.base+(j+1) by omega]
    · simp [prior,show ¬(g.base ≤ a ∧ a <g.base+(j+1)) by omega]

theorem forward (D : Device d A) (x w : Word) (g : Layout d) (side : Bool) (t u k : ℕ)
    (mem : ℕ→Square d A) (room : k ≤ g.length) :
    Path (program D) x w (.inl (.front side)) (bank g t u 0 mem) (k*(d*2+2))
      (.inl (.front side)) (bank g t u k (image D g side mem k)) := by
  induction k with
  | zero=>simp [image_zero]; exact .nil _ _
  | succ k ih=>
    have here:=site_visit D x w g side t u k (image D g side mem k) (by omega)
    rw [image_write] at here
    simpa only [Nat.succ_mul] using (ih (by omega)).join here

private def leftAt (j k : ℕ) (z : Fin h) := if k ≤ z.val then j else j+1

private def returning (g : Layout d) (t u j k : ℕ) (mem : ℕ→Square d A) : Bank (Reg d) (Square d A) :=
  ⟨positions g t u j (leftAt j k),mem⟩

private theorem ret_one (D : Device d A) (x w : Word) (g : Layout d) (side : Bool)
    (t u j : ℕ) (mem : ℕ→Square d A) (i : Channels d) :
    step (program D) x w (.returnTap side i.succ) (returning g t u j (i.val+1) mem) =
      (.inl (.returnTap side i.castSucc),returning g t u j i.val mem) := by
  have back : pred i.succ (Nat.zero_lt_succ _) = i := Fin.ext (by simp [pred])
  simp only [step,program,selected,Fin.val_succ,Nat.zero_lt_succ,dif_pos,back,view,store_same]
  congr 2
  funext r
  cases r with
  | tap z=>
    by_cases e:z=i
    · subst z; simp [returning,positions,leftAt,advance,Nat.add_assoc]
    · have ne : z.val ≠ i.val := fun h=>e (Fin.ext h)
      simp only [returning,positions,Function.update_of_ne (show Reg.tap z ≠ Reg.tap i by simpa using e),leftAt]
      by_cases h:i.val ≤ z.val
      · simp [h,show i.val+1 ≤ z.val by omega]
      · simp [h,show ¬i.val+1 ≤ z.val by omega]
  | _=>rfl

private theorem ret_path (D : Device d A) (x w : Word) (g : Layout d) (side : Bool)
    (t u j : ℕ) (mem : ℕ→Square d A) (k : ℕ) (h : k ≤ d*2) :
    Path (program D) x w (.inl (.returnTap side ⟨k,by omega⟩)) (returning g t u j k mem) k
      (.inl (.returnTap side 0)) (returning g t u j 0 mem) := by
  induction k with
  | zero=>exact .nil _ _
  | succ k ih=>
    apply Path.step
    have one : step (program D) x w (.returnTap side ⟨k+1,by omega⟩) (returning g t u j (k+1) mem) =
        (.inl (.returnTap side ⟨k,by omega⟩),returning g t u j k mem) :=
      ret_one D x w g side t u j mem (⟨k,by omega⟩ : Channels d)
    rw [one]
    exact ih (by omega)

private theorem rewind_site (D : Device d A) (x w : Word) (g : Layout d) (side : Bool)
    (t u j : ℕ) (mem : ℕ→Square d A) :
    Path (program D) x w (.inl (.back side)) (bank g t u (j+1) mem) (d*2+2)
      (.inl (.back side)) (bank g t u j mem) := by
  have start : Path (program D) x w (.inl (.back side)) (bank g t u (j+1) mem) 1
      (.inl (.returnTap side (Fin.last _))) (returning g t u j (d*2) mem) := by
    apply once
    simp only [step,program,selected,view,bank,positions]
    rw [if_neg (by simp)]
    apply congrArg (Prod.mk _)
    simp only [store,positions,Function.update_eq_self]
    congr 1
    funext r
    cases r with
    | tap z=>simp [positions,leftAt,Nat.not_le_of_gt z.isLt]
    | _=>simp [positions,leftAt,advance,Nat.add_assoc]
  have stop : Path (program D) x w (.inl (.returnTap side 0)) (returning g t u j 0 mem) 1
      (.inl (.back side)) (bank g t u j mem) := by
    apply once
    simp only [step,program,selected,Fin.val_zero,Nat.lt_irrefl,dif_neg,view,store_same]
    have h : leftAt (h:=d*2) j 0 = fun _=>j := by funext z; simp [leftAt]
    simp [returning,bank,h,store,advance,Function.update_eq_self]
  have all:= (start.join (ret_path D x w g side t u j mem (d*2) (le_refl _))).join stop
  convert all using 1; omega

theorem rewind (D : Device d A) (x w : Word) (g : Layout d) (side : Bool) (t u j : ℕ)
    (mem : ℕ→Square d A) :
    Path (program D) x w (.inl (.back side)) (bank g t u j mem) (j*(d*2+2))
      (.inl (.back side)) (bank g t u 0 mem) := by
  induction j with
  | zero=>simp only [Nat.zero_mul]; exact .nil _ _
  | succ j ih=>
    have p:=(rewind_site D x w g side t u j mem).join ih
    convert p using 1; rw [Nat.succ_mul,Nat.add_comm]

def roundCost (d n : ℕ) := 2*(n*(d*2+2))+3

theorem round_path (D : Device d A) (x w : Word) (g : Layout d) (side : Bool) (t u : ℕ)
    (mem : ℕ→Square d A) (more : u<t) :
    Path (program D) x w (.inl (.time side)) (bank g t u 0 mem) (roundCost d g.length)
      (.inl (.time (!side))) (bank g t (u+1) 0 (image D g side mem g.length)) := by
  have start : Path (program D) x w (.inl (.time side)) (bank g t u 0 mem) 1
      (.inl (.front side)) (bank g t (u+1) 0 mem) := by
    apply once
    simp only [step,program,selected,view,bank,positions]
    rw [if_neg (by simp; omega)]
    simp only [store,positions,Function.update_eq_self]
    congr 2
    funext r
    cases r <;> simp [positions,advance]
  let out:= image D g side mem g.length
  have turn : Path (program D) x w (.inl (.front side)) (bank g t (u+1) g.length out) 1
      (.inl (.back side)) (bank g t (u+1) g.length out) := by
    apply once
    simp [step,program,selected,view,bank,positions,store,advance,Function.update_eq_self]
  have stop : Path (program D) x w (.inl (.back side)) (bank g t (u+1) 0 out) 1
      (.inl (.time (!side))) (bank g t (u+1) 0 out) := by
    apply once
    simp [step,program,selected,view,bank,positions,store,advance,Function.update_eq_self]
  have runs:=(((start.join (forward D x w g side t (u+1) g.length mem (le_refl _))).join turn).join
    (rewind D x w g side t (u+1) g.length out)).join stop
  convert runs using 1
  dsimp only [roundCost]
  omega

theorem finish_path (D : Device d A) (x w : Word) (g : Layout d) (side : Bool) (t : ℕ)
    (mem : ℕ→Square d A) :
    Path (program D) x w (.inl (.time side)) (bank g t t 0 mem) 2
      (.inr (((observe side (mem g.base)).map D.read).getD false)) (bank g t t 0 mem) := by
  have go : Path (program D) x w (.inl (.time side)) (bank g t t 0 mem) 1
      (.inl (.output side)) (bank g t t 0 mem) := by
    apply once; simp [step,program,selected,view,bank,positions,store,advance,Function.update_eq_self]
  have out : Path (program D) x w (.inl (.output side)) (bank g t t 0 mem) 1
      (.inr (((observe side (mem g.base)).map D.read).getD false)) (bank g t t 0 mem) := by
    apply once; simp [step,program,selected,view,bank,positions,store,advance,Function.update_eq_self]
  exact go.join out

end PhysicalPnp.ShellSerial.Native
