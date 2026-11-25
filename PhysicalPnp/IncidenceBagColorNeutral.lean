import PhysicalPnp.IncidenceBagColorSATWitness

/-! Fix which helper in every clause triangle belongs to the reference
neutral color. Exactly one of the two Boolean inputs is then copied to the
output. A whole clause checks the last literal selected by its helper bits. -/
namespace PhysicalPnp.IncidenceBag.Color.SAT.Neutral

open Std.Sat

def route (take previous value : Bool) := if take then value else previous

def helper (take z : Bool) : Palette × Palette :=
  if take then (2,bitColor (!z)) else (bitColor (!z),2)

theorem cell_exact (x y z take : Bool) :
    (∃ u v : Palette,Fits (bitColor x) (bitColor y) (bitColor z) u v ∧ (u == 2)=take) ↔
      z=route take x y := by
  unfold Fits
  cases x <;> cases y <;> cases z <;> cases take <;> decide

theorem placed (x y take : Bool) :
    let z:=route take x y
    Fits (bitColor x) (bitColor y) (bitColor z) (helper take z).1 (helper take z).2 ∧
      ((helper take z).1 == 2)=take := by
  unfold Fits
  cases x <;> cases y <;> cases take <;> decide

def carryValue (c : CNF.Clause (Fin n)) (a : Bits n) (take : Fin c.length → Bool) :
    Fin (c.length+1) → Bool :=
  Fin.induction false (fun j prev => route (take j) prev (a (c.get j).1 == (c.get j).2))

@[simp] theorem carry_zero (c : CNF.Clause (Fin n)) (a : Bits n) (take : Bits c.length) :
    carryValue c a take 0=false := rfl

@[simp] theorem carry_succ (c : CNF.Clause (Fin n)) (a : Bits n) (take : Bits c.length)
    (j : Fin c.length) : carryValue c a take j.succ =
      route (take j) (carryValue c a take j.castSucc) (a (c.get j).1 == (c.get j).2) := rfl

private def states (c : CNF.Clause (Fin n)) (a : Bits n) (take : Fin c.length → Bool) :
    Local c.length → Palette := Sum.elim (bitColor ∘ carryValue c a take) (fun (j,port) =>
      let h:=helper (take j) (carryValue c a take j.succ)
      if port=0 then h.1 else h.2)

def Admits (c : CNF.Clause (Fin n)) (a : Bits n) (take : Bits c.length) :=
  ∃ h : Local c.length → Palette, Proper (rowLinks c) (Sum.elim (commonColor a) h) ∧
    ∀ j : Fin c.length,(h (.inr (j,0)) == 2)=take j

private theorem binary (z : Palette) (h : z≠2) : bitColor (z==1)=z := by
  revert h
  fin_cases z <;> decide

theorem row_exact (c : CNF.Clause (Fin n)) (a : Bits n) (take : Bits c.length) :
    Admits c a take ↔ carryValue c a take (Fin.last c.length)=true := by
  constructor
  · rintro ⟨h,proper,pins⟩
    obtain ⟨start,finish,range,each⟩:=(row_spec c _).mp proper
    let p (j : Fin (c.length+1)) := h (.inl j)
    have asBit (j) : bitColor (p j == 1)=p j := binary _ (range j)
    have follows (j : Fin (c.length+1)) : (p j==1)=carryValue c a take j := by
      induction j using Fin.induction with
      | zero => exact Bool.eq_false_iff.mpr (fun e => start (beq_iff_eq.mp e))
      | succ j ih =>
        have step : Fits (p j.castSucc) (bitColor (a (c.get j).1 == (c.get j).2)) (p j.succ)
            (h (.inr (j,0))) (h (.inr (j,1))) := by simpa only [Sum.elim_inl,literal_color] using each j
        have outcome:=(cell_exact (p j.castSucc==1) (a (c.get j).1 == (c.get j).2) (p j.succ==1) (take j)).mp
          ⟨_,_,by simpa only [asBit] using step,pins j⟩
        rw [carry_succ,←ih]
        exact outcome
    rw [←follows]
    have cap := range (Fin.last c.length)
    apply beq_iff_eq.mpr
    change p (Fin.last c.length)≠0 at finish
    change p (Fin.last c.length)≠2 at cap
    have extract : ∀ z : Palette,z≠0 → z≠2 → z=1 := by decide
    exact extract _ finish cap
  · intro yes
    refine ⟨states c a take,(row_spec c _).mpr ⟨?_,?_,?_,?_⟩,?_⟩
    · change (0 : Palette) ≠ 1
      decide
    · change bitColor (carryValue c a take (Fin.last c.length)) ≠ 0
      rw [yes]; decide
    · intro j
      change bitColor (carryValue c a take j)≠2
      cases carryValue c a take j <;> decide
    · intro j
      have ok:=(placed (carryValue c a take j.castSucc) (a (c.get j).1 == (c.get j).2) (take j)).1
      simpa [carry,aux,states] using ok
    · intro j
      have ok:=(placed (carryValue c a take j.castSucc) (a (c.get j).1 == (c.get j).2) (take j)).2
      simpa [states] using ok

private theorem first_match (c : CNF.Clause (Fin n)) (a : Bits n) (pos : Fin c.length)
    (j : Fin (c.length+1)) :
    carryValue c a (fun i => i==pos) j =
      (decide (pos.val<j.val) && (a (c.get pos).1 == (c.get pos).2)) := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [carry_succ,ih]
    by_cases eq:i=pos
    · subst pos; simp [route]
    · have ne : i.val≠pos.val := fun h => eq (Fin.ext h)
      have order : (pos.val < i.val+1) ↔ pos < i := by change _ ↔ pos.val < i.val; omega
      simp [route,eq,order]

theorem select_one (c : CNF.Clause (Fin n)) (a : Bits n) (i : Fin c.length) :
    Admits c a (fun j => j==i) ↔ a (c.get i).1=(c.get i).2 := by
  rw [row_exact,first_match]
  simp [i.isLt]

/-- For existence one designated position per clause suffices, even if a
general coloring selects many helpers. The shared variable values are
common across all the positions. Empty clauses have no candidate position. -/
theorem canonical (F : CNF (Fin n)) :
    (SAT.compile F).Three ↔ ∃ a : Bits n,∀ c∈F,∃ i : Fin c.length,Admits c a (fun j => j==i) := by
  rw [compile_iff]
  apply exists_congr
  intro a
  simp only [CNF.eval,List.all_eq_true,select_one]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro _
  rw [CNF.Clause.eval,List.any_eq_true]
  constructor
  · rintro ⟨l,mem,on⟩
    obtain ⟨i,rfl⟩:=List.mem_iff_get.mp mem
    exact ⟨i,beq_iff_eq.mp on⟩
  · rintro ⟨i,on⟩
    exact ⟨c.get i,List.get_mem ..,beq_iff_eq.mpr on⟩

end PhysicalPnp.IncidenceBag.Color.SAT.Neutral
