import PhysicalPnp.ShellSerial
import Mathlib.Tactic.Ring

/-! Exact tape displacement of every legal port, including seams of the
enumeration. Crossing a wall yields no neighbor even if the next serialized
slot happens to be a different real shell site. -/
namespace PhysicalPnp.ShellSerial

theorem unit_rank (p q : Coord d m) (i : Fin d) (up : (q i).val=(p i).val+1)
    (other : ∀j,j≠i → q j=p j) :
    (number m d q).val=(number m d p).val+(m+2)^i.val := by
  induction d with
  | zero=>exact Fin.elim0 i
  | succ d ih=>
    rw [number_val,number_val]
    refine Fin.cases ?_ (fun z=>?_) i up other
    · intro one agree
      have eq : Fin.tail q=Fin.tail p :=
        funext (fun j=>agree j.succ (Fin.succ_ne_zero j))
      rw [eq,one]; simp [Nat.add_assoc]
    · intro one agree
      have eq : q 0=p 0 := agree 0 (Fin.succ_ne_zero _).symm
      have ih':=ih (Fin.tail p) (Fin.tail q) z one (fun j diff=>agree j.succ (Fin.succ_inj.not.mpr diff))
      rw [ih',eq,Fin.val_succ,pow_succ]
      ring

def stride (m : ℕ) (z : Port d) := (m+2)^z.1.val

theorem neighbor_rank (p q : Site d m) (z : Port d) (h : neighbor p z=some q) :
    if z.2 then (number m d q.val).val=(number m d p.val).val+stride m z
    else (number m d q.val).val+stride m z=(number m d p.val).val := by
  obtain ⟨step,diff⟩:=(shift_iff ..).mp ((neighbor_iff ..).mp h)
  rcases z with ⟨i,b⟩
  cases b with
  | false=>exact (unit_rank q.val p.val i step.symm (fun j ne=>(diff j ne).symm)).symm
  | true=>exact unit_rank p.val q.val i step diff

theorem clear_shift (p : Coord d m) (z : Port d) :
    (shift p z).isSome = !walls p z := by
  rcases z with ⟨i,b⟩
  cases b <;> simp only [shift,walls,Bool.false_eq_true,if_false,if_true]
  · split
    · rename_i yes
      have ne : p i ≠ 0 := fun eq=>by rw [eq] at yes; exact Nat.lt_irrefl _ yes
      simp [ne]
    · rename_i no
      have eq : p i=0 := Fin.ext (by change (p i).val=0; omega)
      simp [eq]
  · split
    · rename_i yes
      have ne : p i ≠ Fin.last (m+1) := fun eq=>by rw [eq] at yes; exact Nat.lt_irrefl _ yes
      simp [ne]
    · rename_i no
      have eq : p i=Fin.last (m+1) := Fin.ext (by have := (p i).isLt; simp; omega)
      simp [eq]

theorem shifted_rank (p q : Coord d m) (z : Port d) (h : shift p z=some q) :
    if z.2 then (number m d q).val=(number m d p).val+stride m z
    else (number m d q).val+stride m z=(number m d p).val := by
  obtain ⟨step,diff⟩:=(shift_iff ..).mp h
  rcases z with ⟨i,b⟩
  cases b with
  | false=>exact (unit_rank q p i step.symm (fun j ne=>(diff j ne).symm)).symm
  | true=>exact unit_rank p q i step diff

theorem stride_le_volume (m : ℕ) (z : Port d) : stride m z ≤ volume d m :=
  Nat.pow_le_pow_right (by omega) (Nat.le_of_lt z.1.isLt)

theorem number_origin (d m : ℕ) : (number m (d+1) (origin d m).val).val=0 := by
  have zero : ∀d,(number m d (fun _=>0)).val=0 := by
    intro d
    induction d with
    | zero=>rfl
    | succ d ih=>rw [number_val]; simpa [Fin.tail] using congrArg (fun k=>k*(m+2)) ih
  exact zero _

end PhysicalPnp.ShellSerial
