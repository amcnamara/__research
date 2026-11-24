import PhysicalPnp.Machine
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FinCases

/-! Row-major coordinates and the two ports of each Cartesian axis on the
boundary of a finite box. Axis zero varies fastest. Numbering is calculated
from the public dimensions without a graph directory. -/
namespace PhysicalPnp.ShellSerial

abbrev Coord (d m : ℕ) := Fin d → Fin (m+2)
def Interior (p : Coord d m) := ∀i,0<(p i).val ∧ (p i).val≤m
abbrev Site (d m : ℕ) := {p : Coord d m // ¬Interior p}
abbrev Port (d : ℕ) := Fin d × Bool

def volume (d m : ℕ) := (m+2)^d

/-- Little-endian base-(m+2) representation, including the zero-dimensional
box. The numerical product permutation is quotient and remainder. -/
def number (m : ℕ) : (d : ℕ) → Coord d m ≃ Fin (volume d m)
  | 0 => ⟨fun _=>⟨0,by simp [volume]⟩,fun _=>Fin.elim0,fun _=>Subsingleton.elim _ _,
      fun i=>Fin.ext (by change 0=i.val; have hi : i.val<1 := i.isLt; omega)⟩
  | d+1 => (Fin.consEquiv (fun _ : Fin (d+1)=>Fin (m+2))).symm |>.trans
      (Equiv.prodComm _ _) |>.trans ((number m d).prodCongr (Equiv.refl _)) |>.trans finProdFinEquiv |>.trans
      (finCongr (by simp [volume,pow_succ]))

theorem number_val (p : Coord (d+1) m) :
    ((number m (d+1)) p).val=((number m d) (Fin.tail p)).val*(m+2)+(p 0).val := by
  simp [number,Fin.consEquiv,finProdFinEquiv,finCongr,Nat.add_comm,Nat.mul_comm]

theorem coordinates (i : Fin (volume d m)) : number m d ((number m d).symm i)=i := (number m d).apply_symm_apply _
theorem address (p : Coord d m) : (number m d).symm (number m d p)=p := (number m d).symm_apply_apply _

/-- A scan of d coordinates decides whether a position is an actual site. -/
def exposed (p : Coord d m) : Bool :=
  (List.finRange d).any fun i=>p i==0 || p i==Fin.last (m+1)

theorem exposed_iff (p : Coord d m) : exposed p=true ↔ ¬Interior p := by
  simp only [exposed,List.any_eq_true,List.mem_finRange,true_and,Bool.or_eq_true,beq_iff_eq,Interior]
  constructor
  · rintro ⟨i,eq|eq⟩ h
    · have a := (h i).1; rw [eq] at a; exact Nat.not_lt_zero _ a
    · have a := (h i).2; rw [eq] at a; exact Nat.not_succ_le_self _ a
  · intro h
    by_contra fail
    push_neg at fail
    apply h
    intro i
    have first := (fail i).1
    have last := (fail i).2
    have pos : (p i).val≠0 := fun eq=>first (Fin.ext eq)
    have high : (p i).val≠m+1 := fun eq=>last (Fin.ext eq)
    have room := (p i).isLt
    omega

def site? (p : Coord d m) : Option (Site d m) :=
  if h:exposed p=true then some ⟨p,(exposed_iff p).mp h⟩ else none

@[simp] theorem site_on (p : Site d m) : site? p.val=some p := by simp [site?,(exposed_iff _).mpr p.property]

def shift (p : Coord d m) (z : Port d) : Option (Coord d m) :=
  let i:=z.1
  let v:=(p i).val
  if z.2 then
    if h:v+1<m+2 then some (Function.update p i ⟨v+1,h⟩) else none
  else if h:0<v then some (Function.update p i ⟨v-1,by have := (p i).isLt; dsimp [v]; omega⟩) else none

def neighbor (p : Site d m) (z : Port d) : Option (Site d m) := (shift p.val z).bind site?

/-- Direction false decrements the selected coordinate, true increments it. -/
theorem shift_iff (p q : Coord d m) (z : Port d) :
    shift p z=some q ↔
      (if z.2 then (q z.1).val=(p z.1).val+1 else (q z.1).val+1=(p z.1).val) ∧
      ∀j,j≠z.1 → q j=p j := by
  rcases z with ⟨i,b⟩
  cases b <;> simp only [shift,Bool.false_eq_true,if_false,if_true]
  · split
    · rename_i pos
      constructor
      · rintro ⟨rfl⟩
        exact ⟨by simp; omega,fun j ne=>Function.update_of_ne ne ..⟩
      · rintro ⟨h,others⟩
        congr 1
        funext j
        by_cases eq:j=i
        · subst j; apply Fin.ext; simp; omega
        · rw [Function.update_of_ne eq,others _ eq]
    · rename_i off
      have := (q i).val
      simp only [reduceCtorEq,false_iff,not_and]
      omega
  · split
    · rename_i room
      constructor
      · rintro ⟨rfl⟩
        exact ⟨by simp,fun j ne=>Function.update_of_ne ne ..⟩
      · rintro ⟨h,others⟩
        congr 1
        funext j
        by_cases eq:j=i
        · subst j; apply Fin.ext; simpa using h.symm
        · rw [Function.update_of_ne eq,others _ eq]
    · rename_i off
      have := (q i).isLt
      simp only [reduceCtorEq,false_iff,not_and]
      omega

theorem neighbor_iff (p q : Site d m) (z : Port d) : neighbor p z=some q ↔ shift p.val z=some q.val := by
  constructor
  · intro h
    obtain ⟨v,av,hit⟩:=Option.bind_eq_some_iff.mp h
    unfold site? at hit
    split at hit
    · have same:=congrArg Subtype.val (Option.some.inj hit)
      exact av.trans (congrArg some same)
    · contradiction
  · intro h; simp only [neighbor,h,Option.bind_some]; exact site_on q

/-- The device has no missing planar adjacencies, self-edges, or shortcuts. -/
theorem adjacency (p q : Site d m) :
    (∃z,neighbor p z=some q) ↔ ∃ i, Nat.dist (p.val i).val (q.val i).val=1 ∧
      ∀j,j≠i → p.val j=q.val j := by
  constructor
  · rintro ⟨⟨i,b⟩,edge⟩
    obtain ⟨one,rest⟩:=(shift_iff ..).mp ((neighbor_iff ..).mp edge)
    refine ⟨i,?_,fun j h=>(rest j h).symm⟩
    cases b <;> dsimp at one <;> unfold Nat.dist <;> omega
  · rintro ⟨i,one,rest⟩
    have alt : (q.val i).val=(p.val i).val+1 ∨ (q.val i).val+1=(p.val i).val := by unfold Nat.dist at one; omega
    rcases alt with plus|minus
    · exact ⟨(i,true),(neighbor_iff ..).mpr ((shift_iff ..).mpr ⟨plus,fun j h=>(rest j h).symm⟩)⟩
    · exact ⟨(i,false),(neighbor_iff ..).mpr ((shift_iff ..).mpr ⟨minus,fun j h=>(rest j h).symm⟩)⟩

def origin (d m : ℕ) : Site (d+1) m :=
  ⟨fun _=>0,fun h=>Nat.not_lt_zero _ (h 0).1⟩

end PhysicalPnp.ShellSerial
