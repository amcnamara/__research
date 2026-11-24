import PhysicalPnp.QuantumCausalCircuit

/-! Move a bit left along a line with a reversible two-bit operation per
edge. The operation on crossing a designated site saves the parity with
the bit there. This is a computational-basis schedule for an explicitly
local quantum circuit. -/

namespace PhysicalPnp.QuantumCausalRouting

private def accumulate (p : Bool×Bool) : Bool×Bool := (p.1 ^^ p.2,p.2)

private theorem accumulate_twice (p : Bool×Bool) : accumulate (accumulate p)=p := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> rfl

def gate (mix : Bool) : Bool×Bool ≃ Bool×Bool :=
  if mix then ⟨accumulate,accumulate,accumulate_twice,accumulate_twice⟩ else Equiv.prodComm Bool Bool

/-- The two changed sites correspond to the two components of the gate. -/
def edge (a i j : Fin L) (x : Fin L→Bool) : Fin L→Bool :=
  let p := gate (decide (i=a)) (x i,x j)
  Function.update (Function.update x i p.1) j p.2

theorem left (a i j : Fin L) (distinct : i≠j) (x : Fin L→Bool) :
    edge a i j x i = if i=a then x i ^^ x j else x j := by
  simp only [edge,Function.update_of_ne distinct,Function.update_self]
  by_cases h : i=a <;> simp [gate,accumulate,h]

theorem other (a i j h : Fin L) (leftOff : h≠i) (rightOff : h≠j) (x : Fin L→Bool) :
    edge a i j x h=x h := by simp [edge,Function.update_of_ne rightOff,Function.update_of_ne leftOff]

def move (a : Fin L) : (r : ℕ) → (r < L) → (Fin L→Bool) → (Fin L→Bool)
  | 0,_,x=>x
  | r+1,h,x=>move a r (by omega) (edge a ⟨r,by omega⟩ ⟨r+1,h⟩ x)

theorem arrives (a : Fin L) (r : ℕ) (h : r<L) (x : Fin L→Bool) :
    move a r h x ⟨0,by omega⟩ = ((if a.val<r then x a else false) ^^ x ⟨r,h⟩) := by
  induction r generalizing x with
  | zero => simp [move]
  | succ r ih =>
    let i : Fin L := ⟨r,by omega⟩
    let j : Fin L := ⟨r+1,h⟩
    have distinct : i≠j := by intro eq; have := congrArg Fin.val eq; dsimp [i,j] at this; omega
    change move a r _ (edge a i j x) _=_
    rw [ih,left a i j distinct]
    by_cases before : a.val<r
    · have ia : i≠a := by intro eq; have := congrArg Fin.val eq; dsimp [i] at this; omega
      have ja : a≠j := by intro eq; have := congrArg Fin.val eq; dsimp [j] at this; omega
      rw [if_pos before,if_neg ia,other a i j a ia.symm ja,if_pos (by omega)]
    · by_cases atSite : a.val=r
      · have ia : i=a := Fin.ext atSite.symm
        simp only [if_neg before,if_pos ia,if_pos (show a.val<r+1 by omega),Bool.false_xor]
        rw [ia]
      · have ia : i≠a := fun eq=>atSite (congrArg Fin.val eq).symm
        simp only [if_neg before,if_neg ia,if_neg (show ¬a.val<r+1 by omega)]
        rfl

end PhysicalPnp.QuantumCausalRouting
