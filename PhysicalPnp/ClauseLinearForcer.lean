import PhysicalPnp.ClauseOccurrenceCycle

/-! The six-clause ternary forcer in section 6 of Dominik Scheder,
*Unsatisfiable Linear k-CNFs Exist, for every k*, https://arxiv.org/abs/0708.2336.
We implement its truth table and a deterministic extension of each allowed
setting of the three external literals. -/

namespace PhysicalPnp.ClauseLinearForcer

open Std.Sat (CNF)

abbrev Name := Fin 3 ⊕ Fin 4

def port : Fin 6→Fin 3 := ![0,1,0,1,2,2]
def first : Fin 6→Fin 4×Bool := ![(0,false),(1,false),(2,false),(3,false),(0,true),(1,false)]
def second : Fin 6→Fin 4×Bool := ![(1,true),(2,true),(3,true),(0,true),(2,true),(3,false)]

def row (sign : Fin 3→Bool) (j : Fin 6) : CNF.Clause Name :=
  [(.inl (port j),sign (port j)),(.inr (first j).1,(first j).2),(.inr (second j).1,(second j).2)]

def formula (sign : Fin 3→Bool) : CNF Name := List.ofFn (row sign)
def allowed (sign x : Fin 3→Bool) := (List.finRange 3).any (fun t=>x t==sign t)

def privateBits (truth : Fin 3→Bool) : Fin 4→Bool :=
  if truth 2 then fun _=>false else if truth 0 then ![true,false,false,false] else ![true,true,false,false]

def fill (sign x : Fin 3→Bool) : Name→Bool := Sum.elim x (privateBits (fun t=>x t==sign t))

theorem lift_ok : ∀(s x : Fin 3→Bool),(formula s).eval (fill s x)=allowed s x := by decide +kernel

theorem project_ok : ∀(s : Fin 3→Bool) (x : Name→Bool),
    (formula s).eval x=true → allowed s (x∘Sum.inl)=true := by decide +kernel

theorem exact_extension (s x : Fin 3→Bool) : (∃y : Fin 4→Bool,(formula s).eval (Sum.elim x y)=true) ↔
    allowed s x=true :=
  ⟨fun ⟨y,h⟩=>project_ok s (Sum.elim x y) h,fun h=>⟨_,(lift_ok s x).trans h⟩⟩

end PhysicalPnp.ClauseLinearForcer
