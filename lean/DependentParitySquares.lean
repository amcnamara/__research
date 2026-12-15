/- The four implication products admit a section simultaneous across all
   occurrences of the same sign. The projection makes no equality assumption. -/
namespace DependentParitySquares

def square (x h y a : Bool) : Bool :=
  (!(x || h) || (y == a)) && (!(y || a) || (x == h))

def triangle (x y z h i j u v w : Bool) : Bool :=
  square x h u w && square y i v (!w) && square z j u v

theorem sectionLaw (h i j : Bool) :
    triangle h i j h i j ((!h) && i) i false = !(h && i && j) := by
  revert h i j
  decide

theorem projectionLaw (x y z h i j u v w : Bool) :
    triangle x y z h i j u v w = true → (h && i && j) = false := by
  revert x y z h i j u v w
  decide

theorem redundancy (x h y a : Bool) :
    ((x && (y ^^ a)) ^^ (h && (y ^^ a)) ^^
      (y && (x ^^ h)) ^^ (a && (x ^^ h))) = false := by
  revert x h y a
  decide

#print axioms sectionLaw
#print axioms projectionLaw
#print axioms redundancy
end DependentParitySquares
