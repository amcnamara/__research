import SafeFindCopy

namespace SafeFind.Longest
open Machine Raw

def timing : Bound := 2 * Bound.arg + 2
def ban (e : Edge) : Ban := (e,true,true)
def first : Rule := reader transmit fixed timing

theorem startPair (z : Word) : tick fixed (7,[],true::z)=(8,[],z) := rfl

theorem copyPair (e : Edge) (z : Word) :
    exec ((serialize e).length+1) (7,[],true::(serialize e++z))=
      (10,(serialize e).reverse,z) := by
  obtain ⟨i,j⟩ := e
  rw [exec,startPair,put_pair,List.length_append,List.append_assoc,join,(capture ..).1,
    (capture ..).2,List.append_nil,List.reverse_append]

theorem scanning (n : ℕ) (h : History) (e : Edge) (z : Word) :
    let w := serialize n ++ (serialize h ++ (true :: (serialize e ++ z)))
    Machine.call fixed timing w = serialize (ban e) := by
  intro w
  let k := (n+1)+(serialize h).length+((serialize e).length+1)+(z.length+1)+
    ((serialize e).length+1)
  have cap : k≤timing.eval w.length := by
    unfold k w
    change _≤2*(_ : Word).length+2
    simp only [List.length_append,List.length_cons]
    have sz : (serialize n).length=n+1 := by simp [put_num,digits]
    omega
  have correct : Machine.run fixed w k=(0,[],serialize (ban e)) := by
    unfold k w
    rw [acts,load,join,join _ (z.length+1),join _ ((serialize e).length+1),
      join (n+1) (serialize h).length,(skip ..).1,skipHistory,copyPair,discard]
    have put := restore (serialize e).reverse true [true]
    rw [List.length_reverse,List.reverse_reverse] at put
    exact put
  rw [response _ _ _ cap (by rw [correct]),correct]

theorem first_reply (p : Source) (h : History) (e : Edge) (b : Shelf) (r : Bank)
    (g : Graph) (ok : Valid p.1 e) :
    first (p,h,(e,b)::r,g)=[ban e] := by
  let q : Query := (p,h,(e,b)::r,g)
  let z := serialize b ++ (serialize r ++ serialize (inventory q).2.2.2)
  have layout : transmit q=serialize p.1 ++ (serialize h ++ (true::(serialize e ++ z))) := by
    change serialize (p.1,h,(e,b)::r,(inventory q).2.2.2)=_
    simp only [put_pair,put_cons,List.cons_append,List.append_assoc,z]
  change parse p.1 (Machine.call fixed timing (transmit q))=_
  rw [layout,scanning,parse_ok ok]

#print axioms first_reply
end SafeFind.Longest
