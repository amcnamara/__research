import Std

namespace FourTokenReroute

/-- b is the smaller loss. Every one of k-1 senders has at least k-b-5
    arcs into k-2 eligible targets. A maximum indegree reaches k-b-4. -/
theorem maxIncoming (k a b h : Nat) (order : b ≤ a) (budget : a+b+8 ≤ k)
    (arcs : (k-1)*(k-b-5) ≤ (k-2)*h) : k-b-4 ≤ h := by
  apply Classical.byContradiction
  intro low
  have h1 : h ≤ k-b-5 := by omega
  have h2 : (k-2)*h ≤ (k-2)*(k-b-5) := Nat.mul_le_mul_left _ h1
  have h3 : (k-2)*(k-b-5) < (k-1)*(k-b-5) := by
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact (Nat.not_lt_of_ge (Nat.le_trans arcs h2)) h3

theorem room (k a b h : Nat) (order : b ≤ a) (budget : a+b+8 ≤ k)
    (high : k-b-4 ≤ h) : 2 + (a+2) + (b+2) + 1 < k ∧ 1+(b+2) < h := by
  omega

/-- Slots in order t,i,j,l. Positive permutation j,t,l,i and
    negative permutation t,j,i,l spend exactly the old occupied sets. -/
theorem occupied {X Y : Type} (a x c e : X) (b y d f : Y) :
    List.Perm [a,x,c,e] [c,a,e,x] ∧ List.Perm [b,y,d,f] [b,d,y,f] := by
  constructor
  · exact (List.Perm.cons a (List.Perm.swap c x [e])).trans
        ((List.Perm.swap c a [x,e]).trans
         (List.Perm.cons c (List.Perm.cons a (List.Perm.swap e x []))))
  · exact List.Perm.cons b (List.Perm.swap d y [f])

#print axioms maxIncoming
#print axioms room
#print axioms occupied
end FourTokenReroute
