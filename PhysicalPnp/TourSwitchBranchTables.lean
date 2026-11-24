import PhysicalPnp.TourSwitchMerge

/-! Dense tables for composing large successor switches. A witness gives
one decision per large factor, an ordered list of selected two-source
switches, and the actual successor of every vertex. -/
namespace PhysicalPnp.TourSwitchBranch
open Equiv
open TourSwitchMerge

def transposition (e : Pair n) : Permutation n := Equiv.swap e.1 e.2

theorem applyPairs_product (p : Permutation n) (s : List (Pair n)) :
    applyPairs p s=p*(s.map transposition).prod := by
  induction s generalizing p with
  | nil=>simp [applyPairs]
  | cons e es ih=>
    change applyPairs (switch p e) es=_
    rw [ih]
    simp [switch,transposition,mul_assoc]

def compose (v factor : Table n) : Table n :=
  Vector.ofFn (fun i=>v.get (factor.get i))

theorem compose_stores {p q : Permutation n} {v w : Table n}
    (hp : Stores v p) (hq : Stores w q) : Stores (compose v w) (p*q) := by
  intro i
  have cell : (compose v w).get i=v.get (w.get i) := by simp [compose,Vector.get]
  rw [cell,hq i,hp]
  rfl

def select : List Bool→List α→List α
  | false::bs,_::xs=>select bs xs
  | true::bs,x::xs=>x::select bs xs
  | _,_=>[]

theorem select_sublist (bs : List Bool) (xs : List α) : (select bs xs).Sublist xs := by
  induction bs generalizing xs with
  | nil=>cases xs <;> exact List.nil_sublist _
  | cons b bs ih=>
    cases xs with
    | nil=>cases b <;> exact .slnil
    | cons x xs=>cases b
                 · exact (ih xs).cons x
                 · exact (ih xs).cons₂ x

structure Witness (n : ℕ) where
  flags : List Bool
  small : List (Pair n)
  next : Table n
deriving Repr

def candidate (p : Permutation n) (large : List (Permutation n)) (w : Witness n) : Permutation n :=
  (p*(select w.flags large).prod)*(w.small.map transposition).prod

structure Valid (p : Permutation n) (large : List (Permutation n)) (small : List (Pair n))
    (w : Witness n) : Prop where
  arity : w.flags.length=large.length
  available : w.small.Sublist small
  stored : Stores w.next (candidate p large w)
  tour : (candidate p large w).IsCycleOn Set.univ

def leaf (v : Table n) (small : List (Pair n)) : Meter (Option (Witness n)) :=
  let out:=merge v small
  let test:=check out.table
  ⟨if test.value then some ⟨[],out.chosen,out.table⟩ else none,out.work+test.work+3⟩

theorem leaf_sound (v : Table n) (p : Permutation n) (stored : Stores v p) (small : List (Pair n))
    (w : Witness n) (found : (leaf v small).value=some w) : Valid p [] small w := by
  have info:=summary v p stored small
  cases yes : (check (merge v small).table).value with
  | false=>simp [leaf,yes] at found
  | true=>
    obtain rfl : (⟨[],(merge v small).chosen,(merge v small).table⟩ : Witness n)=w :=
      by simpa [leaf,yes] using found
    have tour:=(check_spec _ _ info.stored).1 yes
    rw [applyPairs_product] at tour
    have rep:=info.stored
    rw [applyPairs_product] at rep
    exact ⟨rfl,info.choices,by simpa [candidate,select] using rep,
      by simpa [candidate,select] using tour⟩

theorem leaf_complete (v : Table n) (p : Permutation n) (stored : Stores v p)
    (small s : List (Pair n)) (sub : s.Sublist small)
    (cycle : (p*(s.map transposition).prod).IsCycleOn Set.univ) : (leaf v small).value.isSome=true := by
  have eq : v=initial p := Vector.ext (fun i hi=>(stored ⟨i,hi⟩).trans ((initial_stores p ⟨i,hi⟩).symm))
  subst v
  have yes:=(complete p small).2 ⟨s,sub,applyPairs_product p s ▸ cycle⟩
  change (if _ then some _ else none).isSome=true
  unfold solve report at yes
  split <;> simp_all

def leafBound (n m : ℕ) := (6*n+6)*m+(2*n+3)*n+n+7

theorem leaf_work (v : Table n) (small : List (Pair n)) :
    (leaf v small).work≤leafBound n small.length := by
  have first:=merge_work v small
  have last:=check_work (merge v small).table
  change (merge v small).work+(check (merge v small).table).work+3≤_
  unfold leafBound
  omega

end PhysicalPnp.TourSwitchBranch
