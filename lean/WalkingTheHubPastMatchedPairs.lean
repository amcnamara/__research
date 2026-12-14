import Std

/- A list records disjoint pairs in an undirected graph. We track the cost
   and both replaced edges explicitly. Vertex-disjointness from the untouched
   pairs is inherited from the initial matching in the graph argument. -/
namespace WalkingTheHub
variable {V : Type} (A : V → V → Prop)

abbrev Pair (V : Type) := V × V

def legal (u a b c : V) : Prop :=
  u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
  A u a ∧ A b c ∧ A a b ∧ A u c

inductive Changes : List (Pair V) → List (Pair V) → Nat → Prop where
  | step {u a b c : V} (rest) (h : legal A u a b c) :
      Changes ((u,a)::(b,c)::rest) ((a,b)::(u,c)::rest) 1
  | keep {s t : List (Pair V)} {n : Nat} (p) :
      Changes s t n → Changes (p::s) (p::t) n
  | thenDo {s t r : List (Pair V)} {n m : Nat} :
      Changes s t n → Changes t r m → Changes s r (n+m)

def ready (u v z : V) : V → List (Pair V) → Prop
  | a, [] => legal A u a z v
  | a, (b,c)::xs => legal A u a b c ∧ ready u v z c xs

def shifted (z : V) : V → List (Pair V) → List (Pair V)
  | a, [] => [(a,z)]
  | a, (b,c)::xs => (a,b)::shifted z c xs

theorem sweep (u v z a : V) (xs : List (Pair V))
    (ok : ready A u v z a xs) :
    Changes A ((u,a)::(xs ++ [(z,v)]))
      (shifted z a xs ++ [(u,v)]) (xs.length+1) := by
  induction xs generalizing a with
  | nil => exact Changes.step [] ok
  | cons bc rest ih =>
    obtain ⟨b,c⟩ := bc
    change legal A u a b c ∧ ready A u v z c rest at ok
    have go := Changes.thenDo (Changes.step (rest ++ [(z,v)]) ok.1)
      (Changes.keep (a,b) (ih c ok.2))
    simpa only [shifted,List.length_cons,List.cons_append,
      Nat.add_comm 1 (rest.length+1)] using go

#print axioms sweep
end WalkingTheHub
