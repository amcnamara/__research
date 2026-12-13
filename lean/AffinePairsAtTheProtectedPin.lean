/-! Ordered-mask comparisons on the four-slot binary cubic chart. -/
namespace AffinePairsAtTheProtectedPin

variable {I : Type}

def add (x y : I → Bool) : I → Bool := fun i => x i ^^ y i

def keeps (x step d : I → Bool) : Prop :=
  (add x d = x ∧ add (add x step) d = add x step) ∨
  (add x d = add x step ∧ add (add x step) d = x)

theorem unchanged {x step d : I → Bool} (h : keeps x step d)
    (hd : d ≠ fun _ => false) : d = step := by
  rcases h with ⟨h,_⟩|⟨h,_⟩
  · exfalso
    apply hd
    funext i
    exact (show ∀ a b : Bool, (a ^^ b) = a → b = false by decide) (x i) (d i) (congrFun h i)
  · funext i
    exact (show ∀ a b c : Bool, (a ^^ b) = (a ^^ c) → b = c by decide) (x i) (d i) (step i) (congrFun h i)

theorem ambiguous {x y z a b c d : I → Bool} (hd : d ≠ fun _ => false)
    (h22 : keeps x c d) (h23 : keeps y (add c b) d) (h33 : keeps z (add c a) d) :
    d = c ∧ a = (fun _ => false) ∧ b = (fun _ => false) := by
  have hc := unchanged h22 hd
  have h : ∀ p q : Bool, p = (p ^^ q) → q = false := by decide
  exact ⟨hc, funext fun i => h (c i) (a i) (congrFun (hc.symm.trans (unchanged h33 hd)) i),
             funext fun i => h (c i) (b i) (congrFun (hc.symm.trans (unchanged h23 hd)) i)⟩

-- With the first two slots zero, the third multiplies 122,212,221
-- and the fourth multiplies 222. Count the true repeated cells.
def entry (c d : Bool) (i j k : Nat) : Bool :=
  let lo := fun n : Nat => n.testBit 0
  let hi := fun n : Nat => n.testBit 1
  (c && ((lo i && hi j && hi k) ^^ (hi i && lo j && hi k) ^^ (hi i && hi j && lo k)))
     ^^ (d && hi i && hi j && hi k)

def charge (c d : Bool) : Nat :=
  ([1,2,3].flatMap fun i => (List.range 4).flatMap fun j =>
    (List.range 4).map fun k => (entry c d i j k).toNat).sum

set_option maxRecDepth 2048 in
theorem bound : ∀ c d, charge c d ≤ 16 := by decide

theorem unprotected (c d : Bool) (k extra : Nat) (h : 2*extra ≤ k) :
    charge c d * k + extra ≤ 17*k := by
  have := Nat.mul_le_mul_right k (bound c d)
  omega

#print axioms ambiguous
#print axioms unprotected
end AffinePairsAtTheProtectedPin
