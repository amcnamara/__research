import QuadraticGuardSubstitution

/- At an ordinary pigeon we can derive the exact-one violation from the
   empty-row axiom and the pair conflicts. At a hole we can derive that
   violation from pair conflicts alone by adding an affine vertical port.
   PC here is the Boolean function presentation of binary dynamic PC. -/
namespace ExactOneOnTwinHoles
open BinaryPinSubstitution DoubleGuardReadout QuadraticGuardSubstitution

variable {I J : Type} {D d : Nat} {B : Poly J → Prop}

def load : List (Poly J) → Poly J
  | [] => con false
  | a :: xs => add a (load xs)

def empty : List (Poly J) → Poly J
  | [] => con true
  | a :: xs => prod (add (con true) a) (empty xs)

def one : List (Poly J) → Poly J
  | [] => con false
  | a :: xs => add (prod a (empty xs)) (prod (add (con true) a) (one xs))

def extra (xs : List (Poly J)) := add (con true) (load xs)
def violation (xs : List (Poly J)) := add (con true) (one xs)
def missing (xs : List (Poly J)) := add (extra xs) (empty xs)
def excess (xs : List (Poly J)) := add (load xs) (one xs)

def Linear (xs : List (Poly J)) := ∀ p ∈ xs, Low 1 p
def Conflicts (B : Poly J → Prop) (D : Nat) (xs : List (Poly J)) :=
  xs.Pairwise fun p q => PC B D (prod p q)

theorem lowLoad {xs : List (Poly J)} (h : Linear xs) : Low 1 (load xs) := by
  induction xs with
  | nil => exact .const _ _
  | cons a xs ih =>
    exact .sum (h a (.head _)) (ih (fun p hp => h p (.tail _ hp)))

theorem weighted {xs : List (Poly J)} {a : Poly J}
    (h : ∀ p ∈ xs, PC B D (prod a p)) : PC B D (prod a (load xs)) := by
  induction xs with
  | nil =>
    rw [show prod a (load []) = con false by
      funext z; dsimp only [prod, load, con]; cases a z <;> rfl]
    exact .zero
  | cons p xs ih =>
    rw [show prod a (load (p :: xs)) = add (prod a p) (prod a (load xs)) by
      funext z; dsimp only [prod, add, load]
      cases a z <;> cases p z <;> cases load xs z <;> rfl]
    exact .sum (h p (.head _)) (ih fun q hq => h q (.tail _ hq))

theorem reduce {xs : List (Poly J)} (lin : Linear xs) (pairs : Conflicts B D xs)
    (cap : xs.length ≤ D) :
    PC B D (missing xs) ∧ PC B D (excess xs) ∧
    Low xs.length (missing xs) ∧ Low xs.length (excess xs) := by
  induction xs with
  | nil =>
    exact ⟨.zero, .zero, .const _ false, .const _ false⟩
  | cons a xs ih =>
    rw [List.length_cons] at cap ⊢
    have la : Low 1 a := lin a (.head _)
    have ls : Linear xs := fun p hp => lin p (.tail _ hp)
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp pairs
    obtain ⟨pa, pb, da, db⟩ := ih ls tail (by omega)
    have ra : missing (a :: xs) =
        add (add (missing xs) (prod a (missing xs))) (prod a (load xs)) := by
      funext z
      dsimp only [missing, extra, empty, load, prod, add, con]
      cases a z <;> cases load xs z <;> cases empty xs z <;> rfl
    have rb : excess (a :: xs) =
        add (excess xs) (prod a (add (missing xs) (excess xs))) := by
      funext z
      dsimp only [missing, extra, excess, empty, one, load, prod, add, con]
      cases a z <;> cases load xs z <;> cases empty xs z <;> cases one xs z <;> rfl
    have dr : Low xs.length (load xs) := by
      cases xs with
      | nil => exact .const _ _
      | cons b t => exact weaken (lowLoad ls) (by simp)
    rw [ra, rb]
    exact ⟨.sum (.sum pa (multiply pa da la cap)) (weighted head),
      .sum pb (multiply (.sum pa pb) (.sum da db) la cap),
      .sum (.sum (.up da) (bound da la)) (bound dr la),
      .sum (.up db) (bound (.sum da db) la)⟩

theorem pigeon {xs : List (Poly J)} (lin : Linear xs) (pairs : Conflicts B D xs)
    (cap : xs.length ≤ D) (row : PC B D (empty xs)) :
    PC B D (violation xs) := by
  obtain ⟨p,q,_⟩ := reduce lin pairs cap
  rw [show violation xs = add (add (missing xs) (excess xs)) (empty xs) by
    funext z
    dsimp only [missing, extra, excess, violation, add, con]
    cases load xs z <;> cases one xs z <;> cases empty xs z <;> rfl]
  exact .sum (.sum p q) row

theorem hole {xs : List (Poly J)} (lin : Linear xs) (pairs : Conflicts B D xs)
    (cap : xs.length + 1 ≤ D) : PC B D (violation (extra xs :: xs)) := by
  obtain ⟨p,q,h,k⟩ := reduce lin pairs (by omega)
  have l := lowLoad lin
  have e : Low 1 (extra xs) := .sum (.const _ _) l
  rw [show violation (extra xs :: xs) =
       add (prod (extra xs) (missing xs)) (prod (load xs) (excess xs)) by
    funext z
    dsimp only [missing, extra, excess, violation, one, prod, add, con]
    cases load xs z <;> cases one xs z <;> cases empty xs z <;> rfl]
  exact .sum (multiply p h e cap) (multiply q k l cap)

#print axioms pigeon
#print axioms hole

variable {U V : Type}

def atom (i : J) : Poly J := fun x => x i
def ports (xs : List J) := xs.map atom

def clash (lists : I → List J) (p : Poly J) :=
  ∃ i a b, a ∈ lists i ∧ b ∈ lists i ∧ a ≠ b ∧ p = prod (atom a) (atom b)

/-- One edge type J, two enumerations of incident lists. -/
def source (L : U → List J) (H : V → List J) (p : Poly J) :=
  (∃ u, p = empty (ports (L u))) ∨ clash L p ∨ clash H p

abbrev Edge (J V : Type) := Sum (Bool × J) V

def horizontal (side : Bool) (xs : List J) : List (Poly (Edge J V)) :=
  xs.map fun j => atom (.inl (side,j))

def target (L : U → List J) (H : V → List J) (f : Poly (Edge J V)) :=
  (∃ side u, f = violation (horizontal side (L u))) ∨
  (∃ side v, f = violation (atom (.inr v) :: horizontal side (H v)))

def label (H : V → List J) : Edge J V → Poly J
  | .inl (_,j) => atom j
  | .inr v => extra (ports (H v))

theorem lowPort (j : J) : Low 1 (atom j) := by
  rw [show atom j = mul j (con true) by
    funext z; unfold atom mul con; cases z j <;> rfl]
  exact .step _ (.const _ _)

theorem linPorts (xs : List J) : Linear (ports xs) := by
  intro p hp
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
  exact lowPort j

theorem linLabel (H : V → List J) (e : Edge J V) : Low 1 (label H e) := by
  cases e with
  | inl p => exact lowPort p.2
  | inr v => exact .sum (.const _ _) (lowLoad (linPorts (H v)))

theorem conflictProof (xs : List J) (nd : xs.Nodup)
    (cin : ∀ a b, a ∈ xs → b ∈ xs → a ≠ b → B (prod (atom a) (atom b)))
    (cap : 2 ≤ D) : Conflicts B D (ports xs) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨ha,hxs⟩ := List.nodup_cons.mp nd
    apply List.Pairwise.cons
    · intro p hp
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
      have diff : a ≠ b := by intro h; subst b; exact ha hb
      exact .input (cin a b (.head _) (.tail _ hb) diff)
        (weaken (bound (lowPort b) (lowPort a)) cap)
    · exact ih hxs (fun i j hi hj => cin i j (.tail _ hi) (.tail _ hj))

theorem horizontalValues (H : V → List J) (side : Bool) (xs : List J) :
    subst (label H) (empty (horizontal side xs)) = empty (ports xs) ∧
    subst (label H) (one (horizontal side xs)) = one (ports xs) := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons a xs ih =>
    obtain ⟨h₀,h₁⟩ := ih
    constructor
    · change prod (add (con true) (atom a)) (subst (label H) (empty (horizontal side xs))) =
        prod (add (con true) (atom a)) (empty (ports xs))
      rw [h₀]
    · change add (prod (atom a) (subst (label H) (empty (horizontal side xs))))
        (prod (add (con true) (atom a)) (subst (label H) (one (horizontal side xs)))) =
        add (prod (atom a) (empty (ports xs))) (prod (add (con true) (atom a)) (one (ports xs)))
      rw [h₀,h₁]

theorem dualImages (L : U → List J) (H : V → List J)
    (left : ∀ u, (L u).Nodup ∧ (L u).length ≤ D)
    (right : ∀ v, (H v).Nodup ∧ (H v).length + 1 ≤ D)
    (cap : 2 ≤ D) (p : Poly (Edge J V)) (h : target L H p) :
    PC (source L H) D (subst (label H) p) := by
  rcases h with ⟨side,u,rfl⟩ | ⟨side,v,rfl⟩
  · have pairs : Conflicts (source L H) D (ports (L u)) :=
      conflictProof _ (left u).1
        (fun a b ha hb ne => .inr (.inl ⟨u,a,b,ha,hb,ne,rfl⟩)) cap
    change PC _ _ (add (con true) (subst (label H) (one (horizontal side (L u)))))
    rw [(horizontalValues H side (L u)).2]
    have emptyDeg : ∀ xs : List J, Low xs.length (empty (ports xs)) := by
      intro xs
      induction xs with
      | nil => exact .const 0 true
      | cons a xs ih => exact bound ih (.sum (.const 1 _) (lowPort a))
    exact pigeon (linPorts _) pairs (by simpa [ports] using (left u).2)
      (.input (.inl ⟨u,rfl⟩) (weaken (emptyDeg _) (left u).2))
  · have pairs : Conflicts (source L H) D (ports (H v)) :=
      conflictProof _ (right v).1
        (fun a b ha hb ne => .inr (.inr ⟨v,a,b,ha,hb,ne,rfl⟩)) cap
    let a := extra (ports (H v))
    change PC _ _ (add (con true)
      (add (prod a (subst (label H) (empty (horizontal side (H v)))))
        (prod (add (con true) a) (subst (label H) (one (horizontal side (H v)))))))
    rw [(horizontalValues H side (H v)).1,(horizontalValues H side (H v)).2]
    exact hole (linPorts _) pairs (by simpa [ports] using (right v).2)

/-- A repeated multiplication in the target pays for the true degree
    of its parent. The load never has to be expanded recursively. -/
theorem doubled (L : U → List J) (H : V → List J)
    (left : ∀ u, (L u).Nodup ∧ (L u).length ≤ 4)
    (right : ∀ v, (H v).Nodup ∧ (H v).length ≤ 4)
    (bad : PC (target L H) d (con true)) :
    PC (source L H) (max 5 (d+1)) (con true) := by
  exact transport (label H) (linLabel H) (by omega)
    (fun p hp _ => dualImages L H
      (fun u => ⟨(left u).1, by have := (left u).2; omega⟩)
      (fun v => ⟨(right v).1, by have := (right v).2; omega⟩) (by omega) p hp) bad

#print axioms dualImages
#print axioms doubled
end ExactOneOnTwinHoles
