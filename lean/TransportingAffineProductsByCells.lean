import Init

/- A bound on the product vocabulary, not on how often a line is reused.
   The finite list T stands for the represented products considered as
   functions on the entire Boolean cube. The algebraic costs of initial
   equations and preservation of the affine factors are separate. -/
namespace TransportingAffineProductsByCells

abbrev Row (A : Type) := A → Bool

def value {A} (x : A) : List (Row A) → Bool
  | [] => false
  | f :: fs => f x ^^ value x fs

def Uses {A} (T : List (Row A)) (f : Row A) : Prop :=
  ∃ B : List (Row A), (∀ g ∈ B, g ∈ T) ∧ ∀ x, value x B = f x

def Consequence {A} (f g h : Row A) :=
  ∀ x, f x = false → g x = false → h x = false

inductive Derives {A} (initial : Row A → Prop) (T : List (Row A)) : Row A → Prop
  | ax {p} : initial p → Uses T p → Derives initial T p
  | step {p q r} : Derives initial T p → Derives initial T q →
      Consequence p q r → Uses T r → Derives initial T r

variable {A B : Type}

structure Cell (A B : Type) where
  test : Row A
  image : A → B

def liftRow (c : Cell A B) (p : Row B) : Row A :=
  fun x => c.test x && p (c.image x)

theorem liftTerms (c : Cell A B) (x : A) (T : List (Row B)) :
    value x (T.map (liftRow c)) = (c.test x && value (c.image x) T) := by
  induction T with
  | nil => simp [value]
  | cons f fs ih =>
    rw [List.map_cons,value,ih,value]
    unfold liftRow
    cases c.test x <;> rfl

theorem liftSound (c : Cell A B) {p q r : Row B} (h : Consequence p q r) :
    Consequence (liftRow c p) (liftRow c q) (liftRow c r) := by
  intro x
  unfold liftRow
  cases c.test x
  · intros; rfl
  · exact h (c.image x)

theorem transport (c : Cell A B) (I : Row B → Prop) (J : Row A → Prop)
    (T : List (Row B)) (U : List (Row A))
    (cover : ∀ f ∈ T, liftRow c f ∈ U)
    (premises : ∀ p, I p → Derives J U (liftRow c p))
    {f} (proof : Derives I T f) : Derives J U (liftRow c f) := by
  induction proof with
  | ax axiomRow _ => exact premises _ axiomRow
  | step _ _ sound represented left right =>
    apply Derives.step left right (liftSound c sound)
    obtain ⟨terms,inT,eq⟩ := represented
    refine ⟨terms.map (liftRow c), ?_, ?_⟩
    · intro g hg
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
      exact cover p (inT p hp)
    · intro x
      rw [liftTerms,eq]
      rfl

theorem size (cells : List (Cell A B)) (T : List (Row B)) :
    (cells.flatMap fun c => T.map (liftRow c)).length = cells.length * T.length := by
  induction cells with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,
        List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem finish (test : Row A) (cells : List (Cell A B)) (f : Row B)
    (partition : ∀ x, value x (cells.map Cell.test) = test x)
    (forced : ∀ c ∈ cells, ∀ x, c.test x = true → f (c.image x) = true) :
    ∀ x, value x (cells.map (fun c => liftRow c f)) = test x := by
  intro x
  rw [← partition x]
  have h : ∀ c ∈ cells, liftRow c f x = c.test x := by
    intro c hc
    unfold liftRow
    cases e : c.test x
    · rfl
    · exact forced c hc x e
  clear partition forced
  induction cells with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,List.map_cons,value,value,h c (by simp),ih]
    exact fun t ht => h t (by simp [ht])

#print axioms liftSound
#print axioms transport
#print axioms size
#print axioms finish
end TransportingAffineProductsByCells
