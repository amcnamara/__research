/-!
Two ingredients of the signed copy test. A full syntactic certificate is
enough even if every queried pattern is real. Separately, two masks on a
local affine space need not produce any affine consequence.
-/
namespace SafeLiteralCopy
variable {V : Type}

abbrev Bit (V : Type) := Option V × Bool
abbrev Word (V : Type) := V → Bool
abbrev Clause (V : Type) := List (V × Bool)
abbrev Copy (V : Type) := V → Bit V

def value (w : Word V) : Option V → Bool
  | none => false
  | some i => w i

def applyCopy (t : Copy V) (w : Word V) : Word V :=
  fun i => value w (t i).1 ^^ (t i).2

def image (t : Copy V) (c : Clause V) (i : Option V) (b : Bool) : Prop :=
  ∃ l ∈ c, (t l.1).1 = i ∧ (l.2 ^^ (t l.1).2) = b

def satisfied (w : Word V) (c : Clause V) : Prop :=
  ∃ l ∈ c, w l.1 = l.2

def taut (t : Copy V) (c : Clause V) : Prop :=
  image t c none false ∨ ∃ i, image t c (some i) false ∧ image t c (some i) true

def covers (t : Copy V) (c d : Clause V) : Prop :=
  ∀ l ∈ d, image t c (some l.1) l.2

private theorem undo : ∀ x y z : Bool, x = (y ^^ z) → (x ^^ z) = y := by decide

theorem image.yields {t : Copy V} {w : Word V} {c : Clause V} {i : Option V}
    {b : Bool} (h : image t c i b) (v : value w i = b) : satisfied (applyCopy t w) c := by
  obtain ⟨l,m,p,q⟩ := h
  exact ⟨l,m,undo (value w (t l.1).1) l.2 (t l.1).2 (by rw [p,v,q])⟩

theorem taut.yields {t : Copy V} {c : Clause V} (h : taut t c) (w : Word V) :
    satisfied (applyCopy t w) c := by
  rcases h with h | ⟨i,f,g⟩
  · exact h.yields rfl
  · cases e : value w (some i) with
    | false => exact f.yields e
    | true => exact g.yields e

theorem preserve {F : Clause V → Prop} {t : Copy V} {ban : Clause V}
    (check : ∀ c, F c → taut t c ∨ ∃ d, F d ∧ covers t c d)
    (extra : taut t ban) {w : Word V} (valid : ∀ d, F d → satisfied w d) :
    satisfied (applyCopy t w) ban ∧ ∀ c, F c → satisfied (applyCopy t w) c := by
  refine ⟨extra.yields w,?_⟩
  intro c h
  rcases check c h with a | ⟨d,f,g⟩
  · exact a.yields w
  · obtain ⟨l,m,v⟩ := valid d f
    exact (g l m).yields v

section affine
variable {X : Type} (mix : X → X → X → X)

def closed (A : X → Prop) : Prop :=
  ∀ x y z, A x → A y → A z → A (mix x y z)

def linear (a : X → Bool) : Prop :=
  ∀ x y z, a (mix x y z) = (a x ^^ a y ^^ a z)

/-- On the subspace with z = true, the first mask has two independent
coordinates a,b. On the other half one common good point suffices.
Consequently all affine consequences of those two masks are vacuous. -/
theorem fill {A B : X → Prop} {a b z : X → Bool}
    (cancel : ∀ x p q, mix (mix x p q) p q = x)
    (la : linear mix a) (lz : linear mix z)
    (rich : ∀ i j : Bool, ∃ x, a x = i ∧ b x = j ∧ z x = true)
    (left : ∀ x, a x = true ∨ b x = true → A x)
    (right : ∀ x, z x = true → B x)
    (other : ∃ y, z y = false ∧ A y ∧ B y)
    {C : X → Prop} (s : closed mix C) (valid : ∀ x, A x → B x → C x) :
    ∀ x, C x := by
  obtain ⟨p,hp,_,zp⟩ := rich true false
  obtain ⟨q,hq,kq,zq⟩ := rich false true
  unfold linear at la lz
  have good : ∀ x, z x = true → C x := by
    intro x zx
    by_cases h : a x = true ∨ b x = true
    · exact valid x (left x h) (right x zx)
    have ha : a x = false := Bool.eq_false_iff.mpr (fun h' => h (.inl h'))
    let r := mix x p q
    have ar : a r = true := by simp [r,la,ha,hp,hq]
    have zr : z r = true := by simp [r,lz,zx,zp,zq]
    have cr := valid r (left r (.inl ar)) (right r zr)
    have cp := valid p (left p (.inl hp)) (right p zp)
    have cq := valid q (left q (.inr kq)) (right q zq)
    have h' := s r p q cr cp cq
    simpa only [r,cancel] using h'
  intro x
  cases e : z x with
  | true => exact good x e
  | false =>
    obtain ⟨y,zy,ay,by'⟩ := other
    have zz : z (mix x p y) = true := by simp [lz,e,zp,zy]
    simpa only [cancel] using s _ p y (good _ zz) (good p zp) (valid y ay by')

end affine
#print axioms preserve
#print axioms fill
end SafeLiteralCopy
