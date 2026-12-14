/- A simple alternating form has a two-dimensional support. Even if the
   image of the form was specified by a mixed list of coefficients, the
   two evaluations below force its action on the whole plane. -/
namespace DiagonalActionsOnSimplePolarPlanes
variable {V : Type} (a b p q : V → Bool)

def image (x y : V) : Bool := (a x && q y) ^^ (b x && p y)

theorem scalar (s t : V) (hs : a s = true) (ks : b s = false)
    (ht : a t = false) (kt : b t = true)
    (diag : ∀ x, image a b p q x x = false)
    (symm : ∀ x y, image a b p q x y = image a b p q y x) :
    ∃ u : Bool, ∀ y, (p y = (a y && u)) ∧ (q y = (b y && u)) := by
  have qs : q s = false := by simpa [image, hs, ks] using diag s
  have pt : p t = false := by simpa [image, ht, kt] using diag t
  have eq : q t = p s := by simpa [image, hs, ks, ht, kt] using symm s t
  refine ⟨p s, fun y => ⟨?_, ?_⟩⟩
  · simpa [image, ht, kt, pt, eq] using symm t y
  · simpa [image, hs, ks, qs] using symm s y

theorem on_plane (u : Bool)
    (h : ∀ y, (p y = (a y && u)) ∧ (q y = (b y && u))) (x y : V) :
    image a b p q x y = (image a b a b x y && u) := by
  unfold image
  rw [(h y).1, (h y).2]
  cases u <;> simp

#print axioms scalar
#print axioms on_plane
end DiagonalActionsOnSimplePolarPlanes
