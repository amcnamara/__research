import Std.Tactic

/-!
The profile type C can be a proper subset of the binary cube. The
reference orientation o need not be one of the profiles. The label
is supplied by direct coverage or by the earlier certificate.
-/
namespace HallBinaryPairs

variable {I C W : Type}

def away (v : C → I → Bool) (o : I → Bool) (x : C) :=
  ∃ i, v x i ≠ o i

structure Patterns (v : C → I → Bool) : Prop where
  distinct : ∀ x y, v x = v y → x = y
  pairs : ∀ i j, i ≠ j → ∀ a b, ∃ z, v z i = a ∧ v z j = b
  three : ∀ i a, ∃ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
    v x i = a ∧ v y i = a ∧ v z i = a

variable {v : C → I → Bool} (s : Patterns v) (o : I → Bool)
include s

theorem connect (name : C → W)
    (share : ∀ x y i, v x i ≠ o i → v y i ≠ o i → name x = name y)
    {x y} (hx : away v o x) (hy : away v o y) : name x = name y := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  by_cases e : i = j
  · subst j
    exact share x y i hi hj
  obtain ⟨z,zi,zj⟩ := s.pairs i j e (v x i) (v y j)
  exact (share x z i hi (zi ▸ hi)).trans (share z y j (zj ▸ hj) hj)

theorem twoAway (i : I) (a : Bool) :
    ∃ x y, x ≠ y ∧ v x i = a ∧ v y i = a ∧ away v o x ∧ away v o y := by
  have atMostOne : ∀ u w, ¬ away v o u → ¬ away v o w → u = w := by
    intro u w hu hw
    apply s.distinct
    funext j
    have ea : v u j = o j := Classical.byContradiction fun d => hu ⟨j,d⟩
    have eb : v w j = o j := Classical.byContradiction fun d => hw ⟨j,d⟩
    exact ea.trans eb.symm
  obtain ⟨x,y,z,xy,yz,xz,ex,ey,ez⟩ := s.three i a
  by_cases hx : away v o x
  · by_cases hy : away v o y
    · exact ⟨x,y,xy,ex,ey,hx,hy⟩
    · exact ⟨x,z,xz,ex,ez,hx,
        Classical.byContradiction fun hz => yz (atMostOne y z hy hz)⟩
  · exact ⟨y,z,yz,ey,ez,
      Classical.byContradiction fun hy => xy (atMostOne x y hx hy),
      Classical.byContradiction fun hz => xz (atMostOne x z hx hz)⟩

theorem outside (name : C → W) (localAt : I → W → Prop)
    (fav : I → Bool → W) (diff : ∀ i, fav i false ≠ fav i true)
    (share : ∀ x y i, v x i ≠ o i → v y i ≠ o i → name x = name y)
    (forced : ∀ i a x y, x ≠ y → v x i = a → v y i = a →
      name x = name y → localAt i (name x) → name x = fav i a)
    {x} (hx : away v o x) (i : I) : ¬ localAt i (name x) := by
  intro localName
  have both (b : Bool) : name x = fav i b := by
    obtain ⟨u,w,uw,eu,ew,hu,hw⟩ := twoAway s o i b
    have xu := connect s o name share hx hu
    exact xu.trans (forced i b u w uw eu ew (connect s o name share hu hw)
      (xu ▸ localName))
  exact diff i ((both false).symm.trans (both true))

omit s in
theorem unique {A : Type} [DecidableEq A] (rows : List A) (ten : rows.length = 10)
    (a b : A) (left : 6 ≤ rows.count a) (right : 6 ≤ rows.count b) :
    a = b := by
  apply Classical.byContradiction
  intro ne
  have bound : ∀ u : List A, u.count a + u.count b ≤ u.length := by
    intro u
    induction u with
    | nil => simp
    | cons w l ih =>
      by_cases ea : w = a
      · have eb : w ≠ b := fun e => ne (ea.symm.trans e)
        simp only [List.count_cons, ea, ne, List.length_cons, beq_iff_eq, decide_true,
          decide_false, if_true, if_false] <;> omega
      · by_cases eb : w = b
        · simp [List.count_cons, eb, Ne.symm ne] <;> omega
        · simp [List.count_cons, ea, eb] <;> omega
  have := bound rows
  omega

#print axioms connect
#print axioms twoAway
#print axioms outside
#print axioms unique

end HallBinaryPairs
