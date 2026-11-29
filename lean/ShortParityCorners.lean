import ShortParityBoundary

/-! Exact annihilation of all forbidden ternary corners after monomial multiplication. -/
namespace ShortParity

private def takeSite (i : Fin n) (b : Bool) : Mask n := if b then unitMask i else emptyMask

def subword (a b c : Fin n) (i j k : Bool) : Mask n :=
  sx (takeSite a i) (sx (takeSite b j) (takeSite c k))

private theorem weight_take (a : Fin n) (i : Bool) : weight (takeSite a i) ≤ 1 := by
  cases i <;> simp [takeSite]

theorem weight_subword (a b c : Fin n) (i j k : Bool) : weight (subword a b c i j k) ≤ 3 := by
  have ab := weight_sx (takeSite a i) (sx (takeSite b j) (takeSite c k))
  have bc := weight_sx (takeSite b j) (takeSite c k)
  have ha := weight_take a i
  have hb := weight_take b j
  have hc := weight_take c k
  unfold subword; omega

private theorem take_flip (i : Fin n) (b : Bool) (v : Fin n) :
    takeSite i (!b) v = ((takeSite i b v) ^^ (unitMask i v)) := by
  cases b <;> simp [takeSite, emptyMask]

theorem subword_complement (a b c : Fin n) (i j k : Bool) :
    subword a b c (!i) (!j) (!k) = sx (subword a b c i j k) (subword a b c true true true) := by
  funext v
  simp only [subword, sx, take_flip]
  change ((takeSite a i v ^^ unitMask a v) ^^
    ((takeSite b j v ^^ unitMask b v) ^^ (takeSite c k v ^^ unitMask c v))) =
    ((takeSite a i v ^^ (takeSite b j v ^^ takeSite c k v)) ^^
      (unitMask a v ^^ (unitMask b v ^^ unitMask c v)))
  cases takeSite a i v <;> cases takeSite b j v <;> cases takeSite c k v <;>
    cases unitMask a v <;> cases unitMask b v <;> cases unitMask c v <;> rfl

def cornerPhase (u v w i j k : Bool) := (i && u) ^^ ((j && v) ^^ (k && w))

private theorem cornerPhase_complement (u v w i j k : Bool) :
    cornerPhase u v w (!i) (!j) (!k) = (cornerPhase u v w i j k ^^ (u ^^ (v ^^ w))) := by
  cases u <;> cases v <;> cases w <;> cases i <;> cases j <;> cases k <;> rfl

private theorem opposite_terms (p bad required : Bool) (m : Int) (h : bad ≠ required) :
    spin p * m + spin (p ^^ bad) * (m * spin required) = 0 := by
  cases p <;> cases bad <;> cases required <;> simp_all [spin] <;> omega

noncomputable def cornerTerm (X : System r n) (d : Nat) (T : Mask n) (a b c : Fin n)
    (u v w i j k : Bool) : Int :=
  spin (cornerPhase u v w i j k) * moment X d (sx T (subword a b c i j k))

def sumBool (f : Bool → Int) := f false + f true

/-- Eight times the spin Fourier expansion of a corner multiplied by the monomial on T. -/
noncomputable def cornerNumerator (X : System r n) (d : Nat) (T : Mask n) (a b c : Fin n)
    (u v w : Bool) : Int :=
  sumBool (fun i => sumBool (fun j => sumBool (fun k => cornerTerm X d T a b c u v w i j k)))

theorem false_corner (X : System r n) (h : Expansion X d)
    (rowId : Fin r) (a b c : Fin n) (scope : X.row rowId = subword a b c true true true)
    (u v w : Bool) (wrong : (u ^^ (v ^^ w)) ≠ X.charge rowId)
    (T : Mask n) (budget : weight T + 3 ≤ 2*d) :
    cornerNumerator X d T a b c u v w = 0 := by
  have limit (i j k : Bool) : weight (sx T (subword a b c i j k)) ≤ 2*d := by
    have := weight_sx T (subword a b c i j k)
    have := weight_subword a b c i j k
    omega
  have cancel (i j k : Bool) :
      cornerTerm X d T a b c u v w i j k + cornerTerm X d T a b c u v w (!i) (!j) (!k) = 0 := by
    have comp : sx (sx T (subword a b c i j k)) (X.row rowId) =
        sx T (subword a b c (!i) (!j) (!k)) := by
      rw [scope, sx_assoc, ←subword_complement]
    have toggled := moment_toggle h (by omega) rowId (limit i j k) (by rw [comp]; apply limit)
    rw [comp] at toggled
    unfold cornerTerm
    rw [toggled, cornerPhase_complement]
    exact opposite_terms _ _ _ _ wrong
  have aa := cancel false false false
  have ab := cancel false false true
  have ba := cancel false true false
  have bb := cancel false true true
  simp only [Bool.not_true, Bool.not_false] at aa ab ba bb
  simp only [cornerNumerator, sumBool]
  omega

#print axioms false_corner

end ShortParity
