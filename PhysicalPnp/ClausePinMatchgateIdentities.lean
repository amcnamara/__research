import PhysicalPnp.ClausePinMatchgateBasis

/-! The standard signed matchgate identities use the alternating sum over
the differing boundary positions in cyclic order. For four binary terminals
they imply both the parity restriction and the sector equations used by the
rank obstruction. -/
namespace PhysicalPnp.ClausePinMatchgate

abbrev Word := Fin 4→Bool
def atWord (f : Tensor K) (x : Word) := f (x 0) (x 1) (x 2) (x 3)
def toggle (x : Word) (i : Fin 4) : Word := Function.update x i (!x i)
def parity (x : Word) := (x 0 ^^ x 1) ^^ (x 2 ^^ x 3)
def differences (x y : Word) : List (Fin 4) := [0,1,2,3].filter (fun i=>x i != y i)

def alternating [AddGroup K] (v : α→K) : List α→K
  | []=>0
  | i::is=>v i-alternating v is

/-- Index positions are counted consecutively in the list of differences.
Starting the alternating sum with the opposite sign gives the same equation. -/
def MGI [Ring K] (f : Tensor K) := ∀x y : Word,
  alternating (fun i=>atWord f (toggle x i) * atWord f (toggle y i)) (differences x y)=0

private theorem twice : ∀ (x : Word) i, toggle (toggle x i) i=x := by decide +kernel
private theorem adjacent : ∀(x : Word) i,differences x (toggle x i)=[i] := by decide +kernel
private theorem opposing (x y : Word) (i : Fin 4) :
    differences (toggle x i) (toggle y i)=differences x y := by
  revert x y i; decide +kernel

/- Odd distances on a four-cube are one and three. In the second case,
flipping any two differing coordinates on y leaves a neighbor of x. -/
set_option maxRecDepth 2000 in
private theorem odd_offsets : ∀x y : Word, parity x≠parity y →
    (∃ i,y=toggle x i) ∨ ∃i j k : Fin 4,differences x y=[i,j,k] ∧
      toggle (toggle y i) j=toggle x k ∧ toggle (toggle y i) k=toggle x j := by decide +kernel

variable {K : Type*} [Field K]

private theorem neighbor_zero (f : Tensor K) (law : MGI f) (x : Word) (i : Fin 4) (base : atWord f x≠0) :
    atWord f (toggle x i)=0 := by
  have h := law x (toggle x i)
  rw [adjacent,alternating,alternating,twice,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_right base

theorem opposite_zero (f : Tensor K) (law : MGI f) (x y : Word) (base : atWord f x≠0)
    (opposite : parity x≠parity y) : atWord f y=0 := by
  rcases odd_offsets x y opposite with ⟨i,rfl⟩|⟨i,j,k,diff,hj,hk⟩
  · exact neighbor_zero f law x i base
  · have h := law (toggle x i) (toggle y i)
    simp only [opposing,diff,alternating,twice,hj,hk,neighbor_zero f law x j base,
      neighbor_zero f law x k base,mul_zero,sub_zero] at h
    exact (mul_eq_zero.mp h).resolve_left base

theorem mgi_parity (f : Tensor K) (law : MGI f) : Supported f false ∨ Supported f true := by
  classical
  by_cases h : ∃x : Word,parity x=false ∧ atWord f x≠0
  · obtain ⟨x,px,base⟩ := h
    left
    intro a b c d no
    exact opposite_zero f law x ![a,b,c,d] base (px ▸ Ne.symm no)
  · right
    intro a b c d no
    by_contra nonzero
    exact h ⟨![a,b,c,d],Bool.eq_false_iff.mpr no,nonzero⟩

theorem mgi_quads (f : Tensor K) (law : MGI f) : evenQuad f=0 ∧ oddQuad f=0 := by
  constructor
  · have h := law ![true,false,false,false] ![false,true,true,true]
    change f false false false false*f true true true true -
      (f true true false false*f false false true true -
      (f true false true false*f false true false true -
      (f true false false true*f false true true false - 0)))=0 at h
    unfold evenQuad
    linear_combination h
  · have h := law ![false,false,false,false] ![true,true,true,true]
    change f true false false false*f false true true true -
      (f false true false false*f true false true true -
      (f false false true false*f true true false true -
      (f false false false true*f true true true false - 0)))=0 at h
    simp only [oddQuad,evenQuad,flip,Bool.not_false,Bool.not_true]
    linear_combination h

theorem gate_of_mgi (f : Tensor K) (law : MGI f) : Gate f := by
  rcases mgi_parity f law with p|p
  · exact Or.inl ⟨p,(mgi_quads f law).1⟩
  · exact Or.inr ⟨p,(mgi_quads f law).2⟩

theorem mgi_rank_ne_three (f : Tensor K) (law : MGI f) : (flat f).rank≠3 :=
  gate_rank_ne_three f (gate_of_mgi f law)

theorem no_local_mgi (p : Equiv.Perm (Fin 4)) (A B C D : BitMatrix K)
    (a : A.det≠0) (b : B.det≠0) (c : C.det≠0) (d : D.det≠0) :
    ¬MGI (change A B C D (order p (switch K))) :=
  fun law=>switch_obstruction p _ _ _ _ a b c d (gate_of_mgi _ law)

end PhysicalPnp.ClausePinMatchgate
