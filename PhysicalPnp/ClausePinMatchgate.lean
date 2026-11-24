import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic

/-! Four cyclically ordered binary terminals of a matchgate obey parity and
an alternating four-term identity. On either contiguous two-versus-two cut,
these conditions exclude matrix rank three over any field. The sign convention
is that of equation (2.6) in Cai and Gorenstein, *Matchgates Revisited*
(https://theoryofcomputing.org/articles/v010a007/). Chen's general rank
rigidity theorem appears at https://arxiv.org/abs/1511.00778. -/
namespace PhysicalPnp.ClausePinMatchgate

abbrev Tensor (K : Type*) := Bool → Bool → Bool → Bool → K
abbrev Pair := Bool × Bool
abbrev Small (K : Type*) := Matrix (Fin 2) (Fin 2) K

def flat (f : Tensor K) : Matrix Pair Pair K := fun i j=>f i.1 i.2 j.1 j.2
def rotate (f : Tensor K) : Tensor K := fun a b c d=>f b c d a
def flip (f : Tensor K) : Tensor K := fun a b c d=>f (!a) b c d

def Supported [Zero K] (f : Tensor K) (p : Bool) : Prop :=
  ∀ a b c d, ((a ^^ b) ^^ (c ^^ d)) ≠ p → f a b c d=0

def evenQuad [Ring K] (f : Tensor K) :=
  f false false false false * f true true true true -
  f true true false false * f false false true true +
  f true false true false * f false true false true -
  f true false false true * f false true true false

def oddQuad [Ring K] (f : Tensor K) := evenQuad (flip f)

/-- Necessary algebraic conditions for a planar matchgate signature in this
fixed cyclic order. The odd relation uses the first-bit translate of the even one. -/
def Gate [Ring K] (f : Tensor K) :=
  (Supported f false ∧ evenQuad f=0) ∨ (Supported f true ∧ oddQuad f=0)

variable {K : Type*} [Field K]

private noncomputable def rangePair {U V : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] (f : U→ₗ[K] U) (g : V→ₗ[K] V) :
    LinearMap.range (f.prodMap g) ≃ₗ[K] LinearMap.range f × LinearMap.range g where
  toFun x := (⟨x.val.1,by obtain ⟨w,h⟩:=x.property; exact ⟨w.1,congrArg Prod.fst h⟩⟩,
    ⟨x.val.2,by obtain ⟨w,h⟩:=x.property; exact ⟨w.2,congrArg Prod.snd h⟩⟩)
  invFun x := ⟨(x.1.val,x.2.val),by
    obtain ⟨w,hw⟩:=x.1.property
    obtain ⟨v,hv⟩:=x.2.property
    exact ⟨(w,v),Prod.ext hw hv⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem rank_blocks (A B : Small K) : (Matrix.fromBlocks A 0 0 B).rank=A.rank+B.rank := by
  let e := Pi.basisFun K (Fin 2)
  let f := Matrix.toLin e e A
  let g := Matrix.toLin e e B
  have eq := LinearMap.toMatrix_prodMap e e f g
  simp only [f,g,LinearMap.toMatrix_toLin] at eq
  rw [Matrix.rank_eq_finrank_range_toLin _ (e.prod e) (e.prod e),←eq,Matrix.toLin_toMatrix]
  rw [(rangePair f g).finrank_eq,Module.finrank_prod]
  rw [Matrix.rank_eq_finrank_range_toLin A e e,Matrix.rank_eq_finrank_range_toLin B e e]

private theorem full_rank (A : Small K) : A.rank=2 ↔ A.det≠0 := by
  constructor
  · intro h
    have top : LinearMap.range A.mulVecLin=⊤ := Submodule.eq_top_of_finrank_eq (by
      simpa only [Module.finrank_pi,Fintype.card_fin] using h)
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp top)))
  · intro h
    simpa using Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))

private def flag (i : Fin 2) := decide (i=1)

private def parityOrder : Fin 2 ⊕ Fin 2 ≃ Pair where
  toFun
    | .inl i=>(flag i,flag i)
    | .inr i=>(flag i,!flag i)
  invFun
    | (false,false)=>.inl 0
    | (true,true)=>.inl 1
    | (false,true)=>.inr 0
    | (true,false)=>.inr 1
  left_inv := by rintro (i|i) <;> fin_cases i <;> rfl
  right_inv := by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl

def evenBlock (f : Tensor K) : Small K := fun i j=>f (flag i) (flag i) (flag j) (flag j)
def oddBlock (f : Tensor K) : Small K := fun i j=>f (flag i) (!flag i) (flag j) (!flag j)

theorem block_identity (f : Tensor K) : (evenBlock f).det+(oddBlock f).det=evenQuad f := by
  rw [Matrix.det_fin_two,Matrix.det_fin_two]
  simp only [evenBlock,oddBlock,evenQuad,show flag 0=false from rfl,show flag 1=true from rfl,
    Bool.not_false,Bool.not_true]
  ring

theorem even_rank (f : Tensor K) (p : Supported f false) :
    (flat f).rank=(evenBlock f).rank+(oddBlock f).rank := by
  have eq : (flat f).submatrix parityOrder parityOrder=Matrix.fromBlocks (evenBlock f) 0 0 (oddBlock f) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · exact p _ _ _ _ (by fin_cases i <;> fin_cases j <;> decide)
    · exact p _ _ _ _ (by fin_cases i <;> fin_cases j <;> decide)
    · rfl
  rw [←Matrix.rank_submatrix (flat f) parityOrder parityOrder,eq,rank_blocks]

private theorem even_ne_three (f : Tensor K) (p : Supported f false) (quad : evenQuad f=0) :
    (flat f).rank≠3 := by
  have cancel := (block_identity f).trans quad
  have same : (evenBlock f).det=0 ↔ (oddBlock f).det=0 := by
    constructor <;> intro h <;> simpa [h] using cancel
  have both := (full_rank (evenBlock f)).trans ((not_congr same).trans (full_rank (oddBlock f)).symm)
  have a := (evenBlock f).rank_le_width
  have b := (oddBlock f).rank_le_width
  rw [even_rank f p]
  omega

private def flipPair : Pair ≃ Pair where
  toFun i:=(!i.1,i.2)
  invFun i:=(!i.1,i.2)
  left_inv i:=by simp
  right_inv i:=by simp

theorem gate_rank_ne_three (f : Tensor K) (h : Gate f) : (flat f).rank≠3 := by
  rcases h with ⟨p,quad⟩|⟨p,quad⟩
  · exact even_ne_three f p quad
  · have even : Supported (flip f) false := by
      intro a b c d no
      exact p (!a) b c d (by cases a <;> cases b <;> cases c <;> cases d <;> simp_all)
    have same : flat (flip f)=(flat f).submatrix flipPair (Equiv.refl Pair) := rfl
    have bound := even_ne_three (flip f) even quad
    rwa [same,Matrix.rank_submatrix] at bound

theorem gate_rotate (f : Tensor K) (gate : Gate f) : Gate (rotate f) := by
  have supp (p : Bool) (h : Supported f p) : Supported (rotate f) p := by
    intro a b c d no
    have eq : ((b ^^ c) ^^ (d ^^ a))=((a ^^ b) ^^ (c ^^ d)) := by
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    exact h b c d a (eq ▸ no)
  rcases gate with ⟨p,q⟩|⟨p,q⟩
  · left; refine ⟨supp _ p,?_⟩
    dsimp [evenQuad,rotate] at q ⊢
    linear_combination q
  · right; refine ⟨supp _ p,?_⟩
    simp only [oddQuad,evenQuad,flip,rotate,Bool.not_true,Bool.not_false] at q ⊢
    linear_combination -q

end PhysicalPnp.ClausePinMatchgate
