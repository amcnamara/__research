import PhysicalPnp.IncidenceBagColorSATRaw
import PhysicalPnp.ClauseCoverSearch

/-! Convert an actual SAT assignment to three independent vertex classes
and recover original bits from a proper coloring. For sources with clauses
of length at most two, the checked binary implication solver constructs
the three classes whenever they exist. -/

namespace PhysicalPnp.IncidenceBag.Color.SAT

open Std.Sat

def privateColors : (f : CNF (Fin n))→Bits n→Fin (bank f).fresh→Palette
  | [],_,i=>i.elim0
  | c::cs,a,i=>Sum.elim (extendRow c a ∘ (localNumber _).symm) (privateColors cs a) (finSumFinEquiv.symm i)

theorem private_ok (f : CNF (Fin n)) (a : Bits n) (model : f.eval a=true) :
    Proper (bank f).wires (Sum.elim (commonColor a) (privateColors f a)) := by
  induction f with
  | nil=>simp [bank,Panel.empty,Proper]
  | cons c cs ih=>
    obtain ⟨head,tail⟩:=Bool.and_eq_true_iff.mp model
    have rowOk : Proper (row c).wires (Sum.elim (commonColor a) (extendRow c a ∘ (localNumber _).symm)) := by
      apply (proper_rename ..).mpr
      convert extendRow_proper c a head using 1
      funext u
      cases u <;> simp [Function.comp_def]
    apply (proper_append ..).mpr
    constructor
    · apply (proper_rename ..).mpr
      convert rowOk using 1
      funext u
      cases u with
      | inl i=>rfl
      | inr i=>simp [Function.comp_def,privateColors]
    · apply (proper_rename ..).mpr
      convert ih tail using 1
      funext u
      cases u with
      | inl i=>rfl
      | inr i=>
        change Sum.elim (extendRow c a ∘ (localNumber _).symm) (privateColors cs a)
          ((@finSumFinEquiv (row c).fresh (bank cs).fresh).symm
            ((@finSumFinEquiv (row c).fresh (bank cs).fresh) (.inr i)))=_
        rw [Equiv.symm_apply_apply]
        rfl

def fromModel (f : CNF (Fin n)) (a : Bits n) : Fin (compile f).sites→Palette :=
  Sum.elim (commonColor a) (privateColors f a) ∘ (number n _).symm

theorem color_proper (f : CNF (Fin n)) (a : Bits n) (good : f.eval a=true) :
    Proper (compile f).edges (fromModel f a) := by
  apply (proper_rename ..).mpr
  have eq : fromModel f a ∘ number n _=Sum.elim (commonColor a) (privateColors f a) := by
    funext i
    simp [fromModel,Function.comp_def]
  rw [eq]
  exact (proper_append ..).mpr ⟨(proper_rename ..).mpr (frame_model a),private_ok f a good⟩

/-- Read the positive literal vertex relative to the reference true vertex.
The color names used by the given proper coloring can be permuted. -/
def fromColor (f : CNF (Fin n)) (c : Fin (compile f).sites→Palette) : Bits n :=
  fun i=>c (number n _ (.inl (vertex i 1))) == c (number n _ (.inl (anchor 1)))

theorem recover_bits (f : CNF (Fin n)) (a : Bits n) : fromColor f (fromModel f a)=a := by
  funext i
  cases hi:a i <;> simp [fromColor,fromModel,vertex,anchor,commonColor,bitColor,hi]

theorem decoded_model (f : CNF (Fin n)) (g : Fin (compile f).sites→Palette)
    (valid : Proper (compile f).edges g) : f.eval (fromColor f g)=true := by
  let c : Common n ⊕ Fin (bank f).fresh→Palette:=g ∘ number n _
  have localOk : Proper (allLinks f) c := (proper_rename ..).mp valid
  obtain ⟨pub,priv⟩:=(proper_append ..).mp localOk
  let p:=c ∘ Sum.inl
  obtain ⟨e,a,fixed⟩:=normalize p ((proper_rename ..).mp pub)
  have named (i : Fin n) : e (p (vertex i 1))=bitColor (a i) := by
    simpa [vertex,commonColor] using congrFun fixed (vertex i 1)
  have one : e (p (anchor 1))=1:=congrFun fixed (anchor 1)
  have same : fromColor f g=a := by
    funext i
    change (p (vertex i 1)==p (anchor 1))=a i
    cases hi:a i with
    | true=>apply beq_iff_eq.mpr; apply e.injective; simp [named,hi,one,bitColor]
    | false=>
      apply Bool.eq_false_iff.mpr
      intro equal
      have mapped:=congrArg e (beq_iff_eq.mp equal)
      simp [named,hi,one,bitColor] at mapped
  rw [same]
  apply (bank_iff ..).mp
  refine ⟨e ∘ c ∘ Sum.inr,?_⟩
  convert recolor e _ c priv using 1
  funext u
  cases u with
  | inl i=>exact (congrFun fixed i).symm
  | inr i=>rfl

def classOf (c : Fin n→Palette) (j : Palette) : Bits n := fun i=>c i==j

theorem partition_classes (g : Edges n) (c : Fin n→Palette) (proper : Proper g c) :
    (∀j,Independent g (classOf c j)) ∧ ∀i,∃!j,classOf c j i=true := by
  refine ⟨fun j e he l r=>proper e he ((beq_iff_eq.mp l).trans (beq_iff_eq.mp r).symm),?_⟩
  intro i
  exact ⟨c i,beq_self_eq_true _,fun _ ok=>(beq_iff_eq.mp ok).symm⟩

/-- A stored palette entry for each vertex. The binary SAT leaf is complete
on clauses of width at most two and checks its candidate on every input. -/
def twoLiteral (f : CNF (Fin n)) : Option (Vector Palette (compile f).sites) :=
  (ClauseCoverSearch.leaf f).map (fun a=>Vector.ofFn (fromModel f a.get))

theorem twoLiteral_sound (f : CNF (Fin n)) (v : Vector Palette (compile f).sites)
    (hit : twoLiteral f=some v) : Proper (compile f).edges v.get := by
  obtain ⟨a,ha,rfl⟩:=Option.map_eq_some_iff.mp hit
  have same : (Vector.ofFn (fromModel f a.get)).get=fromModel f a.get := by
    funext i
    simp [Vector.get]
  rw [same]
  exact color_proper f a.get (ClauseCoverSearch.leaf_sound f a ha)

theorem twoLiteral_complete (f : CNF (Fin n)) (width : ∀c∈f,c.length≤2) :
    (twoLiteral f).isSome=true ↔ (compile f).Three := by
  rw [compile_iff]
  constructor
  · intro hit
    obtain ⟨c,good⟩:=Option.isSome_iff_exists.mp hit
    exact ⟨_,decoded_model f c.get (twoLiteral_sound f c good)⟩
  · rintro ⟨a,yes⟩
    have found:=ClauseCoverSearch.leaf_complete f width a yes
    simpa [twoLiteral] using found

end PhysicalPnp.IncidenceBag.Color.SAT
