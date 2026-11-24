import PhysicalPnp.VerifierMaskRigidityCount
import PhysicalPnp.VerifierMaskRigidityRaw

/-! A singleton physical accepting fiber forces uniqueness on the occurring
names and exactly one true occurrence per clause. The deletion operation can
clear any chosen true occurrence whenever its clause has another. -/
namespace PhysicalPnp.VerifierMaskRigidity

open Std.Sat
open BinarySATRaw (meaning value)
open VerifierMaskSlots (candidates mem_iff)

def clearFlag (R : BinarySATRaw.Formula) (a : ℕ→Bool) (j : Fin R.length) (i : Fin (R.get j).length) : Flags R :=
  fun t u=>full R a t u && !decide (t.val=j.val ∧ u.val=i.val)

theorem delete_true (R : BinarySATRaw.Formula) (a : ℕ→Bool) (sat : (meaning R).eval a=true)
    (j : Fin R.length) (i : Fin (R.get j).length) (yes : full R a j i=true)
    (many : 2≤((R.get j).map value).countP (truth a)) :
    BinarySATVerifier.accepts (BinarySATRaw.code R) (mask R (clearFlag R a j i))=true ∧
      mask R (clearFlag R a j i)≠mask R (full R a) := by
  have other : ∃v : TrueSites R a j,v.val≠i := by
    by_contra! h
    haveI : Subsingleton (TrueSites R a j) := ⟨fun u v=>Subtype.ext ((h u).trans (h v).symm)⟩
    have card : Fintype.card (TrueSites R a j)≤1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    rw [true_count] at card
    omega
  obtain ⟨v,hv⟩:=other
  constructor
  · apply accepts_mask R a
    constructor
    · intro t
      by_cases same : t=j
      · subst t
        exact ⟨v.val,by simp [clearFlag,v.property,show v.val.val≠i.val from fun h=>hv (Fin.ext h)]⟩
      · obtain ⟨u,hu⟩:=(full_supported R a sat).1 t
        exact ⟨u,by simp [clearFlag,hu,show t.val≠j.val from fun h=>same (Fin.ext h)]⟩
    · intro t u on_
      exact (Bool.and_eq_true_iff.mp on_).1
  · intro eq
    have flag:=congrFun (congrFun (mask_injective R eq) j) i
    simp [clearFlag,yes] at flag

private theorem positive_count (F : CNF ℕ) (a : ℕ→Bool) (sat : F.eval a=true)
    (c : CNF.Clause ℕ) (hc : c∈F) : 0<c.countP (truth a) := by
  have row:=List.all_eq_true.mp sat c hc
  exact List.countP_pos_iff.mpr (List.any_eq_true.mp row)

/-- Every satisfied even-count clause contributes at least three choices.
All other satisfied clauses contribute at least one. -/
theorem even_bound (x : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse x=some F)
    (a : ℕ→Bool) (sat : F.eval a=true) :
    3^(F.countP (fun c=>decide (Even (c.countP (fun l=>a l.1 == l.2)))))≤
      Nat.card (VerifierProjectionLine.Fiber x true) := by
  let parity (c : CNF.Clause ℕ) := decide (Even (c.countP (truth a)))
  let factor (c : CNF.Clause ℕ) := 2^c.countP (truth a)-1
  have lower (rs : CNF ℕ) (pos : ∀c∈rs,0<c.countP (truth a)) :
      3^rs.countP parity≤(rs.map factor).prod := by
    induction rs with
    | nil=>simp
    | cons c cs ih=>
      have h:=pos c (by simp)
      have tail:=ih (fun c hc=>pos c (by simp [hc]))
      simp only [List.countP_cons,List.map_cons,List.prod_cons]
      by_cases even_ : Even (c.countP (truth a))
      · have two : 2≤c.countP (truth a) := by obtain ⟨k,hk⟩:=even_; omega
        have pow_ : 2^2≤2^c.countP (truth a) := Nat.pow_le_pow_right (by decide) two
        have three : 3≤factor c := by dsimp [factor]; omega
        simpa [parity,even_,pow_succ,Nat.mul_comm] using Nat.mul_le_mul tail three
      · have pow_ : 2^1≤2^c.countP (truth a) := Nat.pow_le_pow_right (by decide) h
        have one : 1≤factor c := by dsimp [factor]; omega
        simpa [parity,even_,Nat.mul_comm] using Nat.mul_le_mul tail one
  exact (lower F (positive_count F a sat)).trans (product_bound x F parsed a)

/-- The conclusions quantify over every satisfying assignment, including
assignments with arbitrary values on names absent from the file. -/
theorem singleton (x : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse x=some F)
    (single : Nat.card (VerifierProjectionLine.Fiber x true)=1) :
    (∃ a,F.eval a=true) ∧
    (∀ a,F.eval a=true → ∀c∈F,c.countP (fun l=>a l.1 == l.2)=1) ∧
    (∀ a b,F.eval a=true → F.eval b=true → ∀i∈SpectralRawFormula.names F,a i=b i) := by
  have card : (candidates x).length=1 := (VerifierMaskEntropy.card_fiber x).symm.trans single
  obtain ⟨w,only⟩:=List.length_eq_one_iff.mp card
  have hit : BinarySATVerifier.accepts x w=true := (mem_iff x w).mp (by simp [only])
  obtain ⟨G,raw,a₀,sat₀⟩:=HistoryCNF.binarySATLanguage_correct x |>.mp
    ((BinarySATGrammar.sat_iff x).mpr ⟨w,(BinarySATMembership.accepts_iff x w).mp hit⟩)
  have same : G=F := Option.some.inj (raw.symm.trans parsed)
  subst G
  refine ⟨⟨a₀,sat₀⟩,?_,?_⟩
  · intro a sat c hc
    let factor (r : CNF.Clause ℕ) := 2^r.countP (truth a)-1
    have pos (r : CNF.Clause ℕ) (hr : r∈F) : 1≤factor r := by
      have h:=positive_count F a sat r hr
      have pow_ : 2^1≤2^r.countP (truth a) := Nat.pow_le_pow_right (by decide) h
      dsimp [factor]; omega
    have allpos : ∀v∈F.map factor,1≤v := by
      rintro v hv
      obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hv
      exact pos _ hr
    have le_:=List.single_le_prod allpos (factor c) (List.mem_map_of_mem hc)
    have prod_:=product_bound x F parsed a
    rw [single] at prod_
    change (F.map factor).prod≤1 at prod_
    have small : 2^c.countP (truth a)-1≤1 := le_.trans prod_
    change c.countP (truth a)=1
    have nonzero:=positive_count F a sat c hc
    by_contra! h
    have large : 2^2≤2^c.countP (truth a) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · intro a b ha hb
    apply (fullMask_eq_iff _ _ parsed _ _).mp
    have unique_mask (v : Word) (good : BinarySATVerifier.accepts x v=true) : v=w := by
      simpa [only] using (mem_iff x v).mpr good
    exact (unique_mask _ (fullMask_accepts _ _ parsed _ ha)).trans (unique_mask _ (fullMask_accepts _ _ parsed _ hb)).symm

end PhysicalPnp.VerifierMaskRigidity
