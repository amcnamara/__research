import PhysicalPnp.IsingConsensus
import PhysicalPnp.IsingMarginalGrid
import Mathlib.Logic.Equiv.Fin.Basic

/-! Compile the odd-clique obstruction to constant-strength bonds using square
consensus patches and one private signed path per unordered pair and copy. -/

namespace PhysicalPnp.IsingPatchNetwork

def width (N : ℕ) := N*4
abbrev Increasing (N : ℕ) := {ij : Fin N × Fin N // ij.1 < ij.2}
abbrev Cable (N : ℕ) := Increasing N × Fin 4
def row (j : Fin N) (a : Fin 4) : Fin (width N+1) := (finProdFinEquiv (j,a)).castSucc

abbrev Patches (N : ℕ) := Fin N → IsingConsensus.Patch (width N)
abbrev Hidden (len : Cable N → ℕ) := (e : Cable N) → HotChain.Spins (len e)
abbrev Field (len : Cable N → ℕ) := Patches N × Hidden len
abbrev Spin (len : Cable N → ℕ) := (Fin N × Fin (width N+1) × Fin (width N+1)) ⊕ (Σ e : Cable N, Fin (len e))

def terminal (x : Patches N) (e : Cable N) (b : Bool) :=
  if b then x e.1.val.2 (row e.1.val.1 e.2) 0 else x e.1.val.1 (row e.1.val.2 e.2) 0

def energy (len : Cable N → ℕ) (x : Field len) :=
  (∑ i, IsingConsensus.energy (x.1 i))+
    ∑ e, HotChain.energy (len e) (terminal x.1 e false) (!(terminal x.1 e true)) (x.2 e)

abbrev Ordered (N : ℕ) := {p : Fin N × Fin N // p.1≠p.2}

def orient (N : ℕ) : Increasing N × Bool ≃ Ordered N where
  toFun z := if z.2 then ⟨(z.1.val.2,z.1.val.1),z.1.property.ne'⟩ else ⟨z.1.val,z.1.property.ne⟩
  invFun p := if h : p.val.1 < p.val.2 then (⟨p.val,h⟩,false)
    else (⟨(p.val.2,p.val.1),lt_of_le_of_ne (le_of_not_gt h) p.property.symm⟩,true)
  left_inv := by
    rintro ⟨⟨⟨i,j⟩,h⟩,b⟩
    cases b <;> simp [h,h.asymm]
  right_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    by_cases lt : i<j <;> simp [lt]

private def pairsEquiv (N : ℕ) : (Finset.univ : Finset (Fin N)).offDiag ≃ Ordered N :=
  Equiv.subtypeEquivRight (fun _ => by simp)

def like (a b : Bool) := HotChain.mismatch a (!b)

private theorem like_ite (a b : Bool) : like a b=if a=b then 1 else 0 := by cases a <;> cases b <;> rfl
private theorem like_comm (a b : Bool) : like a b=like b a := by cases a <;> cases b <;> rfl

theorem clique (s : Fin N → Bool) : (∑ e : Cable N, like (s e.1.val.1) (s e.1.val.2))=2*IsingMarginals.energy s := by
  let f := fun p : Ordered N => like (s p.val.1) (s p.val.2)
  have counted : (∑ p, f p)=IsingMarginals.energy s := by
    rw [← (pairsEquiv N).sum_comp f,IsingMarginals.energy,Finset.card_filter]
    simpa only [pairsEquiv,Equiv.subtypeEquivRight,f,like_ite] using
      (Finset.sum_coe_sort (Finset.univ : Finset (Fin N)).offDiag
        (fun ij => if s ij.1=s ij.2 then (1:ℕ) else 0))
  have twice := (orient N).sum_comp f
  rw [Fintype.sum_prod_type] at twice
  have two (e : Increasing N) : (∑ b : Bool, f (orient N (e,b)))=2*like (s e.val.1) (s e.val.2) := by
    rw [Fintype.sum_bool]
    change like (s e.val.2) (s e.val.1)+like (s e.val.1) (s e.val.2)=_
    rw [like_comm (s e.val.2) (s e.val.1),two_mul]
  simp only [two,← Finset.mul_sum,counted] at twice
  rw [show (∑ e : Cable N, like (s e.1.val.1) (s e.1.val.2)) =
      4*∑ e : Increasing N, like (s e.val.1) (s e.val.2) by
    rw [Fintype.sum_prod_type]; simp [← Finset.mul_sum]]
  omega

theorem cable_count (N : ℕ) : Fintype.card (Cable N)=2*(Finset.univ : Finset (Fin N)).offDiag.card := by
  have c := Fintype.card_congr (orient N)
  have d := Fintype.card_congr (pairsEquiv N)
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at c d
  rw [Fintype.card_prod,Fintype.card_fin]
  omega

private def point (w : Cable N × Bool) : Fin N × Fin (width N+1) :=
  let p := orient N (w.1.1,w.2)
  (p.val.1,row p.val.2 w.1.2)

private theorem point_inj : Function.Injective (@point N) := by
  rintro ⟨⟨u,a⟩,f⟩ ⟨⟨v,b⟩,g⟩ h
  have first := congrArg Prod.fst h
  have pair := congrArg (fun p : Fin N × Fin (width N+1) => p.2.val) h
  change (finProdFinEquiv ((orient N (u,f)).val.2,a)).val=(finProdFinEquiv ((orient N (v,g)).val.2,b)).val at pair
  have both := finProdFinEquiv.injective (Fin.ext pair)
  have op := (orient N).injective (Subtype.ext (Prod.ext first (congrArg Prod.fst both)))
  have uv : u=v := congrArg Prod.fst op
  have ab : a=b := congrArg Prod.snd both
  have fg : f=g := congrArg Prod.snd op
  cases uv; cases ab; cases fg; rfl

private theorem summed_errors (x : Patches N) (b : Fin N → Bool) :
    (∑ e : Cable N, (HotChain.mismatch (terminal x e false) (b e.1.val.1) +
      HotChain.mismatch (terminal x e true) (b e.1.val.2))) ≤ ∑ i,IsingConsensus.error (x i) (b i) := by
  let g := fun p : Fin N × Fin (width N+1) => HotChain.mismatch (x p.1 p.2 0) (b p.1)
  let injection : Cable N × Bool ↪ Fin N × Fin (width N+1) := ⟨point,point_inj⟩
  have subset := Finset.sum_le_sum_of_subset (f:=g) (Finset.subset_univ (Finset.univ.map injection))
  rw [Finset.sum_map] at subset
  simp only [Fintype.sum_prod_type,Fintype.sum_bool] at subset
  simpa only [Fintype.sum_prod_type,injection,Function.Embedding.coeFn_mk,g,point,orient,Equiv.coe_fn_mk,terminal,Bool.false_eq_true,
    if_false,if_true,IsingConsensus.error,Nat.add_comm] using subset

theorem lower (m : ℕ) (len : Cable (2*m+1) → ℕ) (x : Field len) : 4*m^2≤energy len x := by
  choose b hb using fun i => IsingConsensus.round (x.1 i)
  have four : ∀ a b u v : Bool, like a b≤(HotChain.mismatch u a+HotChain.mismatch v b)+like u v := by decide
  have cost (e : Cable (2*m+1)) :
      like (b e.1.val.1) (b e.1.val.2) ≤ (HotChain.mismatch (terminal x.1 e false) (b e.1.val.1)+
        HotChain.mismatch (terminal x.1 e true) (b e.1.val.2))+
        HotChain.energy (len e) (terminal x.1 e false) (!(terminal x.1 e true)) (x.2 e) :=
    (four _ _ _ _).trans (Nat.add_le_add_left (IsingConsensus.path_lower _ _ _ _) _)
  have bal := IsingMarginals.ground_lower m b
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => cost e)
  rw [clique,Finset.sum_add_distrib] at bound
  have repairs := (summed_errors x.1 b).trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hb i))
  unfold energy
  omega

def encode (len : Cable N → ℕ) (s : Fin N → Bool) : Field len :=
  (fun i _ _ => s i,fun e _ => s e.1.val.1)

theorem encode_energy (len : Cable N → ℕ) (s : Fin N → Bool) : energy len (encode len s)=2*IsingMarginals.energy s := by
  simp only [energy,encode,IsingConsensus.flat,Finset.sum_const_zero,zero_add,terminal,
    Bool.false_eq_true,if_false,if_true,IsingConsensus.path_flat]
  exact clique s

theorem attained (m : ℕ) (len : Cable (2*m+1) → ℕ) :
    energy len (encode len (IsingMarginals.balanced m))=4*m^2 := by
  rw [encode_energy,IsingMarginals.ground_attained]; ring

end PhysicalPnp.IsingPatchNetwork
