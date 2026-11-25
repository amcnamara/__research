import PhysicalPnp.WiringGroundReadout
import PhysicalPnp.WiringCrossed

/-! Append consecutive triangles to the twelve-station exchange, retaining one
literal successor rail around every station. The two ends of each replaced
rail edge carry the same first-site value in the exhibited solutions. -/
namespace PhysicalPnp.WiringGroundMean
open SharingCircle (Order rot)
open WiringNinePhase (Affine)

def stations (j : ℕ) := 12+3*j

def chart (j : ℕ) : Fin 12 ⊕ (Fin j × Fin 3) ≃ Fin (stations j) :=
  (((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by simp [stations,Nat.mul_comm]))

def core (j : ℕ) (i : Fin 12) := chart j (.inl i)
def triangle (k : Fin j) (c : Fin 3) := chart j (.inr (k,c))

@[simp] theorem core_val (j : ℕ) (i : Fin 12) : (core j i).val=i.val := rfl
@[simp] theorem triangle_val (k : Fin j) (c : Fin 3) :
    (triangle k c).val=12+(c.val+3*k.val) := rfl

/-- The tail copy destinations are the preceding lanes of the three-cycles. -/
def copy (j : ℕ) (live : Bool) : Order (stations j) :=
  let coreMap := WiringProbeExchange.wiring live
  let tailMap := (Equiv.refl (Fin j)).prodCongr (rot 3).symm
  (chart j).symm.trans ((coreMap.sumCongr tailMap).trans (chart j))

def file (j : ℕ) (live : Bool) := SharingCircle.word (rot (stations j)) (copy j live)

@[simp] theorem copy_core (j : ℕ) (live : Bool) (i : Fin 12) :
    copy j live (core j i)=core j (WiringProbeExchange.wiring live i) := by
  simp [copy,core]

@[simp] theorem copy_triangle (k : Fin j) (live : Bool) (c : Fin 3) :
    copy j live (triangle k c)=triangle k ((rot 3).symm c) := by
  simp [copy,triangle]

theorem core_step (j : ℕ) (i : Fin 12) (inside:i.val+1<12) :
    rot (stations j) (core j i)=core j (rot 12 i) := by
  apply Fin.ext
  simp only [WiringCrossed.rotate_value,core_val,stations]
  split <;> omega

theorem core_last (j : ℕ) : rot (stations j) (core j 11)=
    if h:0<j then triangle (⟨0,h⟩ : Fin j) 0 else core j 0 := by
  split
  · apply Fin.ext
    simp only [WiringCrossed.rotate_value,core_val,triangle_val,stations]
    change (if 11+1<12+3*j then 11+1 else 0)=12+(0+3*0)
    split <;> omega
  · apply Fin.ext
    simp only [WiringCrossed.rotate_value,core_val,stations]
    change (if 11+1<12+3*j then 11+1 else 0)=0
    split <;> omega

theorem triangle_step (k : Fin j) (c : Fin 3) (inside:c.val+1<3) :
    rot (stations j) (triangle k c)=triangle k (rot 3 c) := by
  apply Fin.ext
  simp only [WiringCrossed.rotate_value,triangle_val,stations]
  split <;> omega

theorem triangle_last (k : Fin j) : rot (stations j) (triangle k 2)=
    if h:k.val+1<j then triangle (⟨k.val+1,h⟩ : Fin j) 0 else core j 0 := by
  split
  · apply Fin.ext
    simp only [WiringCrossed.rotate_value,triangle_val,stations]
    change (if 12+(2+3*k.val)+1<12+3*j then 12+(2+3*k.val)+1 else 0)=12+(0+3*(k.val+1))
    split <;> omega
  · apply Fin.ext
    simp only [WiringCrossed.rotate_value,triangle_val,core_val,stations]
    change (if 12+(2+3*k.val)+1<12+3*j then 12+(2+3*k.val)+1 else 0)=0
    split <;> omega

private def base (live : Bool) : Fin 12→ℤ :=
  if live then ![0,0,0,1,0,1,0,0,1,0,0,1] else WiringProbeExchange.signed

private def oneHot (c : Fin 3) : ℤ := if c=1 then 1 else 0

def witness (j : ℕ) (live : Bool) (i : Fin (stations j)) : ℤ :=
  ((chart j).symm i).elim (base live) (fun p=>oneHot p.2)

private theorem at_core (j : ℕ) (live : Bool) (i : Fin 12) :
    witness j live (core j i)=base live i := by simp [witness,core]

private theorem at_triangle (k : Fin j) (live : Bool) (c : Fin 3) :
    witness j live (triangle k c)=oneHot c := by simp [witness,triangle]

private theorem base_zero (live : Bool) : base live 0=0 := by cases live <;> decide

private theorem step_base (j : ℕ) (live : Bool) (i : Fin 12) :
    witness j live (rot (stations j) (core j i))=base live (rot 12 i) := by
  by_cases h:i.val+1<12
  · rw [core_step j i h,at_core]
  · obtain rfl : i=11 := Fin.ext (by have bound := i.isLt;change i.val=11;omega)
    rw [core_last]
    change _=base live 0
    rw [base_zero]
    split
    · exact at_triangle ..
    · rw [at_core,base_zero]

private theorem step_triangle (k : Fin j) (live : Bool) (c : Fin 3) :
    witness j live (rot (stations j) (triangle k c))=oneHot (rot 3 c) := by
  by_cases h:c.val+1<3
  · rw [triangle_step k c h,at_triangle]
  · obtain rfl : c=2 := Fin.ext (by have bound := c.isLt;change c.val=2;omega)
    rw [triangle_last]
    change _=0
    split
    · exact at_triangle ..
    · rw [at_core,base_zero]

theorem witness_rows (j : ℕ) (live : Bool) :
    Affine ℤ (rot (stations j)) (copy j live) (witness j live) := by
  intro i
  obtain ⟨u,rfl⟩ := (chart j).surjective i
  rcases u with v|⟨k,c⟩
  · change witness j live (core j v)+witness j live (rot _ (core j v))+
      witness j live (copy j live (core j v))=1
    rw [step_base,copy_core,at_core,at_core]
    have rows : ∀b,Affine ℤ (rot 12) (WiringProbeExchange.wiring b) (base b) := by
      unfold Affine
      decide
    exact rows live v
  · change witness j live (triangle k c)+witness j live (rot _ (triangle k c))+
      witness j live (copy j live (triangle k c))=1
    rw [step_triangle,copy_triangle,at_triangle,at_triangle]
    fin_cases c <;> decide

theorem positive_levels (j : ℕ) (i : Fin (stations j)) :
    witness j true i=0 ∨ witness j true i=1 := by
  obtain ⟨u,rfl⟩ := (chart j).surjective i
  rcases u with v|⟨k,c⟩
  · change witness j true (core j v)=_ ∨ witness j true (core j v)=_
    rw [at_core]
    fin_cases v <;> decide
  · change witness j true (triangle k c)=_ ∨ witness j true (triangle k c)=_
    rw [at_triangle]
    fin_cases c <;> decide

theorem negative_site (j : ℕ) : witness j false (core j 8) = -1 := (at_core j false 8).trans (by decide)

theorem negative_others (j : ℕ) (i : Fin (stations j)) (other : i≠core j 8) :
    witness j false i=0 ∨ witness j false i=1 := by
  obtain ⟨u,rfl⟩ := (chart j).surjective i
  rcases u with v|⟨k,c⟩
  · have ne : v≠8 := fun same=>other (congrArg (core j) same)
    change witness j false (core j v)=_ ∨ witness j false (core j v)=_
    rw [at_core]
    have ex : ∀i:Fin 12,i≠8 → base false i=0 ∨ base false i=1 := by decide
    exact ex v ne
  · change witness j false (triangle k c)=_ ∨ witness j false (triangle k c)=_
    rw [at_triangle]
    fin_cases c <;> decide

theorem witness_energy (j : ℕ) (live : Bool) :
    WiringIntegerGround.energy (witness j live)=(if live then (4:ℤ) else 6)+j := by
  unfold WiringIntegerGround.energy
  rw [←Equiv.sum_comp (chart j) (fun i=>(witness j live i)^2),
    Fintype.sum_sum_type,Fintype.sum_prod_type]
  change (∑i:Fin 12,(witness j live (core j i))^2)+
    (∑k:Fin j,∑c:Fin 3,(witness j live (triangle k c))^2)=_
  have first : (∑i:Fin 12,(base live i)^2)=if live then (4:ℤ) else 6 := by
    cases live <;> decide
  have one : (∑c:Fin 3,(oneHot c)^2)=1 := by decide
  simp [at_core,at_triangle,first,one]

theorem no_natural (j : ℕ) (x : Fin (stations j)→ℕ) :
    ¬Affine ℕ (rot (stations j)) (copy j false) x := by
  intro h
  let v := x ∘ core j
  have atRow (i : Fin 12) (inside:i.val+1<12) :
      v i+v (rot 12 i)+v (WiringProbeExchange.wiring false i)=1 := by
    simpa only [v,Function.comp_apply,core_step j i inside,copy_core] using h (core j i)
  have r0 : v 0+v 1+v 2=1 := atRow 0 (by decide)
  have r1 : v 1+v 2+v 5=1 := atRow 1 (by decide)
  have r2 : v 2+v 3+v 0=1 := atRow 2 (by decide)
  have r3 : v 3+v 4+v 1=1 := atRow 3 (by decide)
  have r4 : v 4+v 5+v 6=1 := atRow 4 (by decide)
  have r5 : v 5+v 6+v 9=1 := atRow 5 (by decide)
  have r8 : v 8+v 9+v 4=1 := atRow 8 (by decide)
  omega

theorem file_iff (j : ℕ) (live : Bool) : HistoryCNF.BinarySAT (file j live) ↔ live=true := by
  rw [file,SharingCircle.word_iff]
  cases live with
  | false =>
    exact ⟨fun ⟨a,h⟩=>(no_natural j (fun i=>(a i).toNat) h).elim,by simp⟩
  | true =>
    refine ⟨fun _=>rfl,fun _=>⟨fun i=>decide (witness j true i=1),fun i=>?_⟩⟩
    have val (k) : ((decide (witness j true k=1)).toNat : ℤ)=witness j true k := by
      rcases positive_levels j k with eq|eq <;> simp [eq]
    have h := witness_rows j true i
    rw [←val i,←val (rot _ i),←val (copy j true i)] at h
    exact_mod_cast h

theorem same_length (j : ℕ) : (file j true).length=(file j false).length := SharingCircle.same_length ..

end PhysicalPnp.WiringGroundMean
