import PhysicalPnp.WarmCoinSampler
import PhysicalPnp.WarmPartitionEstimate

/-! The Gibbs occupation on publicly pinned coordinates agrees with each
entry of the recursive, rational zero-prefix partition reconstruction. -/
namespace PhysicalPnp.WarmCoinSamplerPrefix

open WarmIsingInfluence (Free extend)
open ThermalPinning (Bits sector)
open WarmPartitionEstimate (z probabilities)

def pins {d : ℕ} (i : Fin d) : Finset (Fin d) := Finset.univ.filter (fun j=>j < i)

@[simp] theorem mem_pins {d : ℕ} (i j : Fin d) : j∈pins i ↔ j < i := by simp [pins]

def target {d : ℕ} (i : Fin d) : Free (pins i) := ⟨i,by simp⟩

instance freeNonempty {d : ℕ} (i : Fin d) : Nonempty (Free (pins i)) := ⟨target i⟩

def occupation {I : Type*} [Fintype I] [DecidableEq I] (E : (I→Bool)→ℕ) (i : I) : ℚ :=
  (∑ s,if s i=false then z^(E s) else 0) / Gibbs.partition E z

/-- Labels may be changed before taking either of the finite partition sums. -/
private def label {I K : Type*} (e : I≃K) : (I→Bool) ≃ (K→Bool) := Equiv.arrowCongr e (Equiv.refl Bool)

private theorem reindex {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] (e : I≃K)
    (E : (I→Bool)→ℕ) (F : (K→Bool)→ℕ) (same : ∀s,F (label e s)=E s) (i : I) :
    occupation F (e i)=occupation E i := by
  have entry (s : I→Bool) : label e s (e i)=s i := by simp [label,Equiv.arrowCongr]
  unfold occupation Gibbs.partition
  rw [←(label e).sum_comp (fun s=>if s (e i)=false then z^(F s) else 0),
    ←(label e).sum_comp (fun s=>z^(F s))]
  simp only [entry,same]

theorem real_occupation {I : Type*} [Fintype I] [DecidableEq I] (E : (I→Bool)→ℕ) (i : I) :
    GibbsPatterns.probability E (3/4:ℝ) (fun s=>s i=false)=(occupation E i:ℝ) := by
  classical
  simp only [GibbsPatterns.probability,GibbsPatterns.mass,occupation,Gibbs.partition,if_true,z]
  push_cast
  congr 1
  exact Finset.sum_congr rfl (fun s _=>by by_cases h : s i=false <;> simp [h])

private def unpinned (n : ℕ) : Fin (n+1) ≃ Free (pins (0:Fin (n+1))) where
  toFun j := ⟨j,by simp⟩
  invFun j := j.val
  left_inv _ := rfl
  right_inv _ := rfl

private theorem full (s : Bits (n+1)) :
    extend (pins 0) (fun _=>false) (label (unpinned n) s)=s := by
  funext i
  simp [extend,label,Equiv.arrowCongr,unpinned]

private def shift {n : ℕ} (i : Fin n) : Free (pins i) ≃ Free (pins i.succ) where
  toFun j := ⟨j.val.succ,by simpa using j.property⟩
  invFun j := by
    have ge : i.succ ≤ j.val := le_of_not_gt (fun h=>j.property ((mem_pins ..).mpr h))
    have pos : 0<j.val.val := by have := Fin.le_iff_val_le_val.mp ge; simp only [Fin.val_succ] at this; omega
    let k : Fin n := ⟨j.val.val-1,by have := j.val.isLt; omega⟩
    exact ⟨k,by
      rw [mem_pins,not_lt]
      change i.val≤j.val.val-1
      have := Fin.le_iff_val_le_val.mp ge; simp only [Fin.val_succ] at this; omega⟩
  left_inv j := by apply Subtype.ext; apply Fin.ext; simp
  right_inv j := by
    apply Subtype.ext; apply Fin.ext
    have no := j.property
    simp only [mem_pins,not_lt,Fin.le_iff_val_le_val,Fin.val_succ] at no
    change j.val.val-1+1=j.val.val
    omega

private theorem shifted {n : ℕ} (i : Fin n) (s : Free (pins i)→Bool) :
    extend (pins i.succ) (fun _=>false) (label (shift i) s) =
    Fin.cons false (extend (pins i) (fun _=>false) s) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [extend]
  | succ j =>
    by_cases before : j < i
    · simp [extend,before]
    · simp [extend,before,label,Equiv.arrowCongr,shift]

private theorem first_marginal (E : Bits (n+1)→ℕ) : occupation E 0=ThermalPinning.marginal E z := by
  unfold occupation ThermalPinning.marginal
  congr 1
  rw [←(Fin.consEquiv (fun _ : Fin (n+1)=>Bool)).sum_comp (fun s=>if s 0=false then z^(E s) else 0),
    Fintype.sum_prod_type,Fintype.sum_bool]
  simp [Fin.consEquiv,Gibbs.partition,sector]

/-- The next observed zero has the Gibbs probability on the actual free
coordinates, with all and only the strictly earlier indices set to false. -/
theorem prefix_occupation (d : ℕ) (E : Bits d→ℕ) (i : Fin d) :
    occupation (fun s=>E (extend (pins i) (fun _=>false) s)) (target i)=probabilities d E i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change occupation (fun s=>E (extend (pins 0) (fun _=>false) s)) (unpinned n 0)=_
      rw [reindex (unpinned n) E _ (fun s=>congrArg E (full s)) 0,first_marginal]
      rfl
    | succ i =>
      let F := fun s=>E (extend (pins i.succ) (fun _=>false) s)
      let H := fun s=>sector E false (extend (pins i) (fun _=>false) s)
      have agreement (s) : F (label (shift i) s)=H s := congrArg E (shifted i s)
      change occupation F (shift i (target i))=_
      rw [reindex (shift i) H F agreement]
      exact ih _ i

theorem gibbs_row {d : ℕ} (E : Bits d→ℕ) (i : Fin d) :
    GibbsPatterns.probability (fun s=>E (extend (pins i) (fun _=>false) s)) (3/4:ℝ)
      (fun s=>s (target i)=false)=(probabilities d E i:ℝ) := by
  rw [real_occupation,prefix_occupation]

end PhysicalPnp.WarmCoinSamplerPrefix
