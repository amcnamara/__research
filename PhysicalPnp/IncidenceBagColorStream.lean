import PhysicalPnp.IncidenceBagColorFiles

/-! A fixed finite-state receiver for twin demands. The two bits of a
position arrive consecutively. A found empty pair stays latched. -/
namespace PhysicalPnp.IncidenceBag.Color.Twins

open ShellGrowthControl

abbrev Receiver := Bool × Option Bool

def receive : Receiver → Option Bool → Receiver
  | q,none => q
  | (hit,none),some b => (hit,some (!b))
  | (hit,some first),some b => (hit || (first && !b),none)

def detector (G : Rooted V) : Inlet G Receiver where
  initial _ := (false,none)
  update _ r i b := receive (r i) b
  local_rule _ _ _ i _ near := by rw [near i (Or.inl rfl)]
  read := Prod.fst

private def seen (f : Bits (n*2)) (j : ℕ) :=
  decide (∃ i : Fin n, i.val<j ∧ f (site i false)=false ∧ f (site i true)=false)

private theorem following (f : Bits (n*2)) (j : Fin n) :
    seen f (j.val+1) = (seen f j.val || (!f (site j false) && !f (site j true))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [seen,decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨i,lt,off⟩
    by_cases eq:i=j
    · exact Or.inr (eq ▸ off)
    · have ne:i.val≠j.val:=fun h => eq (Fin.ext h)
      exact Or.inl ⟨i,by omega,off⟩
  · rintro (⟨i,lt,off⟩|off)
    · exact ⟨i,by omega,off⟩
    · exact ⟨j,by omega,off⟩

private theorem even_sample (f : Bits (n*2)) (j : Fin n) :
    sample f (2*j.val)=some (f (site j false)) := by
  have left : 2*j.val<n*2 := by have:=j.isLt; omega
  simp only [sample,dif_pos left]
  apply congrArg (some ∘ f)
  exact Fin.ext (by simp [site,numbering,finProdFinEquiv,finTwoEquiv])

private theorem odd_sample (f : Bits (n*2)) (j : Fin n) :
    sample f (2*j.val+1)=some (f (site j true)) := by
  have right : 2*j.val+1<n*2 := by have:=j.isLt; omega
  simp only [sample,dif_pos right]
  apply congrArg (some ∘ f)
  exact Fin.ext (by simp [site,numbering,finProdFinEquiv,finTwoEquiv,Nat.add_comm])

theorem after_pairs [DecidableEq V] (G : Rooted V) (f : Bits (n*2)) (j : ℕ) (fit : j≤n) :
    (detector G).run f (2*j) G.root=(seen f j,none) := by
  induction j with
  | zero => simp [Inlet.run,detector,seen]
  | succ j ih =>
    let i : Fin n:=⟨j,by omega⟩
    have h:=ih (by omega)
    rw [show 2*(j+1)=2*j+1+1 by omega]
    simp only [Inlet.run,detector,if_true,ite_true] at h ⊢
    change receive (receive _ (sample f (2*j))) (sample f (2*j+1))=_
    rw [h,even_sample f i,odd_sample f i,following f i]
    rfl

theorem exact_time [DecidableEq V] (G : Rooted V) (k : ℕ) (f : Bits (Cycle.size k*2)) :
    (detector G).output f (Cycle.size k*2)=scan f := by
  change ((detector G).run f _ G.root).1=_
  have measured := (congrArg (fun t => (detector G).run f t G.root) (Nat.mul_comm (Cycle.size k) 2)).trans
    (after_pairs G f (Cycle.size k) le_rfl)
  rw [measured]
  apply Bool.eq_iff_iff.mpr
  rw [scan_correct,request]
  simp [seen,Hole]

/-- Exact physical time after streaming starts. This is a demand protocol
for the fixed pair layout; the full CNF file is a distinct input protocol. -/
theorem minimum {V : Type} [DecidableEq V] (G : Rooted V) (k : ℕ) :
    (∀ f : Bits (Cycle.size k*2),(detector G).output f (Cycle.size k*2)=scan f) ∧
    ∀ (Q : Type) (C : Inlet G Q) t,
      (∀ f : Bits (Cycle.size k*2),C.output f t=scan f) → Cycle.size k*2 ≤ t :=
  ⟨exact_time G k,fun _ C t h => serial_lower C k t h⟩

end PhysicalPnp.IncidenceBag.Color.Twins
