import PhysicalPnp.BalancedCoverSource

/-! On the source board equal wire names are already identified. Changing
one shared data weight still changes a private wire at every literal
occurrence. The argument allows arbitrary signed intermediate weights. -/
namespace PhysicalPnp.BalancedCoverSource
open WiringSATTriples
open LocalReferenceSpin (Occ)

private theorem gate_sum (k : ℕ) (x : Site (clauses k)→ℤ) (ok : Rows (compile (clauses k)) x)
    (g : Occ (clauses k)) :
    x (aux _ g 0)+x (aux _ g 1)+x (neg k)=2 := by
  let F := clauses k
  let t : SharingCircle.Triple (Site F) := ⟨aux F g 0,aux F g 1,data F (LocalReferenceSpin.literal F g).1
    (!(LocalReferenceSpin.literal F g).2)⟩
  have h : t∈gate F g := by simp [t,gate]
  have inF : t∈compile F := List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,occurrence_mem F g,h⟩)
  simpa only [t,F,lit,Bool.not_true,neg] using ok t inF

private def owner (F : LocalReferenceSpin.Formula n) : Site F→Option (Occ F)
  | .inr (.inr (.inr (g,_))) => some g
  | _ => none

theorem move_lower (k : ℕ) (x y : Site (clauses k)→ℤ)
    (hx : Rows (compile (clauses k)) x) (hy : Rows (compile (clauses k)) y) (change_ : x (neg k)≠y (neg k)) :
    2*(k+1)+1≤hammingDist x y := by
  classical
  let F := clauses k
  let which (g : Occ F) : Fin 3 := if x (aux F g 0)=y (aux F g 0) then 1 else 0
  have changed (g : Occ F) : x (aux F g (which g))≠y (aux F g (which g)) := by
    have X:=gate_sum k x hx g
    have Y:=gate_sum k y hy g
    by_cases e : x (aux F g 0)=y (aux F g 0)
    · simp only [which,if_pos e]
      dsimp only [F] at e ⊢
      omega
    · simpa only [which,if_neg e] using e
  let f : Unit ⊕ Occ F→Site F := Sum.elim (fun _=>neg k) (fun g=>aux F g (which g))
  have inj : Function.Injective f := by
    rintro (⟨⟩|a) (⟨⟩|b) h
    · rfl
    · have eq := congrArg (owner F) h
      change none=some b at eq;contradiction
    · have eq := congrArg (owner F) h
      change some a=none at eq;contradiction
    · have eq := congrArg (owner F) h
      exact congrArg Sum.inr (Option.some.inj eq)
  let moved := Finset.univ.filter (fun v=>x v≠y v)
  have into (i) : f i∈moved := by
    apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,?_⟩
    cases i with
    | inl u => exact change_
    | inr g => exact changed g
  have count := Fintype.card_le_of_injective (fun i=>(⟨f i,into i⟩ : ↥moved))
    (fun _ _ h=>inj (congrArg Subtype.val h))
  have size : Fintype.card (Occ F)=2*(k+1) := by
    change Fintype.card ((c : Fin (clauses k).length) × Fin (clauses k)[c].length)=_
    rw [Fintype.card_sigma]
    calc
      _ = ∑ _c : Fin (clauses k).length,2 :=
        Finset.sum_congr rfl (fun c _=>(Fintype.card_fin _).trans (lengths k c))
      _ = _ := by simp [clauses,Nat.mul_comm]
  change _≤moved.card
  simpa only [Fintype.card_sum,Fintype.card_unit,size,Fintype.card_coe,Nat.add_comm 1] using count

theorem no_small_path (k steps : ℕ) (path : ℕ→Site (clauses k)→ℤ)
    (start : path 0=setting k) (rows : ∀j≤steps,Rows (compile (clauses k)) (path j))
    (small : ∀j<steps,hammingDist (path j) (path (j+1))<2*(k+1)+1) :
    ¬Split (compile (clauses k)) (path steps) := by
  have locked (j : ℕ) (hj : j≤steps) : path j (neg k)=1 := by
    induction j with
    | zero => rw [start];rfl
    | succ j ih =>
      have keep : path j (neg k)=path (j+1) (neg k) := by
        by_contra drift
        have low:=move_lower k _ _ (rows j (by omega)) (rows (j+1) hj) drift
        have high:=small j (by omega)
        omega
      exact keep ▸ ih (by omega)
  intro finish
  have val_:=split_neg k _ finish
  have old:=locked steps le_rfl
  omega

end PhysicalPnp.BalancedCoverSource
