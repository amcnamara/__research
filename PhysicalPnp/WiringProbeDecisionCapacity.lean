import PhysicalPnp.WiringProbeRecoveryRaw

/-! For 12+3j rows, losing the identity of two rows can change SAT itself.
The remaining rows form independent satisfiable triangles. Both matched
files have the same public rail and identical length. -/
namespace PhysicalPnp.WiringProbeExchange.DecisionCapacity

open SharingCircle (Order rot word Reduced)
open Recovery (signature readings digits)

private abbrev Stations (j : ℕ) := Fin 12 ⊕ (Fin j × Fin 3)
private abbrev count (j : ℕ) := 12+j*3
private def ordinary (j : ℕ) : Stations j ≃ Fin (count j) :=
  ((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv

private def baseRail (j : ℕ) : Equiv.Perm (Stations j) :=
  (rot 12).sumCongr ((Equiv.refl _).prodCongr (rot 3))
private def baseDest (j : ℕ) (b : Bool) : Equiv.Perm (Stations j) :=
  (wiring b).sumCongr ((Equiv.refl _).prodCongr (rot 3).symm)

private def move (e : α ≃ β) (p : Equiv.Perm α) : Equiv.Perm β := (e.symm.trans p).trans e
@[simp] private theorem move_at (e : α ≃ β) (p : Equiv.Perm α) (s : α) :
    move e p (e s)=e (p s) := by simp [move]

private def filler (i : Fin 3) := decide (i=0)
private theorem triangle : ∀ i, (filler i).toNat+(filler (rot 3 i)).toNat+
    (filler ((rot 3).symm i)).toNat=1 := by decide

private theorem outcome (e : Stations j ≃ Fin (count j)) (b : Bool) :
    HistoryCNF.BinarySAT (word (move e (baseRail j)) (move e (baseDest j b))) ↔ b=true := by
  rw [SharingCircle.word_iff]
  cases b with
  | false =>
    refine ⟨?_,by simp⟩
    rintro ⟨x,checks⟩
    apply (no_natural (fun i => (x (e (Sum.inl i))).toNat) ?_).elim
    intro i
    simpa only [move_at,baseRail,baseDest,Equiv.sumCongr_apply,Sum.map_inl] using checks (e (Sum.inl i))
  | true =>
    refine ⟨fun _ => rfl,fun _ => ?_⟩
    obtain ⟨x,ok⟩ := (SharingCircle.word_iff ..).mp ((file_iff true).mpr rfl)
    let model : Stations j → Bool := Sum.elim x (fun t => filler t.2)
    refine ⟨model ∘ e.symm,?_⟩
    intro i
    obtain ⟨s,rfl⟩ := e.surjective i
    simp only [Function.comp_apply,Equiv.symm_apply_apply,move_at]
    cases s with
    | inl i => exact ok i
    | inr t => exact triangle t.2

private abbrev first (j : ℕ) : Stations j := Sum.inl 0
private abbrev other (j : ℕ) : Stations j := Sum.inl 10
private theorem different (j : ℕ) : first j≠other j :=
  Sum.inl_injective.ne (by decide : (0 : Fin 12)≠10)

private theorem base_swap (s : Stations j) :
    baseDest j true s=baseDest j false (Equiv.swap (first j) (other j) s) := by
  cases s with
  | inl i =>
    have h := (Sum.inl_injective (β:=Fin j × Fin 3)).map_swap (0:Fin 12) 10 i
    rw [←h]
    rfl
  | inr t => rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]; rfl

private theorem moved_swap (e : Stations j ≃ Fin (count j)) :
    (move e (baseDest j true) : Fin (count j) → Fin (count j)) =
      move e (baseDest j false) ∘ Equiv.swap (e (first j)) (e (other j)) := by
  funext i
  obtain ⟨s,rfl⟩ := e.surjective i
  rw [Function.comp_apply,←e.injective.map_swap,move_at,move_at,base_swap]

private theorem place {a b : Fin (count j)} (ne : a≠b) :
    ∃ e : Stations j ≃ Fin (count j), e (first j)=a ∧ e (other j)=b := by
  let start := ordinary j
  let one := start.trans (Equiv.swap (start (first j)) a)
  have at_a : one (first j)=a := by simp [one]
  have away : one (other j)≠a := at_a ▸ (one.injective.ne (different j).symm)
  refine ⟨one.trans (Equiv.swap (one (other j)) b),?_,Equiv.swap_apply_left ..⟩
  simp [Equiv.trans_apply,at_a,Equiv.swap_apply_of_ne_of_ne away.symm ne]

/-- A shared rail is public. The channel weights are fixed for all rail and
copy installations at this size. The observer receives every possible trial. -/
def PreservesSAT {R : Type*} [CommRing R] (weights : Fin k → Fin n → R) : Prop :=
  ∀ rail p q : Order n, readings rail weights p=readings rail weights q →
    (HistoryCNF.BinarySAT (word rail p) ↔ HistoryCNF.BinarySAT (word rail q))

theorem collision {R : Type*} [CommRing R] (weights : Fin k → Fin (count j) → R)
    {a b : Fin (count j)} (ne : a≠b) (same : signature weights a=signature weights b) :
    ∃ rail p q : Order (count j), HistoryCNF.BinarySAT (word rail p) ∧
      ¬ HistoryCNF.BinarySAT (word rail q) ∧ (word rail p).length=(word rail q).length ∧
      readings rail weights p=readings rail weights q := by
  obtain ⟨e,ea,eb⟩ := place ne
  let rail := move e (baseRail j)
  refine ⟨rail,_,_,(outcome e true).mpr rfl,fun h => Bool.noConfusion ((outcome e false).mp h),
    SharingCircle.same_length ..,?_⟩
  funext c trial
  apply sub_eq_zero.mp
  change score rail (move e (baseDest j true)) _ _ - score rail (move e (baseDest j false)) _ _=0
  rw [moved_swap,ea,eb,exchange_delta _ _ _ _ ne]
  have same_c : weights c a=weights c b := congrFun same c
  rw [same_c,sub_self,zero_mul]

theorem decides_iff {R : Type*} [CommRing R] (weights : Fin k → Fin (count j) → R) :
    PreservesSAT weights ↔ Function.Injective (signature weights) := by
  constructor
  · intro correct a b equal
    by_contra ne
    obtain ⟨rail,p,q,yes,no,_,same⟩ := collision weights ne equal
    exact no ((correct rail p q same).mp yes)
  · intro labels rail p q same
    obtain rfl := (Recovery.readings_iff rail weights).mpr labels same
    rfl

theorem nine_capacity (j k : ℕ) :
    (∃ weights : Fin k → Fin (12+j*3) → ZMod 9, PreservesSAT weights) ↔ 12+j*3≤9^k := by
  constructor
  · rintro ⟨weights,h⟩
    have bound := Fintype.card_le_of_injective _ ((decides_iff weights).mp h)
    simpa using bound
  · intro enough
    exact ⟨digits enough,(decides_iff _).mpr (Recovery.digits_injective enough)⟩

end PhysicalPnp.WiringProbeExchange.DecisionCapacity
