import PhysicalPnp.HistoryBoundaryMonotone
import PhysicalPnp.HistoryBoundaryLinear

/-! A nonlinear two-input update attains the largest possible minimum
witness weight, even though one maximal trajectory decides the file.
The witness of length d must consist entirely of ones. -/
namespace PhysicalPnp.HistoryBoundaryConjunction

def rule : Rule Bool := fun _ c r => c && r

def device : LocalDevice where
  State := Bool
  load _ m := match m with | .bit b => b | .delimiter => true | .blank => false
  tick := rule
  read := id
  quiescent := rfl

instance : Preorder device.State := inferInstanceAs (Preorder Bool)

theorem increasing : HistoryBoundaryMonotone.Increasing device where
  pins _ := by change (false ≤ true) ∧ (false ≤ true); decide
  tick := by
    intro _ b c _ y z _ by_ cz
    change (b && c) ≤ (y && z)
    change b ≤ y at by_
    change c ≤ z at cz
    apply Bool.le_iff_imp.mpr
    intro yes
    have both := Bool.and_eq_true_iff.mp yes
    exact Bool.and_eq_true_iff.mpr ⟨Bool.le_iff_imp.mp by_ both.1,Bool.le_iff_imp.mp cz both.2⟩
  accept := by
    intro a b h ha
    change a ≤ b at h
    change a = true at ha
    change b = true
    subst a
    exact Bool.eq_true_of_true_le h

theorem interval (row : ℤ → Bool) (d : ℕ) (i : ℤ) :
    evolve rule row d i = true ↔ ∀ j : ℕ, j≤d → row (i+j)=true := by
  induction d generalizing i with
  | zero => simp [evolve]
  | succ d ih =>
    simp only [evolve,tickLine,rule,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨here,next⟩ j short
      cases j with
      | zero => exact here 0 (Nat.zero_le _)
      | succ j =>
        have hit := next j (by omega)
        simpa only [Nat.cast_succ,show i+(j+1:ℤ)=i+1+j by omega] using hit
    · intro all_
      exact ⟨fun j h => all_ j (by omega),fun j h => by
        have hit := all_ (j+1) (by omega)
        simpa only [Nat.cast_succ,show i+((j:ℤ)+1)=i+1+j by omega] using hit⟩

private theorem at_bit (z : Word) (j : ℕ) :
    Verification.loadPair device [] z ((j:ℤ)+1) = z[j]?.getD false := by
  have positive : ¬ (j:ℤ)+1<0 := by omega
  have idx : ((j:ℤ)+1).toNat=j+1 := by omega
  simp only [Verification.loadPair,layout,positive,if_false,List.map_nil,List.nil_append,
    List.singleton_append,idx,List.getElem?_cons_succ,List.getElem?_map]
  cases h : z[j]? <;> rfl

theorem accepts_exactly_ones (z : Word) (d : ℕ) (short : z.length≤d) :
    evolve rule (Verification.loadPair device [] z) d 0=true ↔ z=List.replicate d true := by
  rw [interval]
  constructor
  · intro all_
    have bit (j : ℕ) (hj : j<d) : z[j]?=some true := by
      have hit := all_ (j+1) (by omega)
      rw [Nat.cast_succ,zero_add,at_bit] at hit
      cases val : z[j]? with
      | none => simp [val] at hit
      | some b => simp_all
    have len : z.length=d := by
      by_contra ne
      have end_ := bit z.length (by omega)
      simp at end_
    apply List.ext_getElem
    · simpa using len
    · intro i hi _
      have got := bit i (by omega)
      rw [List.getElem?_eq_getElem hi] at got
      simpa using got
  · rintro rfl j hj
    cases j with
    | zero => rfl
    | succ j =>
      rw [Nat.cast_succ,zero_add,at_bit,List.getElem?_eq_getElem (by simp; omega)]
      simp

def file (d : ℕ) := HistoryWriter.Logical.file device HistoryBoundaryCorrelations.labels [] d d 0

theorem all_lengths (d : ℕ) :
    HistoryCNF.binarySATLanguage (file d)=true ∧
    HistoryBoundaryMonotone.evaluate device [] d d=(true,d^2) := by
  have agrees := HistoryBoundaryMonotone.top_file device increasing HistoryBoundaryCorrelations.labels [] d d 0 (by simp)
  have yes := (accepts_exactly_ones (List.replicate d true) d (by simp)).mpr rfl
  have sat : HistoryCNF.binarySATLanguage (file d)=true := agrees.trans yes
  exact ⟨sat,(HistoryBoundaryMonotone.one_trajectory device increasing HistoryBoundaryCorrelations.labels []
    d d 0 (by simp)).trans (by rw [←file,sat])⟩

theorem low_weight_fails (d : ℕ) (z : Word) (short : z.length ≤ d) (few : z.count true < d) :
    evolve rule (Verification.loadPair device [] z) d 0 = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  rw [(accepts_exactly_ones z d short).mp yes] at few
  simp at few

end PhysicalPnp.HistoryBoundaryConjunction
