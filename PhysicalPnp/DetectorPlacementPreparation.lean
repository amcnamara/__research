import PhysicalPnp.DetectorPlacementPreparationBits
import PhysicalPnp.ClauseLocalBlocksPack

/-! Preparation of one detector pulse from the original binary formula and a bounded
fair-bit tape. The output lists the distinct lit sites in dense numeric coordinates. -/
namespace PhysicalPnp.DetectorPlacement.Preparation

open Std.Sat (CNF)
open ClauseEnergyPolynomial (Meter)
open private unique unique_value unique_work from PhysicalPnp.ClauseWalshTemplateCost

private def clauseSites (c : CNF.Clause (Fin n)) : Meter (List (Site n)) :=
  let u := unique (c.map signal)
  ⟨beacon::u.value,u.work+3*c.length+3⟩

private theorem clauseSites_set (c : CNF.Clause (Fin n)) :
    (clauseSites c).value.toFinset=row c := by
  ext site
  simp [clauseSites,unique_value,row]

private theorem clauseSites_nodup (c : CNF.Clause (Fin n)) :
    (clauseSites c).value.Nodup := by
  simp [clauseSites,unique_value,signal,beacon,List.nodup_dedup]

private theorem clauseSites_work (c : CNF.Clause (Fin n)) :
    (clauseSites c).work ≤ (c.length+1)^2+3*c.length+3 := by
  have bound := unique_work (c.map signal)
  simpa only [clauseSites,List.length_map] using
    Nat.add_le_add_right (Nat.add_le_add_right bound (3*c.length)) 3

/-- Count down whole clause records. Only the selected row's literal list is traversed. -/
private def clauseAt : CNF (Fin n) → ℕ → Meter (List (Site n))
  | [],_ => ⟨[anchor,beacon],3⟩
  | c::_,0 =>
    let r := clauseSites c
    ⟨r.value,r.work+2⟩
  | _::cs,j+1 =>
    let r := clauseAt cs j
    ⟨r.value,r.work+3⟩

private theorem clauseAt_set (F : CNF (Fin n)) (j : ℕ) :
    (clauseAt F j).value.toFinset = (F.map row)[j]?.getD filler := by
  induction F generalizing j with
  | nil => simp [clauseAt,filler]
  | cons c cs ih => cases j <;> simp [clauseAt,clauseSites_set,ih]

private theorem clauseAt_nodup (F : CNF (Fin n)) (j : ℕ) : (clauseAt F j).value.Nodup := by
  induction F generalizing j with
  | nil => simp [clauseAt,anchor,beacon]
  | cons c cs ih => cases j <;> simp [clauseAt,clauseSites_nodup,ih]

private theorem clauseAt_work (F : CNF (Fin n)) (j : ℕ) :
    (clauseAt F j).work ≤ 5*(LocalCNF.records F+1)^2 := by
  induction F generalizing j with
  | nil => simp [clauseAt,LocalCNF.records]
  | cons c cs ih =>
    have budget : LocalCNF.records (c::cs)=1+c.length+LocalCNF.records cs := rfl
    rw [budget]
    cases j with
    | zero =>
      change (clauseSites c).work+2 ≤ _
      nlinarith only [clauseSites_work c,Nat.zero_le c.length,Nat.zero_le (LocalCNF.records cs),
        Nat.zero_le (c.length*LocalCNF.records cs),Nat.zero_le (c.length^2),
        Nat.zero_le ((LocalCNF.records cs)^2)]
    | succ j =>
      change (clauseAt cs j).work+3 ≤ _
      nlinarith only [ih j,Nat.zero_le c.length,Nat.zero_le (LocalCNF.records cs),
        Nat.zero_le (c.length*LocalCNF.records cs),Nat.zero_le (c.length^2)]

/-- Public numeric slots use the anchor first, then one signed pair per variable, then
one beacon-bearing pulse per clause. The remaining fair-bit addresses emit the filler. -/
def selected (F : CNF (Fin n)) : ℕ → Meter (List (Site n))
  | 0 => ⟨[anchor],2⟩
  | j+1 =>
    if h : j<n then ⟨[signal (⟨j,h⟩,false),signal (⟨j,h⟩,true)],5⟩ else
    let r := clauseAt F (j-n)
    ⟨r.value,r.work+4⟩

private theorem base_lookup (F : CNF (Fin n)) (j : ℕ) :
    (selected F j).value.toFinset = (patterns F)[j]?.getD filler := by
  cases j with
  | zero => simp [selected,patterns]
  | succ j =>
    simp only [patterns,List.getElem?_cons_succ]
    by_cases h : j<n
    · rw [List.getElem?_append_left (by simpa using h)]
      simp [selected,h,pair,List.getElem?_eq_getElem (by simpa using h : j<(List.finRange n).length)]
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h)]
      simp [selected,h,clauseAt_set]

/-- Lookup correctness, including every padding ticket; out-of-range numeric lookups
also default to the same filler. The finite fair-bit reader only uses in-range slots. -/
theorem selected_set (F : CNF (Fin n)) (j : ℕ) :
    (selected F j).value.toFinset=(padded F)[j]?.getD filler := by
  rw [base_lookup,padded]
  by_cases h : j<(patterns F).length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega),
      List.getElem?_replicate]
    split <;> rfl

theorem selected_nodup (F : CNF (Fin n)) (j : ℕ) : (selected F j).value.Nodup := by
  cases j with
  | zero => simp [selected]
  | succ j =>
    by_cases h : j<n <;> simp [selected,h,signal,clauseAt_nodup]

theorem selected_work (F : CNF (Fin n)) (j : ℕ) :
    (selected F j).work ≤ 5*(LocalCNF.records F+1)^2+5 := by
  cases j with
  | zero => simp [selected]
  | succ j =>
    by_cases h : j<n
    · simp [selected,h]
    · simp only [selected,dif_neg h]
      have bound := clauseAt_work F (j-n)
      omega

end PhysicalPnp.DetectorPlacement.Preparation
