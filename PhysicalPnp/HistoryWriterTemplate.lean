import PhysicalPnp.BinarySATReduction

/-! A tableau whose input-dependent records are exactly the signs of a public
prefix of unary clauses. At a fixed input length the remaining finite formula
depends only on the verifier and its two bounds. The ordinary canonical binary
serializer can therefore copy the original input bits into fixed positions. -/

namespace PhysicalPnp.HistoryWriter.Template

open Std.Sat HistoryCNF LocalCNF
open private Source Source.fixed Source.cert source pin top sat_relabel from PhysicalPnp.HistoryCNF

abbrev Name (n k w d : ℕ) := Fin n ⊕ Var k w d

def index (n k w d : ℕ) : Name n k w d ≃ Fin (n+variableCount k w d) :=
  ((Equiv.refl _).sumCongr (numbering k w d)).trans finSumFinEquiv

/-- One finite table lookup specifies the possible initial states at a public input cell. -/
def port (e : S ≃ Fin k) (load : Mark → S) (j : Fin (2*d+1)) (i : Fin n) :
    CNF (Name n k w d) :=
  [[(.inl i,true),(.inr (cell (0,j,e (load (.bit false)))),true)],
   [(.inl i,false),(.inr (cell (0,j,e (load (.bit true)))),true)]]

def loading (D : LocalDevice) (e : D.State ≃ Fin k) (n w d : ℕ)
    (j : Fin (2*d+1)) : CNF (Name n k w d) :=
  let p : ℤ := (j.val:ℤ)-d
  let load := D.load (decide (p=0))
  if h : 0≤p ∧ p.toNat<n then port e load j ⟨_,h.2⟩
  else (pin e load j (source (List.replicate n false) w p)).relabel Sum.inr

def fixed (D : LocalDevice) (e : D.State ≃ Fin k) (n w d : ℕ) : CNF (Name n k w d) :=
  (boundary k w d).relabel Sum.inr ++ each (loading D e n w d) ++
    (transitions e D.tick d).relabel (Sum.inr ∘ cell) ++
    (outputPins e D.read d).relabel (Sum.inr ∘ cell)

def units (bits : Fin n→Bool) : CNF (Name n k w d) :=
  each fun i : Fin n => [[(.inl i,bits i)]]

def formula (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ) :
    CNF (Fin (x.length+variableCount k w d)) :=
  (units (fun i => x[i.val]) ++ fixed D e x.length w d).relabel (index ..)

private theorem source_input (x : Word) (w : ℕ) (p : ℤ) (h : 0≤p ∧ p.toNat < x.length) :
    source x w p = Source.fixed (.bit x[p.toNat]) := by
  have i := h.2
  have b : p.toNat < (x.map Mark.bit).length := by simpa using i
  simp [source,not_lt.mpr h.1,show p.toNat<x.length+1 by omega,List.getElem_append_left b]

private theorem source_outside (x : Word) (w : ℕ) (p : ℤ) (outside : ¬ (0≤p ∧ p.toNat<x.length)) :
    source x w p = source (List.replicate x.length false) w p := by
  by_cases neg : p<0
  · simp [source,neg]
  have h : x.length≤p.toNat := by omega
  by_cases eq : p.toNat=x.length
  · simp [source,neg,eq,List.getElem_append_right]
  · have past : ¬p.toNat<x.length+1 := by omega
    simp [source,neg,past]

private theorem load_eval (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ)
    (a : Name x.length k w d→Bool) (pins : ∀ i : Fin x.length, a (.inl i)=x[i.val])
    (j : Fin (2*d+1)) :
    (loading D e x.length w d j).eval a =
      (pin e (D.load (decide ((j.val:ℤ)-d=0))) j (source x w ((j.val:ℤ)-d))).eval
        (a ∘ Sum.inr) := by
  let p : ℤ := (j.val:ℤ)-d
  by_cases h : 0≤p ∧ p.toNat<x.length
  · rw [loading, dif_pos h, source_input x w p h]
    have hv := pins ⟨_,h.2⟩
    cases b : x[p.toNat] <;> simp_all [port,pin,p]
  · rw [loading,dif_neg h,source_outside x w p h,CNF.eval_relabel]

private theorem fixed_eval (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ)
    (a : Name x.length k w d→Bool) (pins : ∀ i : Fin x.length, a (.inl i)=x[i.val]) :
    (fixed D e x.length w d).eval a = (named D e x w d).eval (a ∘ Sum.inr) := by
  have load : (each (loading D e x.length w d)).eval a = (top D e x w d).eval (a ∘ Sum.inr) := by
    apply Bool.eq_iff_iff.mpr
    simp only [top,eval_each]
    exact forall_congr' fun i => congrArg (·=true) (load_eval D e x w d a pins i) |> Iff.of_eq
  simp only [fixed,named,CNF.eval_append,CNF.eval_relabel,load]
  rfl

private theorem eval_units (x : Word) (a : Name x.length k w d → Bool) :
    (units (fun i : Fin x.length=>x[i.val])).eval a=true ↔ ∀i : Fin x.length, a (.inl i)=x[i.val] := by
  simp [units]

/-- The fresh public names are determined by the input. Existentially removing them
recovers precisely the original bounded-history satisfiability question. -/
theorem sat_iff (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ) :
    (∃ a,(formula D e x w d).eval a=true) ↔ ∃ a,(encode D e x w d).eval a=true := by
  rw [formula,encode,sat_relabel,sat_relabel]
  constructor
  · rintro ⟨a,h⟩
    simp only [CNF.eval_append,Bool.and_eq_true] at h
    exact ⟨a ∘ Sum.inr,(fixed_eval D e x w d a ((eval_units x a).mp h.1)) ▸ h.2⟩
  · rintro ⟨old,h⟩
    let a : Name x.length k w d → Bool := Sum.elim (fun i=>x[i.val]) old
    have pins : ∀i : Fin x.length, a (.inl i)=x[i.val] := fun _=>rfl
    exact ⟨a,by rw [CNF.eval_append,Bool.and_eq_true,fixed_eval D e x w d a pins];
                exact ⟨(eval_units x a).mpr pins,h⟩⟩

theorem records_bound (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ) :
    records (formula D e x w d) ≤ 2*x.length+recordBound k w d := by
  have ub : records (units (k:=k) (d:=d) (w:=w) fun i : Fin x.length=>x[i.val]) ≤ x.length*2 :=
    records_each _ _ fun _=>le_rfl
  have bound : records (boundary k w d) ≤ w*3 :=
    (records_each _ 3 fun _=>le_rfl).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have tb : records (each (loading D e x.length w d)) ≤ (2*d+1)*11 := by
    apply records_each
    intro j
    simp only [loading]; split
    · simp [port,records]
    · simp only [records_relabel]
      cases source (List.replicate x.length false) w ((j.val:ℤ)-d) <;> simp [pin,records]
  simp only [formula,fixed,records_relabel,records_append,recordBound]
  have t := transition_records e D.tick d
  have o := output_records e D.read d
  omega

end PhysicalPnp.HistoryWriter.Template
