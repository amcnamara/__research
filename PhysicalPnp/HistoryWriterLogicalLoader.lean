import PhysicalPnp.HistoryWriterLogicalNames

/-! Match the five consecutive sections of initial tape cells to the centered
history window. The center may be an input bit or the delimiter, depending
on whether the public input is empty. -/
namespace PhysicalPnp.HistoryWriter.Logical

open Std.Sat LocalCNF HistoryCNF
open private Source Source.fixed Source.cert source pin top from PhysicalPnp.HistoryCNF

private def rowAt (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ)
    (j : Fin (2*d+1)) : CNF Word :=
  (pin e (D.load (decide ((j.val : ℤ)-d=0))) j (source x w ((j.val : ℤ)-d))).relabel spell

private theorem fixed_row (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ)
    (j : Fin (2*d+1)) (m : Mark) (hit : source x w ((j.val:ℤ)-d) = Source.fixed m) :
    rowAt D e x w d j = unit (node 0 j.val (e (D.load (decide ((j.val:ℤ)-d=0)) m))) := by
  rw [rowAt,hit]
  rfl

private theorem left_row (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ)
    (j : Fin (2*d+1)) (h : j.val < d) :
    rowAt D e x w d j = unit (node 0 j.val (e (D.load false .blank))) := by
  have neg : (j.val:ℤ)-d < 0 := by omega
  rw [fixed_row D e x w d j .blank (by simp [source,neg])]
  simp [ne_of_lt neg]

private theorem input_row (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ)
    (j : Fin (2*d+1)) (i : Fin x.length) (at_ : j.val = d+i.val) :
    rowAt D e x w d j = unit (node 0 (d+i.val) (e (D.load (decide (i.val=0)) (.bit (x.get i))))) := by
  have pos : (j.val:ℤ)-d = i.val := by omega
  have lt : i.val < (x.map Mark.bit).length := by simp
  have hit : source x w ((j.val:ℤ)-d) = Source.fixed (.bit (x.get i)) := by
    rw [pos]
    simp [source,show i.val < x.length+1 by omega,List.getElem_append_left lt,List.get_eq_getElem]
  rw [fixed_row D e x w d j _ hit,pos,at_]
  simp

private theorem delim_row (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ)
    (j : Fin (2*d+1)) (at_ : j.val = d+x.length) :
    rowAt D e x w d j = delimiter D e x.length d := by
  have pos : (j.val:ℤ)-d = x.length := by omega
  have hit : source x w ((j.val:ℤ)-d) = Source.fixed .delimiter := by
    simp [pos,source,List.getElem_append_right]
  rw [fixed_row D e x w d j _ hit,pos,at_]
  simp [delimiter]

private theorem cert_row (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ)
    (j : Fin (2*d+1)) (i : Fin w) (at_ : j.val = d+x.length+1+i.val) :
    rowAt D e x w d j = certRow D e (d+x.length+1+i.val) i.val := by
  have pos : (j.val:ℤ)-d = ((x.length+1+i.val : ℕ):ℤ) := by omega
  have away : (j.val:ℤ)-d ≠ 0 := by omega
  have hit : source x w ((j.val:ℤ)-d) = Source.cert i := by
    rw [pos]
    simp only [source,not_lt.mpr (Int.natCast_nonneg _),if_false,Int.toNat_natCast,
      List.length_append,List.length_map,List.length_singleton]
    simp [i.isLt]
  rw [rowAt,hit,show decide ((j.val:ℤ)-d=0) = false by simp [away]]
  change certRow D e j.val i.val = _
  rw [at_]

private theorem right_row (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d : ℕ)
    (j : Fin (2*d+1)) (i : ℕ) (at_ : j.val = d+x.length+w+1+i) :
    rowAt D e x w d j = unit (node 0 (d+x.length+w+1+i) (e (D.load false .blank))) := by
  have pos : (j.val:ℤ)-d = ((x.length+w+1+i : ℕ):ℤ) := by omega
  have away : (j.val:ℤ)-d ≠ 0 := by omega
  have hit : source x w ((j.val:ℤ)-d) = Source.fixed .blank := by
    rw [pos]
    have past : ¬ x.length+w+1+i < x.length+1 := by omega
    have beyond : ¬ x.length+w+1+i-(x.length+1) < w := by omega
    simp only [source,not_lt.mpr (Int.natCast_nonneg _),if_false,Int.toNat_natCast,
      List.length_append,List.length_map,List.length_singleton,past,beyond,dite_false]
  rw [fixed_row D e x w d j _ hit,at_]
  simp_all

theorem loader_iff (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d z : ℕ)
    (width : d = x.length+w+z) (a : Word → Bool) :
    (CNF.eval a (left D e d) = true ∧ CNF.eval a (inputs D e x d) = true ∧
      CNF.eval a (delimiter D e x.length d) = true ∧ CNF.eval a (cert D e x.length w d) = true ∧
      CNF.eval a (right D e x.length w d z) = true) ↔
      (top D e x w d).eval (a ∘ spell) = true := by
  have typed : (top D e x w d).eval (a ∘ spell) = true ↔
      ∀ j : Fin (2*d+1), (rowAt D e x w d j).eval a = true := by
    simp only [top,LocalCNF.eval_each,rowAt,CNF.eval_relabel]
  rw [typed]
  simp only [left,inputs,cert,right,LocalCNF.eval_each]
  constructor
  · rintro ⟨neg,public,sep,witness,tail⟩ j
    by_cases l : j.val < d
    · rw [left_row D e x w d j l]
      exact neg ⟨j.val,l⟩
    by_cases p : j.val < d+x.length
    · let i : Fin x.length := ⟨j.val-d,by omega⟩
      rw [input_row D e x w d j i (by dsimp [i]; omega)]
      exact public i
    by_cases eq : j.val = d+x.length
    · rw [delim_row D e x w d j eq]
      exact sep
    by_cases c : j.val < d+x.length+1+w
    · let i : Fin w := ⟨j.val-(d+x.length+1),by omega⟩
      rw [cert_row D e x w d j i (by dsimp [i]; omega)]
      exact witness i
    · let i : Fin z := ⟨j.val-(d+x.length+w+1),by have := j.isLt; omega⟩
      rw [right_row D e x w d j i.val (by dsimp [i]; omega)]
      exact tail i
  · intro allRows
    refine ⟨fun i => ?_,fun i => ?_,?_,fun i => ?_,fun i => ?_⟩
    · let j : Fin (2*d+1) := ⟨i.val,by omega⟩
      exact (left_row D e x w d j i.isLt) ▸ allRows j
    · let j : Fin (2*d+1) := ⟨d+i.val,by have := i.isLt; omega⟩
      exact (input_row D e x w d j i rfl) ▸ allRows j
    · let j : Fin (2*d+1) := ⟨d+x.length,by omega⟩
      exact (delim_row D e x w d j rfl) ▸ allRows j
    · let j : Fin (2*d+1) := ⟨d+x.length+1+i.val,by have := i.isLt; omega⟩
      exact (cert_row D e x w d j i rfl) ▸ allRows j
    · let j : Fin (2*d+1) := ⟨d+x.length+w+1+i.val,by have := i.isLt; omega⟩
      exact (right_row D e x w d j i.val rfl) ▸ allRows j

end PhysicalPnp.HistoryWriter.Logical
