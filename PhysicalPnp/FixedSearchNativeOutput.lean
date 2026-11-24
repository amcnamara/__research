import PhysicalPnp.OracleCertificateEnumerationStack

/-! A delimited output register of the stack implementation is an ordinary
fresh output word, including blanks on both sides and a return to position zero. -/
namespace PhysicalPnp.FixedSearchNative

open ConeLoader
open OracleCertificateEnumeration.Stack
open private bits memory frame follows boot incoming from PhysicalPnp.OracleCertificateEnumerationStack
open private readSymbol from PhysicalPnp.ConeLoaderTable

section
variable {R A Q : Type} [DecidableEq R] [Fintype R] [Fintype A] [Fintype Q]
variable (G : Graph R A Q) (start : Q) (input : R) (encode : Bool → A)

/-- A fixed finite symbol projection reads one designated output track. -/
noncomputable def display (output : R) (read : A → Mark) : Symbol (machine G start input encode).workSymbols → Mark :=
  fun c => ((readSymbol (table G start input encode) (Fintype.equivFin _) c).slot output).elim .blank read

@[simp] theorem display_blank (output : R) (read : A → Mark) :
    display G start input encode output read (.inl .blank) = .blank := by
  simp [display,readSymbol,table,incoming]

omit [DecidableEq R] [Fintype R] [Fintype A] in
private theorem displayed (b : Bank R A) (output : R) (read : A → Mark) (y : Word)
    (spelled : (b output).reverse.map read = y.map Mark.bit ++ [.delimiter]) (j : ℤ) :
    ((memory b j).slot output).elim .blank read = layout y [] j := by
  cases j with
  | negSucc k => simp [layout,memory,bits]
  | ofNat k =>
    have eq := congrArg (fun (w : List Mark) => w[k]?.getD .blank) spelled
    have elem (o : Option A) : o.elim Mark.blank read = (o.map read).getD .blank := by cases o <;> rfl
    change ((List.map read (b output).reverse)[k]?).getD .blank = _ at eq
    rw [List.getElem?_map] at eq
    simpa only [layout,memory,bits,elem,Int.ofNat_eq_natCast,Int.toNat_natCast,
      if_neg (show ¬(k:ℤ)<0 by omega),List.map_nil,List.append_nil] using eq

/-- Every compiled stack instruction, including every head movement and the boot
step, is charged. The output is preserved as a native transducer tape. -/
theorem compiled_output (x y : Word) (t : ℕ) (v : Bool) (b : Bank R A)
    (path : Path G (.inl start) (load input encode x) t (.inr v) b)
    (output : R) (read : A → Mark) (spelled : (b output).reverse.map read = y.map Mark.bit ++ [.delimiter]) :
    ∃u ≤ 1+t*(2*(x.length+t)+3), let M := machine G start input encode
      (M.run (M.initial x []) u).control = .halt v ∧
      MachineReduction.Fresh M (display G start input encode output read) y (M.run (M.initial x []) u) := by
  obtain ⟨u,budget,run⟩ := follows G start input encode path x.length (fun r => by
    by_cases er : r=input <;> simp [load,Function.update_apply,er])
  let T := table G start input encode
  have result : T.run (T.initial x) (1+u) = frame b 0 (label (Q:=Q) (.inr v)) := by
    rw [Table.run_add,show T.run (T.initial x) 1 = frame (load input encode x) 0 (label (.inl start)) from boot ..,run]
  have view := T.view_run (Fintype.equivFin _) (Fintype.equivFin _) ((T.machine (Fintype.equivFin _) (Fintype.equivFin _)).initial x []) (1+u)
  rw [T.view_initial,result] at view
  refine ⟨1+u,by omega,T.machine_halts (Fintype.equivFin _) (Fintype.equivFin _) _ _ _ (by rw [result]; rfl),?_,?_⟩
  · exact congrArg Frame.pos view
  · funext j
    have cell := congrArg (fun c : Frame (Mode R A Q) (Cell R A) => c.tape j) view
    change ((readSymbol T (Fintype.equivFin _) _).slot output).elim .blank read = _
    change readSymbol T (Fintype.equivFin _) _ = memory b j at cell
    exact (congrArg (fun (c : Cell R A) => (c.slot output).elim Mark.blank read) cell).trans
      (displayed b output read y spelled j)

end
end PhysicalPnp.FixedSearchNative
