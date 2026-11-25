import PhysicalPnp.AnchoredWordControl
import PhysicalPnp.SerializedCNFSize
import Mathlib.Algebra.BigOperators.Intervals

/-! The two files have the same interval incidence, every variable occurs
in both polarities, and removing any one NO clause restores a model. -/
namespace PhysicalPnp.AnchoredWordControl

open Std.Sat (CNF)

theorem width_bounds (r : Row n) : 2≤width r ∧ width r≤n+3 := by
  cases r with
  | exit b i => simp only [width]; have := i.isLt; omega
  | terminal b => simp [width]

theorem row_scope (t : Bits (n+3)) (live : Bool) (r : Row n) :
    (row t live r).map Prod.fst=(List.finRange (n+3)).take (width r) := by
  simp only [row,wordClause,List.map_map]; exact List.map_id _

theorem row_length (t : Bits (n+3)) (live : Bool) (r : Row n) : (row t live r).length=width r := by
  simpa [row,wordClause,List.length_take] using Nat.min_eq_left (width_bounds r).2

theorem scope_iff (t : Bits (n+3)) (live : Bool) (r : Row n) (i : Fin (n+3)) :
    (∃ s,(i,s)∈row t live r) ↔ i.val<width r := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp h
    exact (Prod.mk.inj eq).1 ▸ (mem_prefix _).mp hj
  · intro h
    exact ⟨_,List.mem_map.mpr ⟨i,(mem_prefix _).mpr h,rfl⟩⟩

theorem no_repeated_name (t : Bits (n+3)) (live : Bool) (r : Row n) : ((row t live r).map Prod.fst).Nodup := by
  rw [row_scope]; exact (List.take_sublist ..).nodup (List.nodup_finRange _)

theorem count (t : Bits (n+3)) (live : Bool) : (formula t live).length=2*(n+3) := by simp [formula,tags]; omega

theorem same_scopes (t u : Bits (n+3)) (a b : Bool) :
    (formula t a).map (List.map Prod.fst)=(formula u b).map (List.map Prod.fst) := by
  simp [formula,List.map_map,Function.comp_def,row_scope]

theorem same_length (t u : Bits (n+3)) (a b : Bool) : (file t a).length=(file u b).length := by
  simp [file,SerializedCNFSize.exact_size,SerializedCNFSize.length,SerializedCNFSize.body,formula,row,wordClause,
    List.map_map,Function.comp_def]

private theorem old_injective (t : Bits (n+3)) : Function.Injective (row t false) := by
  intro r q eq
  let x := spelling t false r
  have hit : Hit t false x r := fun _ _ => rfl
  apply disjoint t x hit
  exact (row_false ..).mp (eq ▸ (row_false ..).mpr hit)

private theorem fixed_row (t : Bits (n+3)) (r : Row n) (ne : r≠.terminal false) : row t true r=row t false r := by
  cases r with
  | exit _ _ => rfl
  | terminal b => cases b <;> simp_all [row,spelling]

private theorem modified_hits (t : Bits (n+3)) : Hit t false (toggle t 1) (.exit false 0) := by
  apply (exit_iff ..).mpr
  constructor
  · intro j lt
    have z : j=0 := Fin.ext (by change j.val<1 at lt; change j.val=0; omega)
    subst j; simp [toggle]
  · change toggle t 1 1 ≠ rail t false 1
    simp [toggle]

private theorem new_terminal (t : Bits (n+3)) {q : Row n} (ne : q≠.terminal false) :
    row t true (.terminal false)≠row t true q := by
  intro eq
  let x := toggle t 1
  have full : Hit t true x (.terminal false) := fun _ _ => rfl
  have same : (row t false q).eval x=false := by rw [←fixed_row t q ne,←eq]; exact (row_false ..).mpr full
  have idx := disjoint t x ((row_false ..).mp same) (modified_hits t)
  subst q
  have lengths := congrArg List.length eq
  simp [row_length,width] at lengths

theorem row_injective (t : Bits (n+3)) (live : Bool) : Function.Injective (row t live) := by
  cases live with
  | false => exact old_injective t
  | true =>
    intro r q eq
    by_cases hr : r=.terminal false
    · subst r; by_contra h; exact new_terminal t (Ne.symm h) eq
    by_cases hq : q=.terminal false
    · subst q; exact (new_terminal t hr eq.symm).elim
    apply old_injective t; rwa [←fixed_row t r hr,←fixed_row t q hq]

private theorem tags_nodup (n : ℕ) : (tags n).Nodup := by
  simp only [tags,List.nodup_append,List.nodup_ofFn,List.nodup_cons,List.nodup_nil,List.mem_cons,
    List.not_mem_nil,or_false,List.disjoint_iff_ne,List.mem_append,List.mem_ofFn]
  simp [Function.Injective]
  rintro a (⟨i,rfl⟩|⟨i,rfl⟩) <;> simp

theorem unique_rows (t : Bits (n+3)) (live : Bool) : (formula t live).Nodup :=
  (tags_nodup n).map (row_injective t live)

theorem remove_one (t : Bits (n+3)) (r : Row n) :
    CNF.eval (spelling t false r) ((formula t false).erase (row t false r))=true := by
  rw [CNF.eval,List.all_eq_true]
  intro c mem
  have original := List.mem_of_mem_erase mem
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp original
  have ne : row t false q≠row t false r := fun eq => (unique_rows t false).not_mem_erase (eq ▸ mem)
  rw [←Bool.not_eq_false]
  intro fail
  exact ne (congrArg (row t false) (disjoint t _ ((row_false ..).mp fail) (r:=q) (q:=r) (fun _ _ => rfl)))

private theorem membership (t : Bits (n+3)) (live : Bool) (r : Row n) {i : Fin (n+3)} (seen : i.val<width r) :
    (i,!(spelling t live r i))∈row t live r := List.mem_map.mpr ⟨i,(mem_prefix _).mpr seen,rfl⟩

theorem both_polarities (t : Bits (n+3)) (live : Bool) (i : Fin (n+3)) (s : Bool) :
    ∃c∈formula t live,(i,s)∈c := by
  let last := Fin.last (n+1)
  have wide (b : Bool) : i.val<width (.exit b last) := by simp [last,width]
  have opposite : spelling t live (.exit true last) i= !(spelling t live (.exit false last) i) := by
    by_cases h : i=last.succ
    · subst i; simp [spelling,toggle,rail]
    · simp [spelling,toggle,h,rail]
  by_cases matchFirst : (!(spelling t live (.exit false last) i))=s
  · exact ⟨_,List.mem_map.mpr ⟨_,in_tags _,rfl⟩,matchFirst ▸ membership t live _ (wide false)⟩
  · have matchSecond : (!(spelling t live (.exit true last) i))=s := by
      rw [opposite,Bool.not_not]; cases h:spelling t live (.exit false last) i <;> cases s <;> simp_all
    exact ⟨_,List.mem_map.mpr ⟨_,in_tags _,rfl⟩,matchSecond ▸ membership t live _ (wide true)⟩

/-- Actual distinct clause vertices and variable vertices of a K_(k+1,k+1)
incidence subgraph. These particular clause vertices even have distinct lengths. -/
theorem biclique (k : ℕ) (t : Bits (2*k+3)) (live : Bool) :
    ∃ vars : Fin (k+1) ↪ Fin (2*k+3),∃ clauses : Fin (k+1) ↪ CNF.Clause (Fin (2*k+3)),
      (∀ j,clauses j∈formula t live) ∧ ∀ i j,vars i∈(clauses j).map Prod.fst := by
  let vars : Fin (k+1) ↪ Fin (2*k+3) := Fin.castLEEmb (by omega)
  let ix (j : Fin (k+1)) : Fin (2*k+2) := ⟨k+j.val,by have := j.isLt; omega⟩
  let tags' (j : Fin (k+1)) : Row (2*k) := .exit false (ix j)
  have inj : Function.Injective tags' := by intro a b eq; injection eq with _ same; exact Fin.ext (by have := congrArg Fin.val same; simp [ix] at this; omega)
  let cls : Fin (k+1) ↪ CNF.Clause _ := ⟨fun j => row t live (tags' j),(row_injective t live).comp inj⟩
  refine ⟨vars,cls,fun j => List.mem_map.mpr ⟨_,in_tags _,rfl⟩,?_⟩
  intro i j
  change vars i∈(row t live (tags' j)).map Prod.fst
  rw [row_scope,mem_prefix]
  change i.val<k+j.val+2
  have := i.isLt; omega

end PhysicalPnp.AnchoredWordControl
