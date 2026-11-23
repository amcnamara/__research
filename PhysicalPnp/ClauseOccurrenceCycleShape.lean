import PhysicalPnp.ClauseOccurrenceCycle

/-! Every output scope occurs once, including the binary links. Counts refer
to the explicit ordinary clauses before any grouping or initialization. -/
namespace PhysicalPnp.ClauseOccurrenceCycle

open Std.Sat (CNF)
open ClauseLocalBlocks (scope)

private abbrev triple (i : Fin m) : Tag m := .inl i
private abbrev first (p : Occ m) : Tag m := .inr (.inl p)
private abbrev second (p : Occ m) : Tag m := .inr (.inr (.inl p))
private abbrev third (p : Occ m) : Tag m := .inr (.inr (.inr p))

private def ports (A : Source n m) (t : Tag m) := (row A t).map Prod.fst

private theorem triple_ports (A : Source n m) (i : Fin m) :
    ports A (triple i)=[clone n (i,0),clone n (i,1),clone n (i,2)] := by
  simp [ports, row,triple]

private theorem ports_nodup (A : Source n m) (t : Tag m) : (ports A t).Nodup := by
  rcases t with i|p|p|p
  · rw [triple_ports]
    simp [clone]
  · simp [ports,row,implication,data,origin,clone]
  · simp [ports,row,implication,clone,relay]
  · simp [ports,row,implication,data,origin,relay]

private def width : Tag m → ℕ
  | .inl _ => 3
  | .inr _ => 2

private theorem row_length (A : Source n m) (t : Tag m) : (row A t).length=width t := by
  rcases t with i|p|p|p <;> simp [row,implication,width]

private theorem scope_card (A : Source n m) (t : Tag m) : (scope (row A t)).card=width t := by
  change (ports A t).toFinset.card = width t
  rw [List.toFinset_card_of_nodup (ports_nodup A t),ports,List.length_map,row_length]

private theorem clone_on_triple (A : Source n m) (p : Occ m) (i : Fin m) :
    clone n p∈scope (row A (triple i)) ↔ p.1=i := by
  change clone n p∈(ports A (triple i)).toFinset ↔ _
  rw [triple_ports]
  rcases p with ⟨k,j⟩
  fin_cases j <;> simp [clone]

private theorem clone_on_first (A : Source n m) (p q : Occ m) :
    clone n p∈scope (row A (first q)) ↔ p=q := by
  simp [first,scope,row,implication,data,origin,clone]

private theorem relay_on_first (A : Source n m) (p q : Occ m) :
    relay n p∉scope (row A (first q)) := by
  simp [first,scope,row,implication,data,origin,clone,relay]

private theorem clone_on_second (A : Source n m) (p q : Occ m) :
    clone n p∈scope (row A (second q)) ↔ p=q := by
  simp [second,scope,row,implication,clone,relay]

private theorem relay_on_second (A : Source n m) (p q : Occ m) :
    relay n p∈scope (row A (second q)) ↔ p=q := by
  simp [second,scope,row,implication,clone,relay]

private theorem clone_on_third (A : Source n m) (p q : Occ m) :
    clone n p∉scope (row A (third q)) := by
  simp [third,scope,row,implication,data,origin,clone,relay]

private theorem relay_on_third (A : Source n m) (p q : Occ m) :
    relay n p∈scope (row A (third q)) ↔ p=q := by
  simp [third,scope,row,implication,data,origin,relay]

theorem scope_injective (A : Source n m) : Function.Injective (fun t=>scope (row A t)) := by
  intro t u eq
  have w := (scope_card A t).symm.trans ((congrArg Finset.card eq).trans (scope_card A u))
  have same (v : Fin (sites n m)) := (Finset.ext_iff.mp eq) v
  rcases t with i|p|p|p <;> rcases u with j|q|q|q <;> try (simp [width] at w)
  · have h := same (clone n (i,0))
    rw [clone_on_triple,clone_on_triple] at h
    exact congrArg triple (h.mp rfl)
  · exact congrArg first ((clone_on_first A p q).mp ((same _).mp ((clone_on_first A p p).mpr rfl)))
  · exact (relay_on_first A q p ((same _).mpr ((relay_on_second A q q).mpr rfl))).elim
  · exact (clone_on_third A p q ((same _).mp ((clone_on_first A p p).mpr rfl))).elim
  · exact (relay_on_first A p q ((same _).mp ((relay_on_second A p p).mpr rfl))).elim
  · exact congrArg second ((clone_on_second A p q).mp ((same _).mp ((clone_on_second A p p).mpr rfl)))
  · exact (clone_on_third A p q ((same _).mp ((clone_on_second A p p).mpr rfl))).elim
  · exact (clone_on_third A q p ((same _).mpr ((clone_on_first A q q).mpr rfl))).elim
  · exact (clone_on_third A q p ((same _).mpr ((clone_on_second A q q).mpr rfl))).elim
  · exact congrArg third ((relay_on_third A p q).mp ((same _).mp ((relay_on_third A p p).mpr rfl)))

theorem proper_scopes (A : Source n m) : ((formula A).map scope).Nodup ∧
    ∀ c∈formula A,(c.map Prod.fst).Nodup ∧ (c.length=2 ∨ c.length=3) := by
  constructor
  · rw [formula,List.map_ofFn]
    exact List.nodup_ofFn_ofInjective ((scope_injective A).comp (tagIndex m).symm.injective)
  · intro c mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    let t := (tagIndex m).symm i
    change _ ∧ ((row A t).length=2 ∨ (row A t).length=3)
    refine ⟨ports_nodup A t,?_⟩
    rw [row_length]
    cases t <;> simp [width]

theorem site_count (n m : ℕ) : sites n m=n+6*m := by unfold sites; omega

theorem clause_count (A : Source n m) : (formula A).length=10*m := by
  simp [formula,records]; omega

theorem literal_count (A : Source n m) : ((formula A).map List.length).sum=21*m := by
  simp only [formula,List.map_ofFn,List.sum_ofFn,Function.comp_apply,row_length]
  rw [(tagIndex m).symm.sum_comp (width (m:=m))]
  simp [Fintype.sum_sum_type,width,Occ]
  omega

theorem encode_proper (F : LocalReferenceSpin.Formula n) (slots : ThreeSlots F) :
    ((encode F slots).map scope).Nodup ∧
    ∀ c∈encode F slots,(c.map Prod.fst).Nodup ∧ (c.length=2 ∨ c.length=3) :=
  proper_scopes (source F slots)

theorem encode_resources (F : LocalReferenceSpin.Formula n) (slots : ThreeSlots F) :
    sites n F.length=n+6*F.length ∧ (encode F slots).length=10*F.length ∧
    ((encode F slots).map List.length).sum=21*F.length :=
  ⟨site_count ..,clause_count (source F slots),literal_count (source F slots)⟩

end PhysicalPnp.ClauseOccurrenceCycle
