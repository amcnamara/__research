import PhysicalPnp.ParityGuardRows

/-! A nonempty, duplicate-free family of data supports gives a nonempty,
duplicate-free physical layout. Erasing the guard recovers its data support;
reading whether the guard occurs recovers the kind of row. -/
namespace PhysicalPnp.ParityGuard

private def part (rows : I→Finset (Fin n)) : Cell I→Finset (Fin n)
  | none => ∅
  | some (_,i) => rows i

private def marked : Cell I→Bool
  | none => true
  | some (b,_) => b

private theorem erase_support (rows : I→Finset (Fin n)) (e : Cell I) :
    (support rows e).erase 0=liftSupport (part rows e) := by
  cases e with
  | none => simp [support,part,liftSupport]
  | some e =>
    rcases e with ⟨b,i⟩
    cases b <;> simp [support,part,Finset.erase_eq_of_not_mem (zero_not_lift _)]

private theorem marked_support (rows : I→Finset (Fin n)) (e : Cell I) :
    decide (0∈support rows e)=marked e := by
  cases e with
  | none => simp [support,marked]
  | some e => rcases e with ⟨b,i⟩; cases b <;> simp [support,marked]

theorem support_injective (rows : I→Finset (Fin n)) (unique : Function.Injective rows) (used : ∀i,rows i≠∅) :
    Function.Injective (support rows) := by
  intro e f h
  have erase := congrArg (fun s=>s.erase 0) h
  change (support rows e).erase 0=(support rows f).erase 0 at erase
  rw [erase_support,erase_support] at erase
  have equal := Finset.map_injective (Fin.succEmb n) erase
  have flags := congrArg (fun s=>decide (0∈s)) h
  change decide (0∈support rows e)=decide (0∈support rows f) at flags
  rw [marked_support,marked_support] at flags
  cases e with
  | none =>
    cases f with
    | none => rfl
    | some p => exact False.elim (used p.2 equal.symm)
  | some p =>
    cases f with
    | none => exact False.elim (used p.2 equal)
    | some q =>
      have sides : p.1=q.1 := flags
      have same : p.2=q.2 := unique equal
      exact congrArg some (Prod.ext sides same)

theorem support_nonempty (rows : I→Finset (Fin n)) (used : ∀i,rows i≠∅) (e : Cell I) :
    (support rows e).Nonempty := by
  cases e with
  | none => simp [support]
  | some e =>
    rcases e with ⟨b,i⟩
    cases b
    · obtain ⟨j,h⟩ := Finset.nonempty_iff_ne_empty.mpr (used i)
      exact ⟨j.succ,Finset.mem_map.mpr ⟨j,h,rfl⟩⟩
    · exact ⟨0,Finset.mem_insert_self ..⟩

end PhysicalPnp.ParityGuard
