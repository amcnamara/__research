import PhysicalPnp.TourSwitchBasisData
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Retain original tags while eliminating coordinates in a separate array
of residual rows. Each selected tag comes from the input. Taking tags to
carry original vectors gives a spanning subset of size at most the number
of coordinates. -/
namespace PhysicalPnp.TourSwitchBasis

abbrev Row (α : Type) (d : ℕ) := α × Vec d

private def pivot (rows : List (Row α (d+1))) := rows.find? (fun r => r.2.get 0 == 1)

private def tailRow (p : Option (Vec (d+1))) (v : Vec (d+1)) : Vec d :=
  match p with
  | none => Vector.ofFn (fun i => v.get i.succ)
  | some w =>
    let head := v.get 0
    Vector.ofFn (fun i => v.get i.succ - head * w.get i.succ)

private def project (p : Option (Row α (d+1))) (rows : List (Row α (d+1))) :
    List (Row α d) := rows.map fun r => (r.1, tailRow (p.map Prod.snd) r.2)

/-- The indexed operation allowance pays for finding a pivot, traversing
the list, reading both materialized source rows and writing the smaller
residual row for each tag. Each nonterminal call eliminates one coordinate. -/
def selectReport : (d : ℕ) → List (Row α d) → Meter (List α)
  | 0, _ => ⟨[], 1⟩
  | d+1, rows =>
    let p := pivot rows
    let next := selectReport d (project p rows)
    let selected := match p with
      | none => next.value
      | some r => r.1 :: next.value
    ⟨selected, next.work + (8*d+16)*(rows.length+1)⟩

def selectRows (d : ℕ) (rows : List (Row α d)) := (selectReport d rows).value

private theorem select_step (rows : List (Row α (d+1))) :
    selectRows (d+1) rows = match pivot rows with
      | none => selectRows d (project none rows)
      | some p => p.1 :: selectRows d (project (some p) rows) := by
  cases h : pivot rows <;> simp [selectRows, selectReport, h]

theorem select_length (d : ℕ) (rows : List (Row α d)) : (selectRows d rows).length ≤ d := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [select_step]
    cases p : pivot rows with
    | none => exact (ih _).trans (Nat.le_succ _)
    | some r => exact Nat.succ_le_succ (ih _)

theorem select_mem (d : ℕ) (rows : List (Row α d)) {a : α}
    (hit : a ∈ selectRows d rows) : ∃ r ∈ rows, r.1 = a := by
  induction d with
  | zero => simp [selectRows, selectReport] at hit
  | succ d ih =>
    have back (p : Option (Row α (d+1))) (h : a ∈ selectRows d (project p rows)) :
        ∃ r ∈ rows, r.1 = a := by
      obtain ⟨r, mem, eq⟩ := ih _ h
      obtain ⟨s, inside, rfl⟩ := List.mem_map.mp mem
      exact ⟨s, inside, eq⟩
    rw [select_step] at hit
    cases p : pivot rows with
    | none => exact back _ (by simpa only [p] using hit)
    | some r =>
      rw [p] at hit
      rcases List.mem_cons.mp hit with eq | others
      · exact ⟨r, List.mem_of_find?_eq_some p, eq.symm⟩
      · exact back _ others

theorem select_work (d : ℕ) (rows : List (Row α d)) :
    (selectReport d rows).work ≤ 16*(rows.length+1)*(d+1)^2 := by
  induction d with
  | zero => simp [selectReport]; omega
  | succ d ih =>
    change (selectReport d (project (pivot rows) rows)).work + _ ≤ _
    have h := ih (project (pivot rows) rows)
    simp only [project, List.length_map] at h
    exact le_trans (Nat.add_le_add_right h _) (by nlinarith)

private def embed (d : ℕ) : Space d →ₗ[K] Space (d+1) where
  toFun x := Fin.cons 0 x
  map_add' x y := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c x := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem head_zero (r : Vec (d+1)) (zero : r.get 0 = 0) :
    embed d (tailRow none r).get = r.get := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [embed] using zero.symm
  · simp [embed, tailRow, Vector.get]

private theorem recombine (p r : Vec (d+1)) (one : p.get 0 = 1) :
    r.get 0 • p.get + embed d (tailRow (some p) r).get = r.get := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [embed, one]
  · simp [embed, tailRow, Vector.get]

/-- A linear map from the current row coordinates may take values in any
module. Once all selected tags map to zero, every tag maps to zero. -/
theorem select_zero {W : Type*} [AddCommGroup W] [Module K W]
    (d : ℕ) (rows : List (Row α d)) (label : α → W) (f : Space d →ₗ[K] W)
    (agrees : ∀ r ∈ rows, f r.2.get = label r.1)
    (zero : ∀ a ∈ selectRows d rows, label a = 0) :
    ∀ r ∈ rows, label r.1 = 0 := by
  induction d with
  | zero =>
    intro r mem
    have eq : r.2.get = (0 : Space 0) := Subsingleton.elim _ _
    rw [←agrees r mem, eq, map_zero]
  | succ d ih =>
    rw [select_step] at zero
    cases h : pivot rows with
    | none =>
      rw [h] at zero
      have copy : ∀ r ∈ rows, embed d (tailRow none r.2).get = r.2.get := by
        intro r mem
        apply head_zero
        apply (zero_or_one _).resolve_right
        exact fun nonzero => List.find?_eq_none.mp h r mem (beq_iff_eq.mpr nonzero)
      have smaller := ih (project none rows) (f.comp (embed d)) (by
        rintro r mem
        obtain ⟨s, inside, rfl⟩ := List.mem_map.mp mem
        exact (congrArg f (copy s inside)).trans (agrees s inside)) zero
      intro r mem
      exact smaller _ (List.mem_map_of_mem mem)
    | some p =>
      rw [h] at zero
      have pin : p.2.get 0 = 1 :=
        beq_iff_eq.mp (List.find?_some (p := fun r : Row α (d+1) => r.2.get 0 == 1) h)
      have killed : f p.2.get = 0 :=
        (agrees p (List.mem_of_find?_eq_some h)).trans (zero p.1 List.mem_cons_self)
      have smaller := ih (project (some p) rows) (f.comp (embed d)) (by
        rintro r mem
        obtain ⟨s, inside, rfl⟩ := List.mem_map.mp mem
        have eq := congrArg f (recombine p.2 s.2 pin)
        rw [map_add, map_smul, killed, smul_zero, zero_add] at eq
        exact eq.trans (agrees s inside))
        (fun a mem => zero a (List.mem_cons_of_mem _ mem))
      intro r mem
      exact smaller _ (List.mem_map_of_mem mem)

def generated (point : α → Vec D) (tags : List α) : Submodule K (Space D) :=
  Submodule.span K {x | ∃ a ∈ tags, (point a).get = x}

def compressReport (point : α → Vec D) (tags : List α) : Meter (List α) :=
  let result := selectReport D (tags.map fun a => (a, point a))
  ⟨result.value, result.work + 4*tags.length + 2⟩

def compress (point : α → Vec D) (tags : List α) := (compressReport point tags).value

theorem compress_length (point : α → Vec D) (tags : List α) : (compress point tags).length ≤ D :=
  select_length D _

theorem compress_mem (point : α → Vec D) (tags : List α) {a : α}
    (h : a ∈ compress point tags) : a ∈ tags := by
  obtain ⟨r, mem, eq⟩ := select_mem D _ h
  obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
  exact eq ▸ inside

theorem compress_work (point : α → Vec D) (tags : List α) :
    (compressReport point tags).work ≤ 22*(tags.length+1)*(D+1)^2 := by
  have h := select_work D (tags.map (fun a => (a, point a)))
  simp only [List.length_map] at h
  change _ + 4*tags.length + 2 ≤ _
  have lower := Nat.le_mul_of_pos_right (tags.length+1) (show 0 < (D+1)^2 by positivity)
  nlinarith only [h, lower]

theorem compress_span (point : α → Vec D) (tags : List α) :
    generated point (compress point tags) = generated point tags := by
  let P := generated point (compress point tags)
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨a, mem, rfl⟩
    exact ⟨a, compress_mem point tags mem, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, mem, rfl⟩
    have vanish := select_zero D (tags.map fun a => (a, point a))
      (fun a => P.mkQ (point a).get) P.mkQ (by
        rintro r inside
        obtain ⟨q, _, rfl⟩ := List.mem_map.mp inside
        rfl) (fun t inside => (Submodule.Quotient.mk_eq_zero P).mpr
          (Submodule.subset_span (show ∃ q ∈ compress point tags, (point q).get = (point t).get
            from ⟨t, inside, rfl⟩)))
    exact (Submodule.Quotient.mk_eq_zero P).mp (vanish _ (List.mem_map_of_mem mem))

end PhysicalPnp.TourSwitchBasis
