import PhysicalPnp.PinHashSearch

/-!
Collect an occupancy bit and both bit-value replies for each coordinate of
each hash bucket. A nonempty row with no varying coordinate identifies its
unique word. Scanning the p² rows recovers the whole promised family. The
local decoder stores d pairs of bits per row and constructs words only from
passing rows.
-/

namespace PhysicalPnp.PinHashSearch

open Transmission (Word)

structure Row (d : ℕ) where
  live : Bool
  sides : Vector (Bool × Bool) d

def observe (y : Test d p → Bool) (c : Bucket p) : Row d :=
  ⟨y (c,none), Vector.ofFn fun i => (y (c,some (i,false)), y (c,some (i,true)))⟩

def sides (R : Row d) (i : Fin d) := R.sides[i.val]
def candidate (R : Row d) : Word d := fun i => (sides R i).2
def clean (R : Row d) : Bool :=
  R.live && decide (∀ i : Fin d, (sides R i).1 = false ∨ (sides R i).2 = false)

theorem observed_sides (y : Test d p → Bool) (c : Bucket p) (i : Fin d) :
    sides (observe y c) i = (y (c,some (i,false)),y (c,some (i,true))) := by
  simp [sides, observe]

theorem clean_iff (y : Test d p → Bool) (c : Bucket p) :
    clean (observe y c) = true ↔ y (c,none) = true ∧
      ∀ i : Fin d, y (c,some (i,false)) = false ∨ y (c,some (i,true)) = false := by
  simp only [clean, observed_sides, Bool.and_eq_true, decide_eq_true_eq]
  rfl

theorem candidate_eq {w : Finset (Word d)} {c : Bucket p} {x : Word d}
    (valid : clean (observe (responses w) c) = true) (hx : x ∈ bucket w c) :
    candidate (observe (responses w) c) = x := by
  funext i
  simp only [candidate, observed_sides]
  cases bit : x i with
  | false =>
    have hit := (response_bit w c i false).mpr ⟨x,hx,bit⟩
    apply ((clean_iff _ _).mp valid).2 i |>.resolve_left
    simp [hit]
  | true => exact (response_bit w c i true).mpr ⟨x,hx,bit⟩

theorem singleton_row (w : Finset (Word d)) (c : Bucket p) :
    clean (observe (responses w) c) = true ↔ ∃ x, bucket w c = {x} := by
  constructor
  · intro valid
    obtain ⟨x,hx⟩ := (response_base w c).mp ((clean_iff _ _).mp valid).1
    refine ⟨x,Finset.ext (fun z => ?_)⟩
    constructor
    · intro hz
      exact Finset.mem_singleton.mpr ((candidate_eq valid hz).symm.trans (candidate_eq valid hx))
    · intro hz
      exact (Finset.mem_singleton.mp hz).symm ▸ hx
  · rintro ⟨x,one⟩
    have bit (i : Fin d) (b : Bool) : responses w (c,some (i,b)) = (x i == b) := by
      apply Bool.eq_iff_iff.mpr
      simp [response_bit,one]
    apply (clean_iff _ _).mpr
    refine ⟨(response_base w c).mpr (one ▸ Finset.singleton_nonempty x),fun i => ?_⟩
    cases h : x i <;> simp [bit,h]

def emit (R : Row d) : Finset (Word d) := if clean R then {candidate R} else ∅

def recover {p : ℕ} [NeZero p] (y : Test d p → Bool) : Finset (Word d) :=
  Finset.univ.biUnion (fun c : Bucket p => emit (observe y c))

theorem mem_emit (R : Row d) (x : Word d) : x ∈ emit R ↔ clean R = true ∧ x = candidate R := by
  cases h : clean R <;> simp [emit,h]

/-- Even without a multiplicity promise, no recovered word is spurious. -/
theorem recover_subset {p : ℕ} [NeZero p] (w : Finset (Word d)) :
    recover (responses (p := p) w) ⊆ w := by
  intro x hx
  obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨valid,eq⟩ := (mem_emit _ _).mp hc
  obtain ⟨z,hz⟩ := (response_base w c).mp ((clean_iff _ _).mp valid).1
  exact (eq.trans (candidate_eq valid hz)).symm ▸ (Finset.mem_filter.mp hz).1

theorem recover_exact {p : ℕ} [Fact p.Prime] (w : Finset (Word d))
    (enough : (w.card-1)*(d-1) < p) : recover (responses (p := p) w) = w := by
  apply Finset.Subset.antisymm (recover_subset _)
  intro x hx
  obtain ⟨a,one⟩ := isolated w hx enough
  let c : Bucket p := (a,hash a x)
  have valid := (singleton_row w c).mpr ⟨x,one⟩
  have hit : x ∈ bucket w c := one ▸ Finset.mem_singleton_self x
  exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,(mem_emit _ _).mpr ⟨valid,(candidate_eq valid hit).symm⟩⟩

theorem uniform_recovery (d r : ℕ) (w : Finset (Word d)) (few : w.card ≤ r) :
    recover (responses (p := modulus d r) w) = w := by
  apply recover_exact
  have room : (w.card-1)*(d-1) ≤ r*d := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_comm r d] at room
  exact room.trans_lt (modulus_spec d r).2.1

def fieldList (p : ℕ) := List.ofFn fun i : Fin p => (i.val : ZMod p)

theorem mem_fieldList (a : ZMod p) [NeZero p] : a ∈ fieldList p :=
  List.mem_ofFn.mpr ⟨⟨a.val, ZMod.val_lt a⟩,ZMod.natCast_zmod_val a⟩

def rowPlan (d : ℕ) (c : Bucket p) : List (Test d p) :=
  (c,none) :: (List.ofFn (fun i : Fin d => [(c,some (i,false)),(c,some (i,true))])).flatten

def bank (d p : ℕ) : List (Test d p) :=
  (fieldList p).flatMap fun a => (fieldList p).flatMap fun b => rowPlan d (a,b)

theorem row_length (d : ℕ) (c : Bucket p) : (rowPlan d c).length = 2*d+1 := by
  simp [rowPlan, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  omega

theorem bank_length (d p : ℕ) : (bank d p).length = p^2*(2*d+1) := by
  simp [bank, fieldList, List.length_flatMap, row_length, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  ring

theorem bank_complete [NeZero p] (t : Test d p) : t ∈ bank d p := by
  obtain ⟨⟨a,b⟩,key⟩ := t
  refine List.mem_flatMap.mpr ⟨a, mem_fieldList a, List.mem_flatMap.mpr ⟨b,mem_fieldList b,?_⟩⟩
  cases key with
  | none => exact List.mem_cons_self
  | some k =>
    obtain ⟨i,v⟩ := k
    refine List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩)
    cases v <;> simp

theorem uniform_bank (d r : ℕ) :
    (bank d (modulus d r)).length ≤ (2*(d*r+1))^2*(2*d+1) := by
  rw [bank_length, ← bank_size]
  exact polynomial_budget d r

end PhysicalPnp.PinHashSearch
