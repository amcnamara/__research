import PhysicalPnp.PinLocality
import PhysicalPnp.PinHashDecode

/-!
Ordinary coordinate clamps recover all witnesses in a single fixed batch
when the allowed family size is a fixed constant. Every target can be
separated by one of its bits for each rival. The decoder looks for singleton
rows among a predetermined list and reads their bits from that same batch.
-/

namespace PhysicalPnp.PinLocalitySparse

open Transmission (Word)
open PinningOrder (Pins accepts select)
open PinHashSearch (Row sides clean candidate emit mem_emit)

abbrev Literal (d : ℕ) := Fin d × Bool
abbrev Pattern (d : ℕ) := Pins (Fin d)

def symbols (d : ℕ) : List (Literal d) :=
  (List.ofFn fun i : Fin d => [(i,false),(i,true)]).flatten

@[simp] theorem mem_symbols (l : Literal d) : l ∈ symbols d := by
  obtain ⟨i,b⟩ := l
  cases b <;> simp [symbols, List.mem_flatten, List.mem_ofFn]

@[simp] theorem symbols_length (d : ℕ) : (symbols d).length = 2*d := by
  simp [symbols, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  omega

/-- Repeated pins and duplicate descriptors are counted in this executable bank. -/
def bank (d : ℕ) : ℕ → List (Pattern d)
  | 0 => [[]]
  | t+1 => let prev := bank d t
           prev ++ (symbols d).flatMap fun l => prev.map (l :: ·)

theorem bank_length (d t : ℕ) : (bank d t).length = (2*d+1)^t := by
  induction t with
  | zero => simp [bank]
  | succ t ih =>
    simp [bank, List.length_flatMap, ih, pow_succ]
    ring

theorem mem_bank (ps : Pattern d) : ps ∈ bank d t ↔ ps.length ≤ t := by
  induction t generalizing ps with
  | zero => simp [bank]
  | succ t ih =>
    cases ps with
    | nil => simp [bank, ih]
    | cons key ps =>
      simp only [bank, List.mem_append, List.mem_flatMap, List.mem_map, mem_symbols,
        true_and, List.cons.injEq, ih, List.length_cons]
      constructor
      · rintro (h | ⟨_,_,h,_,rfl⟩) <;> omega
      · exact fun h => .inr ⟨key,ps,by omega,rfl,rfl⟩

/-- Choose up to one literal per rival. This existence proof supplies the
coverage guarantee for the bank generated independently of the witnesses. -/
theorem exclude_rivals (x : Word d) (rivals : Finset (Word d)) (outside : x ∉ rivals) :
    ∃ ps : Pattern d, ps.length ≤ rivals.card ∧ accepts ps x = true ∧
      ∀ y ∈ rivals, accepts ps y = false := by
  induction rivals using Finset.induction_on with
  | empty => exact ⟨[],by simp,rfl,by simp⟩
  | @insert y ys fresh ih =>
    have ne : x ≠ y := fun h => outside (Finset.mem_insert.mpr (.inl h))
    have out : x ∉ ys := fun h => outside (Finset.mem_insert.mpr (.inr h))
    obtain ⟨i,diff⟩ := Function.ne_iff.mp ne
    obtain ⟨ps,len,live,miss⟩ := ih out
    refine ⟨(i,x i)::ps,by simpa [Finset.card_insert_of_not_mem fresh] using len,?_,?_⟩
    · simpa [accepts] using live
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|inside
      · simp [accepts,Ne.symm diff]
      · have hz := miss z inside
        change ((z i == x i) && accepts ps z) = false
        simp [hz]

theorem isolate_each (w : Finset (Word d)) (x : Word d) (hx : x ∈ w) :
    ∃ ps : Pattern d, ps.length ≤ w.card-1 ∧ select w ps = {x} := by
  obtain ⟨ps,len,hit,miss⟩ := exclude_rivals x (w.erase x) (by simp)
  refine ⟨ps,by simpa [Finset.card_erase_of_mem hx] using len,?_⟩
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨Finset.mem_filter.mpr ⟨hx,hit⟩,?_⟩
  intro y hy
  by_contra ne
  have hparts : y ∈ w ∧ accepts ps y = true := Finset.mem_filter.mp hy
  obtain ⟨hyw,hyps⟩ := hparts
  have no := miss y (Finset.mem_erase.mpr ⟨ne,hyw⟩)
  simp [no] at hyps

def reply (w : Finset (Word d)) (ps : Pattern d) : Bool := decide (select w ps).Nonempty

private theorem reply_side (w : Finset (Word d)) (ps : Pattern d) (i : Fin d) (b : Bool) :
    reply w ((i,b)::ps) = true ↔ ∃ x ∈ select w ps, x i = b := by
  simp [reply, select, accepts, Finset.Nonempty, and_assoc, and_comm, and_left_comm]

def observe (out : Pattern d → Bool) (ps : Pattern d) : Row d :=
  ⟨out ps, Vector.ofFn fun i => (out ((i,false)::ps), out ((i,true)::ps))⟩

private theorem read_sides (out : Pattern d → Bool) (ps : Pattern d) (i : Fin d) :
    sides (observe out ps) i = (out ((i,false)::ps),out ((i,true)::ps)) := by simp [sides,observe]

private theorem clean_spec (out : Pattern d → Bool) (ps : Pattern d) :
    clean (observe out ps) = true ↔ out ps = true ∧
      ∀ i : Fin d, out ((i,false)::ps) = false ∨ out ((i,true)::ps) = false := by
  simp only [clean, read_sides, Bool.and_eq_true, decide_eq_true_eq]
  rfl

private theorem read_value (w : Finset (Word d)) (ps : Pattern d) (x : Word d)
    (ok : clean (observe (reply w) ps) = true) (hit : x ∈ select w ps) :
    candidate (observe (reply w) ps) = x := by
  funext i
  simp only [candidate, read_sides]
  cases h : x i with
  | false =>
    have yes := (reply_side w ps i false).mpr ⟨x,hit,h⟩
    exact ((clean_spec _ _).mp ok).2 i |>.resolve_left (by simp [yes])
  | true => exact (reply_side w ps i true).mpr ⟨x,hit,h⟩

theorem emitted (w : Finset (Word d)) (ps : Pattern d) (x : Word d) :
    x ∈ emit (observe (reply w) ps) ↔ select w ps = {x} := by
  rw [mem_emit]
  constructor
  · rintro ⟨ok,rfl⟩
    have h : (select w ps).Nonempty := of_decide_eq_true ((clean_spec _ _).mp ok).1
    obtain ⟨y,hy⟩ := h
    apply Finset.eq_singleton_iff_unique_mem.mpr
    exact ⟨(read_value w ps y ok hy).symm ▸ hy,fun z hz => (read_value w ps z ok hz).symm⟩
  · intro one
    have bit (i : Fin d) (b : Bool) : reply w ((i,b)::ps) = (x i == b) := by
      apply Bool.eq_iff_iff.mpr
      simp [reply_side,one]
    have ok : clean (observe (reply w) ps) = true := by
      apply (clean_spec _ _).mpr
      refine ⟨by simp [reply,one],fun i => ?_⟩
      cases h : x i <;> simp [bit,h]
    exact ⟨ok,(read_value w ps x ok (one ▸ Finset.mem_singleton_self _)).symm⟩

/-- The decoder enumerates the listed rows and their bit vectors. -/
def recover (d t : ℕ) (out : Pattern d → Bool) : Finset (Word d) :=
  (bank d t).toFinset.biUnion fun ps => emit (observe out ps)

theorem recovery (w : Finset (Word d)) (few : w.card ≤ t+1) : recover d t (reply w) = w := by
  ext x
  simp only [recover, Finset.mem_biUnion, List.mem_toFinset, mem_bank, emitted]
  constructor
  · rintro ⟨ps,_,one⟩
    exact (Finset.mem_filter.mp (one ▸ Finset.mem_singleton_self x : x ∈ select w ps)).1
  · intro hx
    obtain ⟨ps,len,one⟩ := isolate_each w x hx
    exact ⟨ps,by omega,one⟩

/-- Only the predetermined tests in the bank of order `t+1` influence the
output. No choice of later probes depends on earlier replies. -/
theorem same_table (a b : Pattern d → Bool) (same : ∀ ps ∈ bank d (t+1), a ps = b ps) :
    recover d t a = recover d t b := by
  unfold recover
  apply Finset.biUnion_congr rfl
  intro ps hps
  have len := (mem_bank _).mp (List.mem_toFinset.mp hps)
  have side (l : Literal d) : a (l::ps) = b (l::ps) :=
    same _ ((mem_bank _).mpr (by simp [len]))
  have base := same ps ((mem_bank _).mpr (by omega))
  simp [observe,base,side]

theorem two_words (w : Finset (Word d)) (few : w.card ≤ 2) :
    recover d 1 (reply w) = w ∧ (bank d 2).length = (2*d+1)^2 :=
  ⟨recovery w few,bank_length _ _⟩

end PhysicalPnp.PinLocalitySparse
