import PhysicalPnp.ParityQueries
import PhysicalPnp.CubicEncodingPhase
import Mathlib.Tactic.Ring

/-! The Boolean parity of a finite support and its signed Walsh character.
Evaluation probes only the sites named by the support. -/

namespace PhysicalPnp.ClauseWalsh

open scoped symmDiff
open CubicEncoding (sign)

def parity (s : Finset (Fin n)) (x : Fin n→Bool) : Bool :=
  decide ((s.filter (fun i=>x i)).card%2=1)

def character (s : Finset (Fin n)) (x : Fin n→Bool) : ℤ := if parity s x then -1 else 1

theorem parity_reply (s : Finset (Fin n)) (x : Fin n→Bool) :
    parity s x=ParityQueries.reply s (Finset.univ.filter (fun i=>x i)) := by
  have eq : s.filter (fun i=>x i)=s∩(Finset.univ.filter (fun i=>x i)) := by ext i; simp
  simp only [parity,ParityQueries.reply,eq]

@[simp] theorem parity_empty (x : Fin n→Bool) : parity ∅ x=false := by simp [parity]
@[simp] theorem character_empty (x : Fin n→Bool) : character ∅ x=1 := by simp [character]

@[simp] theorem parity_singleton (i : Fin n) (x : Fin n→Bool) : parity {i} x=x i := by
  rw [parity_reply,ParityQueries.reply_comm,ParityQueries.reply_singleton]
  simp

theorem parity_symmDiff (s t : Finset (Fin n)) (x : Fin n→Bool) :
    parity (s∆t) x=(parity s x).xor (parity t x) := by
  simp only [parity_reply,ParityQueries.reply_symmDiff]

theorem character_symmDiff (s t : Finset (Fin n)) (x : Fin n→Bool) :
    character (s∆t) x=character s x*character t x := by
  change sign (parity (s∆t) x)=sign (parity s x)*sign (parity t x)
  rw [parity_symmDiff,CubicEncoding.sign_xor]

def toggle (i : Fin n) (s : Finset (Fin n)) := if i∈s then s.erase i else insert i s

theorem toggle_eq (i : Fin n) (s : Finset (Fin n)) : toggle i s={i}∆s := by
  ext j
  by_cases h : i∈s <;> by_cases same : j=i <;>
    simp [toggle,h,same,Finset.mem_symmDiff,ne_comm] at *

theorem parity_toggle (i : Fin n) (s : Finset (Fin n)) (x : Fin n→Bool) :
    parity (toggle i s) x=(x i).xor (parity s x) := by rw [toggle_eq,parity_symmDiff,parity_singleton]

theorem parity_insert (i : Fin n) (s : Finset (Fin n)) (fresh : i∉s) (x : Fin n→Bool) :
    parity (insert i s) x=(x i).xor (parity s x) := by simpa only [toggle,if_neg fresh] using parity_toggle i s x

theorem character_toggle (i : Fin n) (s : Finset (Fin n)) (x : Fin n→Bool) :
    character (toggle i s) x=sign (x i)*character s x := by
  change sign (parity (toggle i s) x)=sign (x i)*sign (parity s x)
  rw [parity_toggle,CubicEncoding.sign_xor]

theorem character_product (s : Finset (Fin n)) (x : Fin n→Bool) :
    character s x=∏ i∈s,sign (x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [Finset.prod_insert h,←ih,←character_toggle]
    simp [toggle,h]

def preferred (c : ℤ) := decide (0<c)

theorem term_floor (c : ℤ) (s : Finset (Fin n)) (x : Fin n→Bool) :
    c*character s x= -|c|+(if parity s x=preferred c then 0 else 2*|c|) := by
  by_cases pos : 0<c
  · cases h : parity s x <;> simp [character,preferred,h,pos,abs_of_pos pos]
    ring
  · cases h : parity s x <;> simp [character,preferred,h,pos,abs_of_nonpos (le_of_not_gt pos)]
    ring

private def localFactor (s : Finset (Fin n)) (i : Fin n) (b : Bool) : ℤ :=
  if i∈s then sign b else 1

private theorem full_product (s : Finset (Fin n)) (x : Fin n→Bool) :
    character s x=∏ i,localFactor s i (x i) := by
  rw [character_product,show (∏ i,localFactor s i (x i))=∏ i∈Finset.univ.filter (·∈s),sign (x i) from
    (Finset.prod_filter _ _).symm]
  simp

theorem character_trace (s : Finset (Fin n)) :
    (∑ x : Fin n→Bool,character s x)=if s=∅ then 2^n else 0 := by
  simp_rw [full_product]
  rw [← Fintype.prod_sum (localFactor s)]
  by_cases empty : s=∅
  · subst s; simp [localFactor]
  · obtain ⟨i,mem⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    rw [if_neg empty]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [localFactor,mem,Fintype.sum_bool,sign]

theorem orthogonal (s t : Finset (Fin n)) :
    (∑ x : Fin n→Bool,character s x*character t x)=if s=t then 2^n else 0 := by
  simp_rw [← character_symmDiff]
  rw [character_trace]
  simp

end PhysicalPnp.ClauseWalsh
