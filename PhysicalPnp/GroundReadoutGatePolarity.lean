import PhysicalPnp.GroundReadoutGateError

/-! A single physical pass bit may be passed through any publicly selected
unary Boolean decoder. Its optimal worst-row error on the OR occurrence is
one sixth. Three legal and three illegal rows give the full asymmetric tradeoff. -/
namespace PhysicalPnp.GroundReadoutGatePolarity

open GroundReadoutGate (Triple Predicate gate Closed)
open GroundReadoutGadgets (Physical)
open GroundReadoutGateError (critical miss error)
open SignedGroundMedian (combine middle)

def flipOutput (x : Triple) (j : Fin 3) := if j=2 then !(x j) else x j

def row (s : Bool) : Fin 6→Triple :=
  ![critical s 0,critical s 1,critical s 2,
    flipOutput (critical s 0),flipOutput (critical s 1),flipOutput (critical s 2)]

def legal (p : Fin 6) := decide (p.val<3)

private def key (b : Bool) (j : Fin 3) : Fin 6 :=
  if b then ⟨j.val,by omega⟩ else ⟨j.val+3,by omega⟩

theorem distinct : ∀s : Bool,Function.Injective (row s) := by unfold Function.Injective; decide

theorem labels : ∀(s : Bool) (p : Fin 6),gate s (row s p)=legal p := by decide

theorem union_rows : ∀(s : Bool) (x : Triple),
    (∃p,x=row s p) ↔ ∃j,x=critical s j ∨ x=flipOutput (critical s j) := by decide

private theorem key_kind : ∀(b : Bool) (j : Fin 3),legal (key b j)=b := by decide

private theorem majority_row : ∀s b : Bool,
    combine middle (row s (key b 0)) (row s (key b 1)) (row s (key b 2))=row s (key (!b) 0) := by decide

private theorem unary_form : ∀f : Bool→Bool, ∃b : Bool,(∀v,f v=b) ∨ (∀v,f v=(b ^^ v)) := by decide

private theorem missed (s : Bool) (r : Predicate) (closed : Closed r) (post : Bool→Bool) :
    ∃p,post (r (row s p))≠gate s (row s p) := by
  by_contra! agree
  obtain ⟨b,constant|invert⟩ := unary_form post
  · have bad := agree (key (!b) 0)
    rw [constant,labels,key_kind] at bad
    cases b <;> contradiction
  · have cancel : ∀u v : Bool,(u ^^ (u ^^ v))=v := by decide
    have internal (p) : r (row s p)=(b ^^ legal p) := by
      simpa only [invert,labels,cancel] using congrArg (fun u=>b ^^ u) (agree p)
    have all (j : Fin 3) : r (row s (key (!b) j))=true := by
      rw [internal,key_kind]
      cases b <;> rfl
    have outside : r (row s (key b 0))=false := by rw [internal,key_kind,Bool.xor_self]
    have bad := closed _ _ _ (all 0) (all 1) (all 2)
    rw [majority_row,Bool.not_not,outside] at bad
    contradiction

theorem six_sum [Fintype I] (mass : I→ℚ) (nonneg : ∀i,0≤mass i) (normalized : ∑i,mass i=1)
    (table : I→Predicate) (physical : ∀i,Physical (table i)) (post : I→Bool→Bool) (s : Bool) :
    (1:ℚ) ≤ ∑p : Fin 6,error mass (fun i=>post i ∘ table i) s (row s p) := by
  have per (i : I) : (1:ℕ) ≤ ∑p : Fin 6,miss (post i ∘ table i) s (row s p) := by
    obtain ⟨p,bad⟩ := missed s (table i) (GroundReadoutGadgets.necessary _ (physical i)) (post i)
    simpa only [miss,Function.comp_apply,if_neg bad] using
      (Finset.single_le_sum (fun (j : Fin 6) _=>Nat.zero_le (miss (post i ∘ table i) s (row s j))) (Finset.mem_univ p))
  rw [←normalized]
  unfold error
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [←Finset.mul_sum]
  have bound : (1:ℚ) ≤ ∑p : Fin 6,(miss (post i ∘ table i) s (row s p):ℚ) := by exact_mod_cast per i
  simpa only [mul_one] using mul_le_mul_of_nonneg_left bound (nonneg i)

theorem worst_row [Fintype I] (mass : I→ℚ) (nonneg : ∀i,0≤mass i) (normalized : ∑i,mass i=1)
    (table : I→Predicate) (physical : ∀i,Physical (table i)) (post : I→Bool→Bool) (s : Bool) :
    ∃p : Fin 6, 1/6≤error mass (fun i=>post i ∘ table i) s (row s p) := by
  have lower := six_sum mass nonneg normalized table physical post s
  by_contra! small
  have upper := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty (fun p _=>small p)
  norm_num at upper
  linarith only [lower,upper]

/-- The external decoder restores this one-row toggle from a physical majority-closed table. -/
def toggle (s : Bool) (p : Fin 6) (x : Triple) := gate s x ^^ decide (x=row s p)
def apparatus (s : Bool) (p : Fin 6) (x : Triple) := (!legal p) ^^ toggle s p x
def decode (p : Fin 6) (b : Bool) := (!legal p) ^^ b

theorem gadget (s : Bool) (p : Fin 6) : Physical (apparatus s p) := by
  apply GroundReadoutGadgets.sufficient
  apply (GroundReadoutGate.closed_iff_pairs _).mpr
  exact (show ∀(t : Bool) (j : Fin 6) (x : Triple),
    apparatus t j x=true ↔ GroundReadoutGate.fromPairs (apparatus t j) x from by
      unfold GroundReadoutGate.fromPairs
      decide) s p

theorem decoded (s : Bool) (p : Fin 6) : decode p ∘ apparatus s p=toggle s p := by
  funext x
  simp [decode,apparatus]

theorem row_error (mass : Fin 6→ℚ) (s : Bool) (j : Fin 6) :
    error mass (toggle s) s (row s j)=mass j := by
  have single : ∀(t : Bool) (i k : Fin 6),miss (toggle t i) t (row t k)=if i=k then 1 else 0 := by decide
  simp [error,single]

private theorem outside_error (mass : Fin 6→ℚ) (s : Bool) (x : Triple) (outside : ∀p,x≠row s p) :
    error mass (toggle s) s x=0 := by simp [error,miss,toggle,outside]

theorem uniform_profile (s : Bool) (x : Triple) :
    error (fun _ : Fin 6=>1/6) (fun p=>decode p ∘ apparatus s p) s x =
      if ∃j,x=row s j then 1/6 else 0 := by
  simp only [decoded]
  split_ifs with hit
  · obtain ⟨j,rfl⟩ := hit
    exact row_error _ s j
  · exact outside_error _ s x (not_exists.mp hit)

def Admissible (s : Bool) (α β : ℚ) :=
  ∃ (n : ℕ) (mass : Fin n→ℚ) (table : Fin n→Predicate) (post : Fin n→Bool→Bool),
    (∀i,0≤mass i) ∧ (∑i,mass i)=1 ∧ (∀i,Physical (table i)) ∧
    ∀x,error mass (fun i=>post i ∘ table i) s x ≤ if gate s x then α else β

private theorem sum_groups (a b : ℚ) : (∑p : Fin 6,if legal p then a else b)=3*a+3*b := by
  simp [Fin.sum_univ_succ,legal]
  ring

def weights (α : ℚ) (p : Fin 6) : ℚ := if legal p then min α (1/3) else 1/3-min α (1/3)

theorem tradeoff (s : Bool) (α β : ℚ) (a : 0≤α) (b : 0≤β) :
    Admissible s α β ↔ 1≤3*α+3*β := by
  constructor
  · rintro ⟨_,mass,table,post,nonneg,unit,ok,bounds⟩
    have sum := six_sum mass nonneg unit table ok post s
    apply sum.trans
    rw [←sum_groups]
    exact Finset.sum_le_sum (fun p _=>by simpa only [labels] using bounds (row s p))
  · intro enough
    have mpos : 0≤min α (1/3) := le_min a (by norm_num)
    have mcap := min_le_right α (1/3:ℚ)
    have ncap : 1/3-min α (1/3)≤β := by
      by_cases low : α≤1/3
      · rw [min_eq_left low]
        linarith only [enough]
      · rw [min_eq_right (le_of_not_ge low)]
        linarith only [b]
    refine ⟨6,weights α,apparatus s,decode,fun i=>?_,?_,gadget s,fun x=>?_⟩
    · unfold weights
      split <;> linarith only [mpos,mcap]
    · simp only [weights,sum_groups]
      ring
    · simp only [decoded]
      by_cases included : ∃p,x=row s p
      · obtain ⟨p,rfl⟩ := included
        rw [row_error,labels,weights]
        split
        · exact min_le_left _ _
        · exact ncap
      · rw [outside_error _ _ x (not_exists.mp included)]
        cases gate s x <;> assumption

theorem symmetric (s : Bool) (ε : ℚ) (nonnegative : 0≤ε) : Admissible s ε ε ↔ 1/6≤ε := by
  rw [tradeoff s ε ε nonnegative nonnegative]
  constructor <;> intro h <;> linarith only [h]

theorem attainable_sixth (s : Bool) : Admissible s (1/6) (1/6) := (symmetric _ _ (by norm_num)).mpr le_rfl

end PhysicalPnp.GroundReadoutGatePolarity
