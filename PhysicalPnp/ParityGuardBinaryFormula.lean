import PhysicalPnp.ParityGuardBinaryOffset
import PhysicalPnp.ParityGuardFormula

/-! Fixed parity supports, a fixed threshold, and one bit of strength
per mounted measurement realize every width-three formula on n source
bits with at most m clauses. The physical objective is the bare signed
sum of the measured characters. -/
namespace PhysicalPnp.ParityGuardBinaryFormula

open LocalReferenceSpin (Formula)
open ParityGuardFormula (Index key coefficients)
open CubicEncoding (sign)
open ClauseWalsh (parity)

def radius (m : ℕ) := 8*m
abbrev Board (n m : ℕ) := ParityGuardBinary.FullSite (Index n) (radius m)

def channel [Fintype I] : ParityGuardBinary.FullSite I R→ParityGuard.Cell I
  | .inl (.inl (i,b,_)) => some (b,i)
  | .inl (.inr _) => none
  | .inr _ => none

def support (n m : ℕ) (s : Board n m) : Finset (Fin (n+1)) :=
  ParityGuard.support (key n) (channel s)

def strength (F : Formula n) (m : ℕ) : Board n m→ℕ :=
  ParityGuardBinary.fullStrength (ClauseWalshTemplate.coefficient F ∅) (coefficients F)

def energy (F : Formula n) (m : ℕ) (v : Fin (n+1)→Bool) : ℤ :=
  ∑s : Board n m,(strength F m s:ℤ)*sign (parity (support n m s) v)

def threshold (n m : ℕ) : ℤ := -(ParityGuardBinary.calibration (Index n) (radius m):ℤ)

theorem binary (F : Formula n) (m : ℕ) (s : Board n m) : strength F m s=1 ∨ strength F m s=2 :=
  ParityGuardBinary.full_binary _ _ s

/-- One bit at each fixed site selects its two available physical levels. -/
def program (F : Formula n) (m : ℕ) (s : Board n m) := decide (strength F m s=2)

def run (n m : ℕ) (bits : Board n m→Bool) (v : Fin (n+1)→Bool) : ℤ :=
  ∑s : Board n m,(if bits s then (2:ℤ) else 1)*sign (parity (support n m s) v)

theorem run_program (F : Formula n) (m : ℕ) (v : Fin (n+1)→Bool) : run n m (program F m) v=energy F m v := by
  apply Finset.sum_congr rfl
  intro s _
  rcases binary F m s with h|h <;> simp [program,h]

theorem arity (n m : ℕ) (s : Board n m) : (support n m s).Nonempty ∧ (support n m s).card≤4 := by
  refine ⟨?_,ParityGuard.support_width _ 3 (fun i=>(ParityGuardFormula.key_spec i).1) _⟩
  unfold support
  cases channel s with
  | none => simp [ParityGuard.support]
  | some p =>
    rcases p with ⟨b,i⟩
    cases b with
    | false =>
      obtain ⟨x,h⟩ := Finset.nonempty_iff_ne_empty.mpr (ParityGuardFormula.key_spec i).2
      exact ⟨x.succ,Finset.mem_map.mpr ⟨x,h,rfl⟩⟩
    | true => exact Finset.insert_nonempty ..

theorem site_count (n m : ℕ) :
    Fintype.card (Board n m)=4*(8*m)*(ParityGuardFormula.directions n).length+1+2*(8*m) := by
  rw [ParityGuardBinary.full_count]
  simp [Index,radius]

theorem budget (n m : ℕ) : Fintype.card (Board n m)≤32*m*(n+1)^3+16*m+1 := by
  rw [site_count]
  have size : (ParityGuardFormula.directions n).length≤(n+1)^3 :=
    (List.length_filter_le _ _).trans (ClauseWalshTemplate.slots_bound n)
  nlinarith [Nat.mul_le_mul_left (32*m) size]

private theorem channel_outcome [Fintype I] (q : I→Bool) (g : Bool) (s : ParityGuardBinary.FullSite I R) :
    ParityGuard.outcome q g (channel s)=ParityGuardBinary.fullOutcome q g s := by
  rcases s with (⟨i,b,j⟩|j)|j <;> try rfl
  cases b <;> rfl

theorem raw (F : Formula n) (m : ℕ) (v : Fin (n+1)→Bool) :
    energy F m v=ParityGuardBinary.rawEnergy (radius m) (ClauseWalshTemplate.coefficient F ∅) (coefficients F)
      (fun i=>parity (key n i) (Fin.tail v)) (v 0) := by
  unfold energy ParityGuardBinary.rawEnergy
  apply Finset.sum_congr rfl
  intro s _
  simp only [support,ParityGuard.support_read,channel_outcome,strength]

theorem bound_const (F : Formula n) (narrow : ∀c∈F,c.length≤3) (hm : F.length≤m) :
    |ClauseWalshTemplate.coefficient F ∅|≤(radius m:ℤ) := by
  have h := ClauseWalshTemplate.coefficient_bound F narrow ∅
  unfold radius; push_cast; omega

theorem bound_slot (F : Formula n) (narrow : ∀c∈F,c.length≤3) (hm : F.length≤m) (i : Index n) :
    |coefficients F i|≤(radius m:ℤ) := by
  have h := ParityGuardFormula.bounded F narrow i
  simp only [ParityGuardFormula.bound,Nat.cast_mul,Nat.cast_ofNat] at h
  unfold radius; push_cast; omega

theorem active (F : Formula n) (narrow : ∀c∈F,c.length≤3) (hm : F.length≤m) (x : Fin n→Bool) :
    energy F m (Fin.cons true x)=threshold n m+8*(EqualityChainCut.violations F x:ℤ) := by
  rw [raw,Fin.tail_cons,Fin.cons_zero]
  have h := ParityGuardBinary.calibrated_active _ _ _ (bound_const F narrow hm) (bound_slot F narrow hm)
    (fun i=>parity (key n i) x)
  change _=ParityGuard.source _ _ _ at h
  rw [ParityGuardFormula.signed_exact F narrow x] at h
  unfold threshold
  omega

theorem inactive (F : Formula n) (narrow : ∀c∈F,c.length≤3) (hm : F.length≤m) (x : Fin n→Bool) :
    threshold n m+8*(EqualityChainCut.violations F x:ℤ)+2≤energy F m (Fin.cons false x) := by
  rw [←active F narrow hm x,raw,raw,Fin.tail_cons,Fin.cons_zero,Fin.cons_zero]
  exact ParityGuardBinary.raw_gap _ _ _ (bound_const F narrow hm) (bound_slot F narrow hm) _

theorem lower (F : Formula n) (narrow : ∀c∈F,c.length≤3) (hm : F.length≤m) (v : Fin (n+1)→Bool) :
    threshold n m+8*(EqualityChainCut.violations F (Fin.tail v):ℤ)≤energy F m v := by
  have eta := Fin.cons_self_tail v
  cases h : v 0 with
  | true => have eq := active F narrow hm (Fin.tail v); rw [h] at eta; rw [eta] at eq; exact eq.ge
  | false => have g := inactive F narrow hm (Fin.tail v); rw [h] at eta; rw [eta] at g; omega

theorem at_threshold_iff (F : Formula n) (narrow : ∀c∈F,c.length≤3) (hm : F.length≤m) (v : Fin (n+1)→Bool) :
    energy F m v=threshold n m ↔ v 0=true ∧ F.eval (Fin.tail v)=true := by
  have eta := Fin.cons_self_tail v
  rw [←EqualityChainCut.zero_violations]
  cases h : v 0
  · rw [h] at eta
    have bad := inactive F narrow hm (Fin.tail v)
    rw [eta] at bad
    simp only [Bool.false_eq_true,false_and,iff_false]; omega
  · rw [h] at eta
    have hit := active F narrow hm (Fin.tail v)
    rw [eta] at hit
    simp only [true_and]; omega

def models (F : Formula n) (narrow : ∀c∈F,c.length≤3) (hm : F.length≤m) :
    {v : Fin (n+1)→Bool // energy F m v=threshold n m} ≃ ParsimoniousCNF.Models F where
  toFun v := ⟨Fin.tail v.1,((at_threshold_iff F narrow hm _).1 v.2).2⟩
  invFun x := ⟨Fin.cons true x.1,(at_threshold_iff F narrow hm _).2 (by simpa using x.2)⟩
  left_inv v := by
    apply Subtype.ext
    change Fin.cons true (Fin.tail v.1)=v.1
    rw [←((at_threshold_iff F narrow hm _).1 v.2).1,Fin.cons_self_tail]
  right_inv x := by
    apply Subtype.ext
    funext i
    exact Fin.cons_succ (α:=fun _=>Bool) true x.val i

theorem rejected_gap (F : Formula n) (narrow : ∀c∈F,c.length≤3) (hm : F.length≤m)
    (unsat : ¬∃x,F.eval x=true) (v : Fin (n+1)→Bool) : threshold n m+8≤energy F m v := by
  have bad : EqualityChainCut.violations F (Fin.tail v)≠0 :=
    fun eq=>unsat ⟨_,(EqualityChainCut.zero_violations _ _).1 eq⟩
  have h := lower F narrow hm v
  omega

theorem minimum_iff (F : Formula n) (narrow : ∀c∈F,c.length≤3) (hm : F.length≤m) (v : Fin (n+1)→Bool) :
    (∀u,energy F m v≤energy F m u) ↔
      v 0=true ∧ ∀x,EqualityChainCut.violations F (Fin.tail v)≤EqualityChainCut.violations F x := by
  have eta := Fin.cons_self_tail v
  constructor
  · intro opt
    have on : v 0=true := by
      cases h : v 0 with
      | true => rfl
      | false =>
        rw [h] at eta
        have bad := inactive F narrow hm (Fin.tail v)
        rw [eta] at bad
        have good := opt (Fin.cons true (Fin.tail v))
        rw [active F narrow hm] at good
        omega
    rw [on] at eta
    refine ⟨on,fun x=>?_⟩
    have h := opt (Fin.cons true x)
    rw [←eta,active F narrow hm,active F narrow hm] at h
    omega
  · rintro ⟨on,best⟩ u
    rw [on] at eta
    have hx := active F narrow hm (Fin.tail v)
    rw [eta] at hx
    have hu := Fin.cons_self_tail u
    have b := best (Fin.tail u)
    cases g : u 0 with
    | false => have y := inactive F narrow hm (Fin.tail u); rw [g] at hu; rw [hu] at y; omega
    | true => have y := active F narrow hm (Fin.tail u); rw [g] at hu; rw [hu] at y; omega

end PhysicalPnp.ParityGuardBinaryFormula
