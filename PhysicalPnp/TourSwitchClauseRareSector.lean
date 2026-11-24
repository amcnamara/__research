import PhysicalPnp.TourSwitchClauseTraceRaw
import PhysicalPnp.TourSwitchClauseAverages

/-! Two raw files differing in one public sign have opposite SAT verdicts.
Every control sector except the all-true assignment has conjugate
permutations, including when the number of true literals differs. -/
namespace PhysicalPnp.TourSwitchClauseRouter.RareSector

open Std.Sat Equiv Equiv.Perm
open TourSwitchClauseRouter

private theorem multiplier {r t : Phase s} (ur : r≠0→IsUnit r) (ut : t≠0→IsUnit t) (zeros : r=0 ↔ t=0) :
    ∃g : (Phase s)ˣ,(g:Phase s)*r=t := by
  by_cases off:r=0
  · exact ⟨1,by simp [off,zeros.1 off]⟩
  · obtain ⟨a,ha⟩:=ur off
    obtain ⟨b,hb⟩:=ut (fun h=>off (zeros.2 h))
    exact ⟨b*a⁻¹,by rw [←ha,←hb]; simp [mul_assoc]⟩

theorem relabel (r t : Block b→Phase s) (prime : Nat.Prime (s+1)) (same : ∀j,r j=0 ↔ t j=0) :
    ∃e : Perm (Site s b),e.permCongr (router r)=router t := by
  choose g turns using fun j=>multiplier (prime_generates r prime j) (prime_generates t prime j) (same j)
  let e:=fiber fun j=>(g j).mulLeft
  have step (x : Phase s) (j : Block b) : e (x,j)=((g j:Phase s)*x,j) := rfl
  refine ⟨e,Equiv.ext fun v=>?_⟩
  obtain ⟨⟨x,j⟩,rfl⟩:=e.surjective v
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  simp only [step,router_apply]
  by_cases origin:x=0
  · simp [origin,step,turns]
  · have nz : (g j:Phase s)*x≠0 := by
      intro h
      apply origin
      apply (g j).mulLeft.injective
      simpa using h
    simp [origin,nz,step,mul_add,turns]

abbrev Control (n : ℕ) := Fin (n+1)→Bool
def target (n : ℕ) : Control n := fun _=>true
def negativeRow (n : ℕ) : CNF.Clause (Fin (n+1)) := List.ofFn fun i=>(i,false)
def extra (n : ℕ) (sign : Bool) : CNF.Clause (Fin (n+1)) := (0,sign)::negativeRow n
def formula (n : ℕ) (sign : Bool) : CNF (Fin (n+1)) := extra n sign::pinned (target n)
def file (n : ℕ) (sign : Bool) := HistoryCNF.serialize (formula n sign)

theorem one_public_sign (n : ℕ) : ∃tail,
    file n true=true::true::true::tail ∧ file n false=true::true::false::tail := ⟨_,rfl,rfl⟩

theorem negative_eval (n : ℕ) (a : Control n) :
    (negativeRow n).eval a=true ↔ a≠target n := by
  simp only [negativeRow,CNF.Clause.eval,List.any_eq_true,List.mem_ofFn]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,sat⟩ rfl
    simp [target] at sat
  · intro apart
    have ex : ∃i,a i=false := by
      by_contra! all
      exact apart (funext fun i=>Bool.eq_true_of_not_eq_false (all i))
    obtain ⟨i,h⟩:=ex
    exact ⟨_,⟨i,rfl⟩,by simp [h]⟩

theorem extra_on (n : ℕ) (a : Control n) : (extra n true).eval a=true := by
  by_cases eq:a=target n
  · subst a; simp [extra,CNF.Clause.eval,target]
  · have yes:=(negative_eval n a).2 eq
    simpa [extra,CNF.Clause.eval] using (show (a 0==true) || (negativeRow n).eval a from by simp [yes])

theorem eval (n : ℕ) (sign : Bool) (a : Control n) :
    (formula n sign).eval a=true ↔ sign=true ∧ a=target n := by
  change ((extra n sign).eval a && (pinned (target n)).eval a)=true ↔ _
  rw [Bool.and_eq_true, pinned_eval]
  constructor
  · rintro ⟨ok,rfl⟩
    cases sign
    · have bad : (negativeRow n).eval (target n)=false := Bool.eq_false_iff.mpr (fun h=>(negative_eval ..).1 h rfl)
      change ((target n 0==false) || (negativeRow n).eval (target n))=true at ok
      simp [target,bad] at ok
    · exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩; exact ⟨extra_on ..,rfl⟩

theorem file_verdict (n : ℕ) (sign : Bool) : HistoryCNF.binarySATLanguage (file n sign)=sign := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct, file,HistoryCNF.serialize_sat_iff]
  simp [eval]

theorem same_slots (n : ℕ) (sign : Bool) : slots (formula n sign)=slots (formula n true) := by
  simp [formula,extra,slots,width]

abbrev labels (n : ℕ) := Site (slots (formula n true)) (formula n true).length
def action (n : ℕ) (sign : Bool) (a : Control n) : Perm (labels n) := program (slots (formula n true)) (formula n sign) a

theorem other_sectors (n : ℕ) (a : Control n) (apart : a≠target n) :
    ∃e : Perm (labels n),e.permCongr (action n true a)=action n false a := by
  simp only [action,program_eq]
  apply relabel _ _ (slot_prime _)
  intro j
  refine Fin.cases (Iff.rfl) (fun i=>?_) j
  have active (sign : Bool) := row_active (slots (formula n true)) (formula n sign) a i
    (by rw [←same_slots n sign]; exact slot_large _ _ (List.get_mem ..))
  have equal : ((formula n true).get i).eval a=((formula n false).get i).eval a := by
    refine Fin.cases ?_ (fun k=>rfl) i
    change (extra n true).eval a=(extra n false).eval a
    have yes:=(negative_eval n a).2 apart
    change ((a 0==true) || (negativeRow n).eval a)=((a 0==false) || (negativeRow n).eval a)
    simp [yes]
  exact not_iff_not.mp ((active true).trans (equal ▸ (active false).symm))

end PhysicalPnp.TourSwitchClauseRouter.RareSector
