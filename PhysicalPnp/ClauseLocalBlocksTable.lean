import PhysicalPnp.ClauseLocalBlocks
import PhysicalPnp.ClauseLocalBlocksPack

/-! Meter the structural label pass and each materialized local table.
Literal tests charge up to three coordinate probes for each of membership,
index lookup and local-row selection. The group sort has at most three
names. -/
namespace PhysicalPnp.ClauseLocalBlocks
open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseEnergyPolynomial (Meter)
open ClauseLocalAffine (Block Bits)
open GroundReadoutTernary (Table)
open private restore from PhysicalPnp.GroundReadoutTernary

private def scopeMeter : CNF.Clause (Fin n)→Meter (Finset (Fin n))
  | [] => ⟨∅,1⟩
  | t::ts =>
    let r := scopeMeter ts
    ⟨insert t.1 r.value,r.work+2*r.value.card+3⟩

private theorem scope_value (c : CNF.Clause (Fin n)) : (scopeMeter c).value=scope c := by
  induction c with | nil => rfl | cons t c ih => simp [scopeMeter,scope] at ih ⊢; rw [ih]

private theorem scope_size (c : CNF.Clause (Fin n)) : (scope c).card≤c.length :=
  (List.toFinset_card_le _).trans_eq (List.length_map ..)

private theorem scope_work (c : CNF.Clause (Fin n)) (L : ℕ) (size : c.length≤L) :
    (scopeMeter c).work≤1+c.length*(2*L+3) := by
  induction c with
  | nil => simp [scopeMeter]
  | cons t c ih =>
    have bound : c.length≤L := (Nat.le_succ _).trans size
    have a := ih bound
    have b := (scope_size c).trans bound
    change (scopeMeter c).work+2*(scopeMeter c).value.card+3≤1+(c.length+1)*(2*L+3)
    rw [scope_value,Nat.succ_mul c.length]
    omega

def labelMeter : Formula n→Meter (List (Tagged n) × Bool)
  | [] => ⟨([],true),1⟩
  | c::F =>
    let s := scopeMeter c
    let r := labelMeter F
    ⟨((s.value,c)::r.value.1,decide (s.value.card≤3) && r.value.2),r.work+s.work+s.value.card+4⟩

theorem label_value (F : Formula n) : (labelMeter F).value=(label F,fits F) := by
  induction F with
  | nil => rfl
  | cons c F ih => simp [labelMeter,label,fits,scope_value] at ih ⊢; rw [ih]; exact ⟨rfl,rfl⟩

theorem label_work (F : Formula n) (L : ℕ) (size : literals F≤L) :
    (labelMeter F).work≤1+5*F.length+literals F*(2*L+4) := by
  induction F with
  | nil => simp [labelMeter,literals]
  | cons c F ih =>
    change c.length+literals F≤L at size
    have a := ih (by omega)
    have b := scope_work c L (by omega)
    have d := scope_size c
    change (labelMeter F).work+(scopeMeter c).work+(scopeMeter c).value.card+4≤
      1+5*(F.length+1)+(c.length+literals F)*(2*L+4)
    have link : c.length*(2*L+4)=c.length*(2*L+3)+c.length := by ring
    rw [scope_value,Nat.add_mul,link]
    omega

private def clauseTrial (x : Bits n) : CNF.Clause (Fin n)→Meter Bool
  | [] => ⟨false,1⟩
  | l::cs =>
    if x l.1=l.2 then ⟨true,16⟩ else
      let t := clauseTrial x cs
      ⟨t.value,t.work+16⟩

private theorem trial_clause (c : CNF.Clause (Fin n)) (x : Bits n) :
    (clauseTrial x c).value=c.eval x ∧ (clauseTrial x c).work≤1+16*c.length := by
  induction c with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons l c ih =>
    by_cases hit : x l.1=l.2 <;> simp [clauseTrial,hit,ih.1] <;> omega

private def trial (F : Formula n) (x : Bits n) : Meter Bool :=
  match F with
  | [] => ⟨true,1⟩
  | c::cs =>
    let p := clauseTrial x c
    if p.value then let r := trial cs x; ⟨r.value,p.work+r.work+2⟩ else ⟨false,p.work+2⟩

private theorem trial_spec (F : Formula n) (x : Bits n) :
    (trial F x).value=F.eval x ∧ (trial F x).work≤1+3*F.length+16*literals F := by
  induction F with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons c F ih =>
    have a := trial_clause c x
    cases eq : c.eval x <;> simp only [trial,a.1,eq,Bool.false_eq_true,if_false,if_true,CNF.eval_cons,
      Bool.false_and,Bool.true_and,ih.1,true_and,List.length_cons] <;>
      change _≤1+3*(F.length+1)+16*(c.length+literals F) <;> omega

private def tabulate : (k : ℕ)→(Bits k→Meter Bool)→Meter (Table k)
  | 0,f => let r := f Fin.elim0; ⟨.leaf r.value,r.work+1⟩
  | k+1,f =>
    let lo := tabulate k (fun x=>f (Fin.cons false x))
    let hi := tabulate k (fun x=>f (Fin.cons true x))
    ⟨.split lo.value hi.value,lo.work+hi.work+1⟩

private theorem table_value (k : ℕ) (f : Bits k→Meter Bool) :
    (tabulate k f).value=Table.make k (fun x=>(f x).value) := by
  induction k with | zero => rfl | succ k ih => simp [tabulate,Table.make,ih]

private theorem table_work (k H : ℕ) (f : Bits k→Meter Bool) (bound : ∀x,(f x).work≤H) :
    (tabulate k f).work+1≤(H+2)*2^k := by
  induction k with
  | zero => have p := bound Fin.elim0; simp [tabulate]; omega
  | succ k ih =>
    have a := ih (fun x=>f (Fin.cons false x)) (fun x=>bound _)
    have b := ih (fun x=>f (Fin.cons true x)) (fun x=>bound _)
    simp only [tabulate,pow_succ,←Nat.mul_assoc]
    omega

def buildMeter (s : Finset (Fin n)) (small : s.card≤3) (cs : Formula n) : Meter (Block n) :=
  let a := s.sort (·≤·)
  let t := tabulate a.length (fun y=>trial cs (restore a y))
  ⟨⟨a,Finset.sort_nodup _ _,by simpa [a] using small,t.value⟩,t.work+20⟩

theorem build_value (s : Finset (Fin n)) (small : s.card≤3) (cs : Formula n) :
    (buildMeter s small cs).value=build s small cs := by
  simp [buildMeter,build,table_value,trial_spec]

theorem build_work (s : Finset (Fin n)) (small : s.card≤3) (cs : Formula n) (L : ℕ)
    (size : cs.length≤L) (entries : literals cs≤L) : (buildMeter s small cs).work≤180*(L+1) := by
  let a := s.sort (·≤·)
  let f := fun y=>trial cs (restore a y)
  have steps := table_work a.length (1+3*cs.length+16*literals cs) f (fun y=>(trial_spec _ _).2)
  have rows : 2^a.length≤8 := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (show a.length≤3 by simpa [a] using small)
  have cap := steps.trans (Nat.mul_le_mul_left _ rows)
  change (tabulate a.length f).work+20≤_
  omega

end PhysicalPnp.ClauseLocalBlocks
