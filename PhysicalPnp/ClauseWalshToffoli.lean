import PhysicalPnp.ClauseWalsh
import PhysicalPnp.ClauseReversibleControl

/-! The full Walsh expansion of the growing public Toffoli control. A single
reversible nonlinear gate introduces exactly three nonsingleton characters
in addition to the singleton measurements of every original site. -/

namespace PhysicalPnp.ClauseWalshToffoli

open LocalReferenceSpin (Formula)
open ClauseReversibleControl (first second target triple Bits gate forbidden formula row toffoli)
open ClauseWalsh (Term Terms coeff evaluate character parity polarity table)
open private sum_rows mem_formula row_violations from PhysicalPnp.ClauseReversibleControl

def firstPair (n : ℕ) : Finset (Fin (n+3)) := {first n,target n}
def secondPair (n : ℕ) : Finset (Fin (n+3)) := {second n,target n}

def targetWeight (want : Bits n) := 2*polarity (want (target n))

def singleWeight (want : Bits n) (i : Fin (n+3)) :=
  if i=target n then targetWeight want else 4*polarity (want i)

def extra (n : ℕ) (z : ℤ) : Terms (n+3) :=
  [(secondPair n,z),(firstPair n,z),(triple n,-z)]

def gateRecords (n : ℕ) (b : Bool) : Terms (n+3) :=
  (∅,4)::({target n},2*polarity b)::extra n (2*polarity b)

def template (want : Bits n) : Terms (n+3) :=
  (∅,4*(n+3:ℕ))::(List.ofFn (fun i=>({i},singleWeight want i))++extra n (targetWeight want))

theorem firstPair_parity (n : ℕ) (x : Bits n) :
    parity (firstPair n) x=(x (first n)).xor (x (target n)) := by
  rw [firstPair,ClauseWalsh.parity_insert _ _ (by simp [first,target,Fin.ext_iff]),ClauseWalsh.parity_singleton]

theorem secondPair_parity (n : ℕ) (x : Bits n) :
    parity (secondPair n) x=(x (second n)).xor (x (target n)) := by
  rw [secondPair,ClauseWalsh.parity_insert _ _ (by simp [second,target,Fin.ext_iff]),ClauseWalsh.parity_singleton]

theorem triple_parity (n : ℕ) (x : Bits n) :
    parity (triple n) x=(x (first n)).xor ((x (second n)).xor (x (target n))) := by
  change parity (insert (first n) (secondPair n)) x=_
  rw [ClauseWalsh.parity_insert _ _ (by simp [secondPair,first,second,target,Fin.ext_iff]),secondPair_parity]

theorem gate_expansion (n : ℕ) (b : Bool) (x : Bits n) :
    evaluate x (gateRecords n b)=8*(EqualityChainCut.violations (gate n b) x:ℤ) := by
  rw [ClauseReversibleControl.gate_violations]
  cases p : x (first n) <;> cases q : x (second n) <;> cases r : x (target n) <;> cases b <;>
    simp [gateRecords,extra,character,firstPair_parity,secondPair_parity,triple_parity,toffoli,p,q,r,polarity]

theorem width_formula (want : Bits n) : ClauseWalsh.width (formula want)=3 := by
  apply Nat.le_antisymm
  · apply ClauseWalsh.width_le
    intro c mem
    rcases (mem_formula _ _).mp mem with g|⟨i,_,rfl⟩
    · rcases List.mem_cons.mp g with rfl|g
      · simp [forbidden]
      · rcases List.mem_cons.mp g with rfl|g
        · simp [forbidden]
        · rcases List.mem_cons.mp g with rfl|g
          · simp [forbidden]
          · rcases List.mem_singleton.mp g with rfl; simp [forbidden]
    · simp
  · let c := forbidden n (want (target n)) false false
    exact ClauseWalsh.width_spec (formula want) c ((mem_formula ..).mpr (.inl List.mem_cons_self))

theorem scale_formula (want : Bits n) : ClauseWalsh.scale (formula want)=8 := by
  rw [ClauseWalsh.scale,width_formula]; decide

private theorem row_exact (want x : Bits n) (i : Fin (n+3)) :
    8*(EqualityChainCut.violations (row want i) x:ℤ)=
      4+singleWeight want i*character {i} x+(if i=target n then evaluate x (extra n (targetWeight want)) else 0) := by
  by_cases hit : i=target n
  · subst i
    have e := gate_expansion n (want (target n)) x
    simpa only [row,if_true,singleWeight,targetWeight,gateRecords,ClauseWalsh.evaluate_cons,
      ClauseWalsh.character_empty,mul_one,add_assoc] using e.symm
  · rw [row_violations]
    cases a : x i <;> cases b : want i <;>
      simp [toffoli,singleWeight,hit,polarity,character,ClauseWalsh.parity_singleton,a,b]

theorem template_exact (want x : Bits n) :
    evaluate x (template want)=8*(EqualityChainCut.violations (formula want) x:ℤ) := by
  have rows := sum_rows want (fun F=>8*(EqualityChainCut.violations F x:ℤ))
    rfl (by intros; simp [EqualityChainCut.violations,mul_add])
  dsimp only at rows
  rw [rows]
  simp_rw [row_exact]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [template,ClauseWalsh.evaluate_cons,ClauseWalsh.character_empty,mul_one,ClauseWalsh.evaluate_append]
  have singles : evaluate x (List.ofFn (fun i=>({i},singleWeight want i)))=
      ∑ i,singleWeight want i*character {i} x := by
    rw [evaluate,List.map_ofFn,List.sum_ofFn]
    rfl
  rw [singles]
  ring

theorem template_coeff (want : Bits n) (s : Finset (Fin (n+3))) :
    coeff (table (formula want)) s=coeff (template want) s :=
  ClauseWalsh.coefficients_unique _ _ (fun w=> by rw [ClauseWalsh.table_exact,scale_formula,template_exact]) s

end PhysicalPnp.ClauseWalshToffoli
