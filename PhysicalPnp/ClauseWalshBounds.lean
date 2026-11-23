import PhysicalPnp.ClauseWalsh
import PhysicalPnp.ClauseEnergyPolynomialCost

/-! Raw character record counts, maximal support width, and a signed
coefficient bound. The absolute sum of all records from one clause is
exactly the common scale even when records subsequently cancel. -/

namespace PhysicalPnp.ClauseWalsh

open Std.Sat
open LocalReferenceSpin (Formula)
open private keys live coeff_absent from PhysicalPnp.ClauseEnergyPolynomial

theorem clause_size (c : CNF.Clause (Fin n)) : (clause c).length=2^c.length := by
  induction c with
  | nil => rfl
  | cons p c ih => rcases p with ⟨i,b⟩; simp [clause,shifted,ih,pow_succ,Nat.mul_two]

theorem raw_size (F : Formula n) (W : ℕ) (h : ∀ c∈F,c.length≤W) (liftWidth : ℕ) :
    (rawAt liftWidth F).length≤F.length*2^W := by
  induction F with
  | nil => simp [rawAt]
  | cons c F ih =>
    change (liftScale _ (clause c)++rawAt liftWidth F).length≤_
    rw [List.length_append]
    have bound := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (h c List.mem_cons_self)
    have tail := ih (fun d mem=>h d (List.mem_cons_of_mem _ mem))
    simp only [liftScale,List.length_map,clause_size,List.length_cons,Nat.succ_mul]
    omega

theorem table_size (F : Formula n) : (table F).length≤(raw F).length := by
  simp only [table,ClauseEnergyPolynomial.collect,List.length_map,live,keys]
  exact (List.length_filter_le ..).trans ((List.dedup_sublist _).length_le.trans_eq (List.length_map ..))

def norm (ts : Terms n) : ℤ := (ts.map (fun p=>|p.2|)).sum

@[simp] theorem norm_nil : norm ([] : Terms n)=0 := rfl
@[simp] theorem norm_cons (p : Term n) (ts : Terms n) : norm (p::ts)=|p.2|+norm ts := rfl
theorem norm_append (ts us : Terms n) : norm (ts++us)=norm ts+norm us := by simp [norm]

private theorem norm_shift (i : Fin n) (b : Bool) (ts : Terms n) :
    norm (shifted i (polarity b) ts)=norm ts := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    change |polarity b*p.2|+norm (shifted i (polarity b) ts)=_
    rw [ih,abs_mul,norm_cons]
    cases b <;> simp [polarity]

theorem clause_norm (c : CNF.Clause (Fin n)) : norm (clause c)=(2:ℤ)^c.length := by
  induction c with
  | nil => simp [clause,norm]
  | cons p c ih => rcases p with ⟨i,b⟩; simp [clause,norm_append,norm_shift,ih,pow_succ,mul_two]

private theorem norm_lift (v : ℤ) (ts : Terms n) : norm (liftScale v ts)=|v| * norm ts := by
  induction ts with
  | nil => simp [liftScale]
  | cons p ts ih =>
    change |v*p.2|+norm (liftScale v ts)=_
    rw [abs_mul,ih,norm_cons,mul_add]

theorem raw_norm (W : ℕ) (F : Formula n) (h : ∀ c∈F,c.length≤W) :
    norm (rawAt W F)=(F.length:ℤ)*2^W := by
  induction F with
  | nil => simp [rawAt]
  | cons c F ih =>
    change norm (liftScale _ (clause c)++rawAt W F)=_
    rw [norm_append,norm_lift,clause_norm,abs_of_nonneg (by positivity),←pow_add,
      Nat.sub_add_cancel (h c List.mem_cons_self),ih (fun d mem=>h d (List.mem_cons_of_mem _ mem))]
    simp [add_mul,add_comm]

theorem coefficient_bound (ts : Terms n) (s : Finset (Fin n)) : |coeff ts s|≤norm ts := by
  induction ts with
  | nil => simp [coeff,ClauseEnergyPolynomial.coeff]
  | cons p ts ih =>
    change |(if p.1=s then p.2 else 0)+coeff ts s|≤_
    apply (abs_add_le ..).trans
    apply add_le_add _ ih
    by_cases eq : p.1=s <;> simp [eq]

private theorem norm_sublist {ts us : Terms n} (sub : ts.Sublist us) : norm ts≤norm us := by
  induction sub with
  | slnil => rfl
  | cons _ _ ih => rw [norm_cons]; exact ih.trans (le_add_of_nonneg_left (abs_nonneg _))
  | cons₂ _ _ ih => simpa only [norm_cons,add_le_add_iff_left] using ih

/-- Includes every prefix and suffix of the actual integer accumulator. -/
theorem partial_bound (F : Formula n) (ts : Terms n) (sub : ts.Sublist (raw F)) (s : Finset (Fin n)) :
    |coeff ts s|≤(F.length:ℤ)*scale F :=
  (coefficient_bound ts s).trans ((norm_sublist sub).trans_eq (raw_norm _ F (width_spec F)))

private theorem clause_supports (c : CNF.Clause (Fin n)) (t : Term n) (mem : t∈clause c) :
    t.1.card≤c.length := by
  induction c generalizing t with
  | nil =>
    have e : t=(∅,1) := by simpa [clause] using mem
    subst t; simp
  | cons p c ih =>
    rcases p with ⟨i,b⟩
    rcases List.mem_append.mp mem with orig|shift
    · exact (ih _ orig).trans (Nat.le_succ _)
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp shift
      have small := ih u hu
      by_cases hit : i∈u.1
      · exact (show (toggle i u.1).card≤u.1.card by simpa only [toggle,if_pos hit] using Finset.card_erase_le).trans
          (small.trans (Nat.le_succ _))
      · simpa only [toggle,if_neg hit,List.length_cons] using
          (Finset.card_insert_le i u.1).trans (Nat.succ_le_succ small)

theorem record_bounds (F : Formula n) (s : Finset (Fin n)) (c : ℤ) (mem : (s,c)∈table F) :
    s.card≤width F ∧ |c|≤(F.length:ℤ)*scale F := by
  obtain ⟨val,nz⟩ := (table_mem F s c).mp mem
  have occurs : s∈(raw F).map Prod.fst := by
    by_contra miss
    exact nz (val.symm.trans (coeff_absent _ _ miss))
  obtain ⟨u,hu,key⟩ := List.mem_map.mp occurs
  obtain ⟨d,hd,hd'⟩ := List.mem_flatMap.mp hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd'
  exact ⟨key ▸ (clause_supports d v hv).trans (width_spec F d hd),
    val ▸ partial_bound F _ (List.Sublist.refl _) s⟩

def magnitudeBits (F : Formula n) := (F.length*2^(width F)).log2+1

theorem coefficient_bits (F : Formula n) (ts : Terms n) (sub : ts.Sublist (raw F)) (s : Finset (Fin n)) :
    |coeff ts s|<(2:ℤ)^(magnitudeBits F) := by
  apply (partial_bound F ts sub s).trans_lt
  unfold scale magnitudeBits
  exact_mod_cast (@Nat.lt_log2_self (F.length*2^(width F)))

theorem width_three (F : Formula n) (h : ∀ c∈F,c.length≤3) :
    scale F≤8 ∧ (raw F).length≤8*F.length ∧ (table F).length≤8*F.length ∧
      ∀ t∈table F,t.1.card≤3 ∧ |t.2|≤8*(F.length:ℤ) := by
  have w := width_le F 3 h
  have scaleBound : scale F≤8 := pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2) w
  have count : (raw F).length≤8*F.length := by simpa [Nat.mul_comm] using raw_size F 3 h (width F)
  refine ⟨scaleBound,count,(table_size F).trans count,?_⟩
  rintro ⟨s,c⟩ mem
  have ⟨size,weight⟩ := record_bounds F s c mem
  exact ⟨size.trans w,weight.trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_left scaleBound (Nat.cast_nonneg F.length))⟩

end PhysicalPnp.ClauseWalsh
