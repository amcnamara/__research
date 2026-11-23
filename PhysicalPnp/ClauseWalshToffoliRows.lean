import PhysicalPnp.ClauseWalshToffoli
import PhysicalPnp.ClauseParityEnergy
import PhysicalPnp.ParityBasis

/-! Identify the actual canonical table of the Toffoli formulas even though
the collector may order its records differently from the gate expansion. -/

namespace PhysicalPnp.ClauseWalshToffoli

open ClauseReversibleControl (first second target triple Bits formula)
open ClauseWalsh (Term Terms coeff table)
open ClauseParityEnergy (moving supports)
open private coeff_absent from PhysicalPnp.ClauseEnergyPolynomial

def singles (n : ℕ) : List (Finset (Fin (n+3))) := List.ofFn (fun i=>{i})

def more (n : ℕ) := [secondPair n,firstPair n,triple n]

def rowList (want : Bits n) := supports (moving (table (formula want)))

theorem extra_size (n : ℕ) (s : Finset (Fin (n+3))) (mem : s∈more n) : 2≤s.card := by
  rcases List.mem_cons.mp mem with rfl|mem
  · exact Nat.le_refl 2
  rcases List.mem_cons.mp mem with rfl|mem
  · exact Nat.le_refl 2
  obtain rfl := List.mem_singleton.mp mem
  rw [ClauseReversibleControl.triple_card]
  decide

private theorem expected_nodup (n : ℕ) : (singles n++more n).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_ofFn_ofInjective Finset.singleton_injective,?_,?_⟩
  · exact of_decide_eq_true rfl
  · intro s one many
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp one
    have bad := extra_size n {i} many
    simp at bad

private theorem no_empty (n : ℕ) : ∅∉singles n++more n := by
  intro mem
  rcases List.mem_append.mp mem with one|many
  · obtain ⟨_,eq⟩ := List.mem_ofFn.mp one
    exact Finset.singleton_ne_empty _ eq
  · have bad := extra_size _ _ many
    simp at bad

private theorem template_keys (want : Bits n) :
    (template want).map Prod.fst=∅::(singles n++more n) := by
  simp [template,singles,more,extra,List.map_ofFn,Function.comp_def]

private theorem template_distinct (want : Bits n) : ((template want).map Prod.fst).Nodup := by
  rw [template_keys,List.nodup_cons]
  exact ⟨no_empty n,expected_nodup n⟩

private theorem polarity_ne (b : Bool) : ClauseWalsh.polarity b≠0 := by cases b <;> decide

private theorem template_nonzero (want : Bits n) (t : Term (n+3)) (mem : t∈template want) : t.2≠0 := by
  have z : targetWeight want≠0 := mul_ne_zero (by decide) (polarity_ne _)
  rcases List.mem_cons.mp mem with rfl|mem
  · simp; positivity
  rcases List.mem_append.mp mem with single|more'
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp single
    change singleWeight want i≠0
    by_cases hit : i=target n
    · simpa only [singleWeight,if_pos hit] using z
    · simpa only [singleWeight,if_neg hit] using mul_ne_zero (by decide : (4:ℤ)≠0) (polarity_ne _)
  · simp only [extra,List.mem_cons,List.not_mem_nil,or_false] at more'
    rcases more' with rfl|rfl|rfl <;> simp [z]

private theorem lookup {ts : Terms d} (nd : (ts.map Prod.fst).Nodup) (t : Term d) (h : t∈ts) :
    coeff ts t.1=t.2 := by
  induction ts with
  | nil => contradiction
  | cons p ts ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with rfl|mem
    · simp [coeff,ClauseEnergyPolynomial.coeff,coeff_absent _ _ fresh]
    · have ne : p.1≠t.1 := fun eq=>fresh (eq ▸ List.mem_map_of_mem (f:=Prod.fst) mem)
      change (if p.1=t.1 then p.2 else 0)+coeff ts t.1=t.2
      rw [if_neg ne,zero_add,ih tail mem]

private theorem template_entry (want : Bits n) (s : Finset (Fin (n+3))) (c : ℤ) :
    (s,c)∈template want ↔ coeff (template want) s=c ∧ c≠0 := by
  constructor
  · intro h
    exact ⟨lookup (template_distinct want) _ h,template_nonzero _ _ h⟩
  · rintro ⟨eq,nz⟩
    have found : s∈(template want).map Prod.fst := by
      by_contra missing
      exact nz (eq.symm.trans (coeff_absent _ _ missing))
    obtain ⟨⟨u,v⟩,mem,rfl⟩ := List.mem_map.mp found
    obtain rfl : v=c := (lookup (template_distinct want) _ mem).symm.trans eq
    exact mem

theorem table_perm (want : Bits n) : (table (formula want)).Perm (template want) := by
  apply (List.perm_ext_iff_of_nodup
    (List.Nodup.of_map _ (ClauseWalsh.distinct_supports _)) (List.Nodup.of_map _ (template_distinct want))).mpr
  rintro ⟨s,c⟩
  rw [template_entry,ClauseWalsh.table_mem,← template_coeff,ClauseWalsh.table,ClauseWalsh.coeff,ClauseEnergyPolynomial.collect_coeff]

private theorem moving_template (want : Bits n) :
    supports (moving (template want))=singles n++more n := by
  let rest : Terms (n+3) := List.ofFn (fun i=>({i},singleWeight want i))++extra n (targetWeight want)
  have keys : rest.map Prod.fst=singles n++more n := by
    simpa only [template,List.map_cons,List.cons.injEq,true_and] using template_keys want
  have all : ∀ t∈rest,(t.1 != ∅)=true := by
    intro t ht
    apply bne_iff_ne.mpr
    intro eq
    have mem : t.1∈rest.map Prod.fst := List.mem_map_of_mem (f:=Prod.fst) ht
    rw [eq,keys] at mem
    exact no_empty n mem
  change (List.filter _ ((∅,_)::rest)).map Prod.fst=_
  simp only [List.filter_cons,ne_eq,beq_self_eq_true,Bool.not_true,ite_false,Bool.false_eq_true]
  rw [List.filter_eq_self.mpr all]
  simpa using keys

theorem rows_perm (want : Bits n) : (rowList want).Perm (singles n++more n) := by
  rw [← moving_template want]
  exact ((table_perm want).filter (fun t=>t.1 != ∅)).map Prod.fst

theorem rows_length (want : Bits n) : (rowList want).length=n+6 := by
  rw [(rows_perm want).length_eq]
  simp [singles,more,Nat.add_assoc]

theorem singleton_mem (want : Bits n) (i : Fin (n+3)) : {i}∈rowList want :=
  (rows_perm want).mem_iff.mpr (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem member_iff (want : Bits n) (s : Finset (Fin (n+3))) :
    s∈rowList want ↔ (∃ i,s={i}) ∨ s=secondPair n ∨ s=firstPair n ∨ s=triple n := by
  rw [(rows_perm want).mem_iff]
  simp only [singles,more,List.mem_append,List.mem_ofFn,List.mem_cons,List.not_mem_nil,or_false]
  exact or_congr_left (exists_congr fun _=>eq_comm)

theorem singleton_outcomes_injective (want : Bits n) (x y : Bits n)
    (eq : ∀ s∈rowList want,ClauseWalsh.parity s x=ClauseWalsh.parity s y) : x=y := by
  funext i
  simpa only [ClauseWalsh.parity_singleton] using eq {i} (singleton_mem want i)

/-- A public report on the nonconstant supports extends to a physical spin
word exactly when its two pair bits and one triple bit agree with the
reported singles. Values outside the actual row list are immaterial. -/
theorem compatible (want : Bits n) (z : Finset (Fin (n+3))→Bool) :
    (∃ x : Bits n,∀ s∈rowList want,ClauseWalsh.parity s x=z s) ↔
      z (secondPair n)=(z {second n}).xor (z {target n}) ∧
      z (firstPair n)=(z {first n}).xor (z {target n}) ∧
      z (triple n)=(z {first n}).xor ((z {second n}).xor (z {target n})) := by
  constructor
  · rintro ⟨x,h⟩
    have single (i : Fin (n+3)) : x i=z {i} := by simpa using h {i} (singleton_mem want i)
    have a := h (secondPair n) ((member_iff ..).mpr (Or.inr (Or.inl rfl)))
    have b := h (firstPair n) ((member_iff ..).mpr (Or.inr (Or.inr (Or.inl rfl))))
    have t := h (triple n) ((member_iff ..).mpr (Or.inr (Or.inr (Or.inr rfl))))
    simp only [secondPair_parity,firstPair_parity,triple_parity,single] at a b t
    exact ⟨a.symm,b.symm,t.symm⟩
  · rintro ⟨a,b,t⟩
    refine ⟨fun i=>z {i},?_⟩
    intro s mem
    rcases (member_iff ..).mp mem with ⟨i,rfl⟩|rfl|rfl|rfl
    · simp
    · simpa only [secondPair_parity] using a.symm
    · simpa only [firstPair_parity] using b.symm
    · simpa only [triple_parity] using t.symm

/-- The checked public row-reduction algorithm actually emits three
syndrome checks, irrespective of the number or signs of the unit clauses. -/
theorem compiled_rank (want : Bits n) :
    (ParityBasis.compile (rowList want)).rank=n+3 ∧
      (ParityBasis.compile (rowList want)).checks=3 := by
  have rank := ParityBasis.rank_eq_of_singletons _ (singleton_mem want)
  refine ⟨rank,?_⟩
  rw [ParityBasis.checks_eq,rank,rows_length]
  omega

end PhysicalPnp.ClauseWalshToffoli
