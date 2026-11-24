import PhysicalPnp.ClauseCubicGaugeCoefficients

/-! Convert signed Walsh records after changing the Boolean coordinates to
ordinary monomials. Each support of size at most three expands to at most eight
records before equal supports are collected. Zero Walsh inputs are skipped. -/

namespace PhysicalPnp.ClauseCubicGauge

open CubicEncoding (sign)
open ClauseWalsh (Terms character)
open ClauseEnergyPolynomial (bit mono)
open private keys live timesBit eval_times eval_append from_coeff from PhysicalPnp.ClauseEnergyPolynomial

private def expandSites (w : ℤ) : List (Fin n) → Terms n
  | [] => [(∅,w)]
  | i::is => let tail := expandSites w is
             tail ++ timesBit i (-2) tail

private theorem expandSites_eval (w : ℤ) (ls : List (Fin n)) (x : Bits n) :
    ClauseEnergyPolynomial.evaluate x (expandSites w ls)=w*(ls.map (fun i=>sign (x i))).prod := by
  induction ls with
  | nil => simp [expandSites,ClauseEnergyPolynomial.evaluate,mono]
  | cons i ls ih =>
    rw [expandSites,eval_append,eval_times,ih]
    cases h : x i <;> simp [h,sign,bit]
    ring

private theorem expandSites_size (w : ℤ) (ls : List (Fin n)) :
    (expandSites w ls).length=2^ls.length := by
  induction ls with
  | nil=>rfl
  | cons i ls ih=>simp [expandSites,timesBit,ih,pow_succ,Nat.mul_two]

private theorem expandSites_names (w : ℤ) (ls : List (Fin n)) (t : ClauseWalsh.Term n)
    (m : t∈expandSites w ls) : t.1⊆ls.toFinset := by
  induction ls generalizing t with
  | nil=>simp [expandSites] at m; simp [m]
  | cons i ls ih=>
    rcases List.mem_append.mp m with old|more
    · exact (ih t old).trans (by simp)
    · obtain ⟨u,mem,rfl⟩ := List.mem_map.mp more
      simpa only [List.toFinset_cons] using Finset.insert_subset_insert i (ih u mem)

theorem character_switch (s : Support n) (g x : Bits n) :
    character s (switch g x)=character s g*character s x := by
  simp [ClauseWalsh.character_product,switch,CubicEncoding.sign_xor,Finset.prod_mul_distrib]

def expandTerm (g : Bits n) (t : ClauseWalsh.Term n) : Terms n :=
  if t.2=0 then [] else expandSites (t.2*character t.1 g) (t.1.sort (·≤·))

theorem expandTerm_eval (g x : Bits n) (t : ClauseWalsh.Term n) :
    ClauseEnergyPolynomial.evaluate x (expandTerm g t)=t.2*character t.1 (switch g x) := by
  unfold expandTerm
  by_cases zero : t.2=0
  · simp [zero,ClauseEnergyPolynomial.evaluate]
  rw [if_neg zero,expandSites_eval,character_switch,mul_assoc]
  congr 1
  congr 1
  rw [ClauseWalsh.character_product]
  simpa only [Finset.sort_toFinset] using
    (List.prod_toFinset (fun i=>sign (x i)) (Finset.sort_nodup (·≤·) t.1)).symm

theorem expandTerm_bound (g : Bits n) (t : ClauseWalsh.Term n) (small : t.1.card≤3) :
    (expandTerm g t).length≤8 := by
  unfold expandTerm
  split
  · simp
  · rw [expandSites_size,Finset.length_sort]
    exact Nat.pow_le_pow_right (by decide) small

def monomials (ts : Terms n) (g : Bits n) : Terms n :=
  ClauseEnergyPolynomial.collect (ts.flatMap (expandTerm g))

theorem monomials_eval (ts : Terms n) (g x : Bits n) :
    ClauseEnergyPolynomial.evaluate x (monomials ts g)=ClauseWalsh.evaluate (switch g x) ts := by
  rw [monomials,from_coeff _ _ (ClauseEnergyPolynomial.collect_coeff _) x]
  induction ts with
  | nil=>rfl
  | cons t ts ih=>rw [List.flatMap_cons,eval_append,expandTerm_eval,ClauseWalsh.evaluate_cons,ih]

theorem monomials_distinct (ts : Terms n) (g : Bits n) :
    ((monomials ts g).map Prod.fst).Nodup := by
  simp only [monomials,ClauseEnergyPolynomial.collect,List.map_map]
  change ((live (ts.flatMap (expandTerm g))).map id).Nodup
  rw [List.map_id]
  exact (List.nodup_dedup ((ts.flatMap (expandTerm g)).map Prod.fst)).filter _

theorem monomials_cubic (ts : Terms n) (g : Bits n) (small : Cubic ts) : Cubic (monomials ts g) := by
  intro r hr
  obtain ⟨s,inside,rfl⟩ := List.mem_map.mp hr
  have raw := List.mem_dedup.mp (List.mem_filter.mp inside).1
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp raw
  obtain ⟨t,ht,member⟩ := List.mem_flatMap.mp hu
  unfold expandTerm at member
  split at member
  · contradiction
  · have sub := expandSites_names _ _ u member
    rw [Finset.sort_toFinset] at sub
    exact (Finset.card_le_card sub).trans (small _ ht)

theorem expanded_count (ts : Terms n) (g : Bits n) (small : Cubic ts) :
    (ts.flatMap (expandTerm g)).length≤8*ts.length := by
  induction ts with
  | nil=>simp
  | cons t ts ih=>
    have first := expandTerm_bound g t (small t (.head _))
    have rest := ih (fun r hr=>small r (.tail _ hr))
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

end PhysicalPnp.ClauseCubicGauge
