import PhysicalPnp.TernaryOrientation

/-! A graph monomial at full total degree and with exponents at most two
retains its exact coefficient in the executable ternary product table. -/
namespace PhysicalPnp.TernaryOrientation

open TernaryGridPolynomial (Scalar Key Point Table Factor contract value weight monomial)

variable {V E : Type*}

def reduced : ℕ → Fin 3
  | 0 => 0
  | k+1 => TernaryGridPolynomial.bump (reduced k)

private theorem reduced_power (z : Scalar) (k : ℕ) : z^(reduced k).val = z^k := by
  have bump : ∀ p : Fin 3,∀ v : Scalar,v^(TernaryGridPolynomial.bump p).val = v*v^p.val := by decide +kernel
  induction k with
  | zero => rfl
  | succ k ih => rw [reduced,bump,ih,pow_succ']

theorem reduced_le (k : ℕ) : (reduced k).val ≤ k := by
  have bump : ∀ p : Fin 3,(TernaryGridPolynomial.bump p).val≤p.val+1 := by decide
  induction k with
  | zero => rfl
  | succ k ih => exact (bump (reduced k)).trans (by omega)

private theorem reduced_small (k : ℕ) (h : k≤2) : (reduced k).val=k := by interval_cases k <;> rfl

def key (index : V ≃ Fin n) (exps : V →₀ ℕ) : Key n := Vector.ofFn fun i => reduced (exps (index.symm i))

def edgeFactor (i j : Fin n) : Factor n := ⟨0,[(i,1),(j,-1)]⟩

def table (index : V ≃ Fin n) (edges : Fin m ≃ E) (G : Graph V E) : Table n :=
  contract (List.ofFn fun i => edgeFactor (index (G.src (edges i))) (index (G.dst (edges i))))

variable [Fintype E]

theorem table_value (index : V ≃ Fin n) (edges : Fin m ≃ E) (G : Graph V E) (x : Point n) :
    value (table index edges G) x=MvPolynomial.eval (x ∘ index) (polynomial Scalar G) := by
  simp only [table,TernaryGridPolynomial.contract_value,List.map_ofFn,List.prod_ofFn,polynomial,map_prod,
    map_sub,MvPolynomial.eval_X]
  apply Fintype.prod_equiv edges
  intro i
  simp [Factor.eval,edgeFactor,Function.comp_def,sub_eq_add_neg]

variable [DecidableEq E] [Fintype V] [DecidableEq V]

private theorem unchanged (index : V ≃ Fin n) (G : Graph V E) (small : ∀ v,outdegree G v ≤ 2)
    (S : Finset E) : key index (outdegree G)=key index (exponent G S) ↔ exponent G S=outdegree G := by
  constructor
  · intro h
    have axis (v : V) : outdegree G v=(reduced (exponent G S v)).val := by
      have q := congrArg (fun e : Key n => (e.get (index v)).val) h
      simpa [key,Vector.get,reduced_small _ (small _)] using q
    have le (v : V) : outdegree G v ≤ exponent G S v := (axis v).trans_le (reduced_le _)
    have total : ∑ v,outdegree G v = ∑ v,exponent G S v := by
      rw [exponent_size,outdegree,census_size,Finset.card_univ]
    exact Finsupp.ext fun v => ((Finset.sum_eq_sum_iff_of_le (fun i _ => le i)).mp total v (Finset.mem_univ _)).symm
  · intro eq; rw [eq]

omit [DecidableEq V] in
private theorem table_expansion (index : V ≃ Fin n) (edges : Fin m ≃ E) (G : Graph V E) (x : Point n) :
    value (table index edges G) x=∑ S : Finset E,(-1:Scalar)^S.card*monomial (key index (exponent G S)) x := by
  rw [table_value,expansion,map_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  congr 1
  apply Fintype.prod_equiv index
  intro j
  simp [monomial,key,Vector.get,reduced_power]

/-- This equality includes all collisions and cancellations performed by
ternary reduction after each multiplication. -/
theorem reduced_coefficient (index : V ≃ Fin n) (edges : Fin m ≃ E) (G : Graph V E)
    (small : ∀ v,outdegree G v≤2) : TernaryGridPolynomial.coeff (table index edges G) (key index (outdegree G)) =
      MvPolynomial.coeff (outdegree G) (polynomial Scalar G) := by
  let k := key index (outdegree G)
  rw [←TernaryGridPolynomial.recover,coefficient]
  simp_rw [table_expansion,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  change (∑ x,weight k x*((-1:Scalar)^S.card*monomial (key index (exponent G S)) x)) = _
  simp_rw [mul_left_comm (weight k _)]
  rw [←Finset.mul_sum,TernaryGridPolynomial.orthogonal]
  simp [k,unchanged index G small,exponent_eq,mul_ite]

def Proper (G : Graph V E) (x : V → Scalar) := ∀ e,x (G.src e)≠x (G.dst e)

theorem colorable_of_coefficient (G : Graph V E)
    (small : ∀ v,outdegree G v≤2) (nonzero : MvPolynomial.coeff (outdegree G) (polynomial Scalar G)≠0) :
    ∃x : V → Scalar,Proper G x := by
  classical
  let index := Fintype.equivFin V
  let ids := (Fintype.equivFin E).symm
  rw [←reduced_coefficient index ids G small,←TernaryGridPolynomial.recover] at nonzero
  by_contra! no
  apply nonzero
  apply Finset.sum_eq_zero
  intro x _
  have fail := no (x ∘ index)
  simp only [Proper,not_forall,not_not] at fail
  obtain ⟨e,he⟩ := fail
  rw [table_value,polynomial,map_prod]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ e) (by simpa using sub_eq_zero.mpr he))

end PhysicalPnp.TernaryOrientation
