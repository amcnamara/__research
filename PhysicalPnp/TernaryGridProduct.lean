import PhysicalPnp.TernaryGridPolynomial

/-! Multiply the actual affine coordinates after ternary elimination. The
accumulator stores only monomials with a nonzero coefficient and reduces
powers by x³=x. A final coefficient test decides grid nonvanishing exactly. -/
namespace PhysicalPnp.TernaryGridPolynomial

structure Factor (d : ℕ) where
  bias : Scalar
  terms : List (Fin d × Scalar)
  deriving DecidableEq

def Factor.eval (f : Factor d) (x : Point d) :=
  f.bias+(f.terms.map (fun term => term.2*x term.1)).sum

def bump (p : Fin 3) : Fin 3 := if p=1 then 2 else 1

private theorem raised_power : ∀(p : Fin 3) (v : Scalar), v^(bump p).val=v*v^p.val := by
  decide +kernel

def raiseKey (e : Key d) (i : Fin d) : Key d :=
  Vector.ofFn fun j => if j=i then bump (e.get j) else e.get j

theorem raised_value (e : Key d) (i : Fin d) (x : Point d) :
    monomial (raiseKey e i) x = x i*monomial e x := by
  let rest := (Finset.univ : Finset (Fin d)) \ {i}
  have same : (∏ j∈rest, (x j)^((raiseKey e i).get j).val) =
      ∏ j∈rest,(x j)^(e.get j).val := by
    apply Finset.prod_congr rfl
    intro j hj
    have ne : j≠i := by simpa [rest] using hj
    simp [raiseKey,Vector.get,ne]
  have head : (raiseKey e i).get i = bump (e.get i) := by simp [raiseKey,Vector.get]
  unfold monomial
  rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i) (fun j => (x j)^((raiseKey e i).get j).val),
      Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i) (fun j => (x j)^(e.get j).val),
      head,raised_power,same,mul_assoc]

def put (e : Key d) (c : Scalar) : Table d → Table d
  | [] => if c=0 then [] else [(e,c)]
  | (k,b)::tail =>
    if c=0 then (k,b)::tail else if k=e then
      if b+c=0 then tail else (k,b+c)::tail
    else (k,b)::put e c tail

theorem put_sum (e : Key d) (c : Scalar) (t : Table d) (h : Key d → Scalar) :
    sumWith h (put e c t)=c*h e+sumWith h t := by
  induction t with
  | nil => by_cases z : c=0 <;> simp [put,sumWith,z]
  | cons term tail ih =>
    obtain ⟨k,b⟩:=term
    by_cases z : c=0
    · simp [put,z]
    by_cases equal : k=e
    · subst k
      by_cases cancel : b+c=0
      · simp [put,z,cancel,sumWith]; linear_combination -(h e)*cancel
      · simp [put,z,cancel,sumWith]; ring
    · simp [put,z,equal,sumWith,ih]; ring

private def distribute (e : Key d) (c : Scalar) (terms : List (Fin d × Scalar)) (start : Table d) :=
  terms.foldl (fun table term => put (raiseKey e term.1) (c*term.2) table) start

private theorem distribute_value (e : Key d) (c : Scalar) (x : Point d)
    (terms : List (Fin d × Scalar)) (start : Table d) :
    value (distribute e c terms start) x =
      c*monomial e x*(terms.map (fun term => term.2*x term.1)).sum+value start x := by
  induction terms generalizing start with
  | nil => simp [distribute]
  | cons term tail ih =>
    obtain ⟨i,b⟩:=term
    change value (distribute e c tail (put (raiseKey e i) (c*b) start)) x=_
    rw [ih]
    simp only [value,put_sum,raised_value,List.map_cons,List.sum_cons]
    ring

def expand (f : Factor d) (t : Table d) (start : Table d) := t.foldl (fun acc term =>
  distribute term.1 term.2 f.terms (put term.1 (term.2*f.bias) acc)) start

theorem expand_value (f : Factor d) (t start : Table d) (x : Point d) :
    value (expand f t start) x=f.eval x*value t x+value start x := by
  induction t generalizing start with
  | nil => simp [expand,value,sumWith]
  | cons term tail ih =>
    obtain ⟨e,c⟩:=term
    change value (expand f tail (distribute e c f.terms (put e (c*f.bias) start))) x=_
    rw [ih,distribute_value]
    simp only [Factor.eval,value,put_sum,sumWith]
    ring

def unitKey (d : ℕ) : Key d := Vector.replicate d 0

def contract (forms : List (Factor d)) :=
  forms.foldl (fun t f => expand f t []) [(unitKey d,1)]

theorem contract_value (forms : List (Factor d)) (x : Point d) :
    value (contract forms) x=(forms.map (fun f => f.eval x)).prod := by
  have fold (start : Table d) : value (forms.foldl (fun t f => expand f t []) start) x =
      (forms.map (fun f => f.eval x)).prod*value start x := by
    induction forms generalizing start with
    | nil => simp
    | cons f tail ih =>
      rw [List.foldl_cons,ih,expand_value]
      simp [value,sumWith]; ring
  have one : monomial (unitKey d) x=1 := by simp [monomial,unitKey,Vector.get]
  simpa [contract,value,sumWith,one] using fold [(unitKey d,1)]

theorem decides (forms : List (Factor d)) : present (contract forms)=true ↔
    ∃ x : Point d, ∀f∈forms, f.eval x≠0 := by
  rw [present_iff]
  have nonzero (l : List (Factor d)) (x : Point d) :
      (l.map (fun f=>f.eval x)).prod≠0 ↔ ∀ f∈l, f.eval x≠0 := by
    induction l with
    | nil => simp
    | cons f tail ih => simp [ih]
  simp only [contract_value,nonzero]


end PhysicalPnp.TernaryGridPolynomial
