import PhysicalPnp.TernaryGridProduct

/-! Once the reduced table has been constructed, no assignment census is
required for witness extraction. Substituting one of the three possible
field values never increases table length. -/
namespace PhysicalPnp.TernaryGridPolynomial

def resetKey (e : Key d) (i : Fin d) : Key d :=
  Vector.ofFn fun j=>if j=i then 0 else e.get j

theorem substituted_monomial (e : Key d) (i : Fin d) (v : Scalar) (x : Point d) :
    v^(e.get i).val*monomial (resetKey e i) x = monomial e (Function.update x i v) := by
  let rest := (Finset.univ : Finset (Fin d)) \ {i}
  have same : (∏ j∈rest,(x j)^((resetKey e i).get j).val) =
      ∏ j∈rest,(Function.update x i v j)^(e.get j).val := by
    apply Finset.prod_congr rfl
    intro j hj
    have ne : j≠i := by simpa [rest] using hj
    simp [resetKey,Vector.get,ne,Function.update_of_ne ne]
  unfold monomial
  rw [Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i) (fun j => (x j)^((resetKey e i).get j).val),
    Finset.prod_eq_mul_prod_diff_singleton (Finset.mem_univ i) (fun j => (Function.update x i v j)^(e.get j).val),same]
  simp [resetKey,Vector.get,rest]

theorem put_length (e : Key d) (c : Scalar) (t : Table d) : (put e c t).length ≤ t.length+1 := by
  induction t with
  | nil => unfold put; split <;> simp
  | cons term tail ih =>
    obtain ⟨k,b⟩:=term
    simp only [put,List.length_cons]
    split
    · simp
    split
    · split
      · omega
      · exact Nat.le_succ _
    · simpa using ih

def substitute (t : Table d) (i : Fin d) (v : Scalar) := t.foldl (fun acc term =>
  put (resetKey term.1 i) (term.2*v^(term.1.get i).val) acc) []

theorem substituted (t : Table d) (i : Fin d) (v : Scalar) (x : Point d) :
    value (substitute t i v) x=value t (Function.update x i v) := by
  have aux (start : Table d) :
      value (t.foldl (fun acc term=>put (resetKey term.1 i) (term.2*v^(term.1.get i).val) acc) start) x =
      value t (Function.update x i v)+value start x := by
    induction t generalizing start with
    | nil => simp [value,sumWith]
    | cons term tail ih =>
      obtain ⟨e,c⟩:=term
      rw [List.foldl_cons,ih]
      simp only [value,put_sum,sumWith,mul_assoc,substituted_monomial]
      ring
  simpa [substitute,value,sumWith] using aux []

theorem substitute_length (t : Table d) (i : Fin d) (v : Scalar) : (substitute t i v).length ≤ t.length := by
  have aux (start : Table d) :
      (t.foldl (fun acc term=>put (resetKey term.1 i) (term.2*v^(term.1.get i).val) acc) start).length ≤
      t.length+start.length := by
    induction t generalizing start with
    | nil => simp
    | cons term tail ih =>
      rw [List.foldl_cons,List.length_cons]
      exact (ih _).trans (by have h:=put_length (resetKey term.1 i) (term.2*v^(term.1.get i).val) start; omega)
  simpa [substitute] using aux []

def pick (t : Table d) (i : Fin d) : Scalar × Table d :=
  let zero := substitute t i 0
  if present zero then (0,zero) else
    let one := substitute t i 1
    if present one then (1,one) else (2,substitute t i 2)

theorem picked_table (t : Table d) (i : Fin d) : (pick t i).2=substitute t i (pick t i).1 := by
  by_cases z : present (substitute t i 0)=true
  · simp [pick,z]
  · by_cases a : present (substitute t i 1)=true <;> simp [pick,z,a]

theorem picked_live (t : Table d) (i : Fin d) (live : present t=true) : present (pick t i).2=true := by
  obtain ⟨x,hit⟩:= (present_iff t).mp live
  have one : present (substitute t i (x i))=true := by
    apply (present_iff _).mpr
    exact ⟨x,by rw [substituted,Function.update_eq_self];exact hit⟩
  have three : ∀ v : Scalar, v=0 ∨ v=1 ∨ v=2 := by decide
  by_cases z : present (substitute t i 0)=true
  · simp [pick,z]
  by_cases a : present (substitute t i 1)=true
  · simp [pick,z,a]
  rcases three (x i) with h|h|h <;> simp_all [pick]

/-- The returned map restores all parameter choices already made. -/
def route (t : Table d) : List (Fin d) → Table d × (Point d → Point d)
  | [] => (t,id)
  | i::tail =>
    let choice := pick t i
    let later := route choice.2 tail
    (later.1,fun x=>Function.update (later.2 x) i choice.1)

theorem route_value (t : Table d) (axes : List (Fin d)) (x : Point d) :
    value (route t axes).1 x=value t ((route t axes).2 x) := by
  induction axes generalizing t with
  | nil => rfl
  | cons i tail ih =>
    change value (route (pick t i).2 tail).1 x=_
    rw [ih]
    let y := (route (pick t i).2 tail).2 x
    change value (pick t i).2 y = value t (Function.update y i (pick t i).1)
    rw [picked_table,substituted]

theorem route_live (t : Table d) (axes : List (Fin d)) (live : present t=true) :
    present (route t axes).1=true := by
  induction axes generalizing t with
  | nil => exact live
  | cons i tail ih => exact ih _ (picked_live t i live)

theorem chosen_axis (t : Table d) (axes : List (Fin d)) (x y : Point d) (j : Fin d) (mem : j∈axes) :
    (route t axes).2 x j = (route t axes).2 y j := by
  induction axes generalizing t with
  | nil => simp at mem
  | cons i rest ih =>
    simp only [route]
    by_cases equal : j=i
    · subst j; simp
    · simp only [Function.update_of_ne equal]
      exact ih _ ((List.mem_cons.mp mem).resolve_left equal)

def witness (t : Table d) : Point d := (route t (List.finRange d)).2 (fun _=>0)

theorem witness_iff (t : Table d) : value t (witness t)≠0 ↔ present t=true := by
  refine ⟨fun nonzero=>(present_iff t).mpr ⟨_,nonzero⟩,fun live=>?_⟩
  obtain ⟨y,hy⟩ := (present_iff _).mp (route_live t (List.finRange d) live)
  have same : (route t (List.finRange d)).2 y=witness t := by
    funext j; exact chosen_axis t _ _ _ j (List.mem_finRange j)
  rwa [route_value,same] at hy

end PhysicalPnp.TernaryGridPolynomial
