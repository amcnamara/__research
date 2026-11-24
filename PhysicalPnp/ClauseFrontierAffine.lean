import PhysicalPnp.ClauseLocalAffineWork
import PhysicalPnp.ClauseLocalBlocks

/-! Construct an affine parametrization from the necessary equations of the
actual local clause tables. A Gaussian probe on each coordinate either finds
a new independent direction or proves that the coordinate is already fixed.
Every original clause is evaluated after substitution, regardless of width. -/
namespace PhysicalPnp.ClauseFrontierAffine

open ClauseLocalAffine
open LocalReferenceSpin (Formula)

abbrev Data (n : ℕ) := Vector Bool n
abbrev Scope (n : ℕ) := Finset (Fin n)

def plus (x y : Data n) : Data n := Vector.ofFn (fun i=>x.get i ^^ y.get i)
def zero (n : ℕ) : Data n := Vector.replicate n false

@[simp] theorem plus_get (x y : Data n) (i : Fin n) : (plus x y).get i = (x.get i ^^ y.get i) := by
  simp [plus,Vector.get]
@[simp] theorem zero_get (i : Fin n) : (zero n).get i=false := by simp [zero,Vector.get]

private theorem ext {x y : Data n} (h : ∀i,x.get i=y.get i) : x=y :=
  Vector.ext (fun i hi=>h ⟨i,hi⟩)

@[simp] theorem plus_twice (u x : Data n) : plus u (plus u x)=x := by
  apply ext; intro i; simp

theorem parity_plus (s : Scope n) (x y : Data n) :
    ClauseWalsh.parity s (plus x y).get = (ClauseWalsh.parity s x.get ^^ ClauseWalsh.parity s y.get) := by
  apply ParityCutRank.bit.injective
  simp only [ParityBasis.bit_parity,plus_get,ParityCutRank.bit_add,Finset.sum_add_distrib]

def Kernel (rows : List (Scope n)) (x : Data n) := ∀s∈rows,ClauseWalsh.parity s x.get=false

private theorem zero_kernel (rows : List (Scope n)) : Kernel rows (zero n) := by
  intro s _; simp [ClauseWalsh.parity]

private theorem kernel_plus (rows : List (Scope n)) (x y : Data n)
    (hx : Kernel rows x) (hy : Kernel rows y) : Kernel rows (plus x y) := by
  intro s hs; simp [parity_plus,hx s hs,hy s hs]

theorem pin_zero (i : Fin n) (rows : List (Scope n)) (x : Data n) :
    Kernel ({i}::rows) x ↔ x.get i=false ∧ Kernel rows x := by simp [Kernel]

def probeRows (rows : List (Scope n)) (i : Fin n) : List (Equation n) :=
  ({i},true)::rows.map (fun s=>(s,false))

private theorem probe_spec (rows : List (Scope n)) (i : Fin n) (x : Data n) :
    Satisfies (probeRows rows i) x.get ↔ x.get i=true ∧ Kernel rows x := by
  simp [Satisfies,probeRows,holds,Kernel]

/-- The Gaussian routine returns a materialized assignment. -/
def gaussian (es : List (Equation n)) := (ClauseLocalAffineWork.candidateReport es).value

theorem gaussian_sound {es : List (Equation n)} {u : Data n} (h : gaussian es=some u) :
    Satisfies es u.get := by
  apply candidate_sound
  rw [←ClauseLocalAffineWork.candidate_value]
  rw [show (ClauseLocalAffineWork.candidateReport es).value=some u from h]; rfl

theorem gaussian_complete {es : List (Equation n)} {x : Bits n} (h : Satisfies es x) :
    ∃u,gaussian es=some u := by
  obtain ⟨y,hy⟩ := candidate_complete es x h
  rw [←ClauseLocalAffineWork.candidate_value] at hy
  change (gaussian es).map Vector.get=some y at hy
  cases eq : gaussian es with
  | some u => exact ⟨u,rfl⟩
  | none => simp [eq] at hy

/-- Subsequent directions vanish at the currently inspected coordinate. -/
def directions (rows : List (Scope n)) : List (Fin n) → List (Data n)
  | [] => []
  | i::todo =>
    let next := directions ({i}::rows) todo
    match gaussian (probeRows rows i) with
    | none => next
    | some g => g::next

/-- Materialize each parameter assignment once. XOR acts on packed input
coordinates and preserves the original variable numbering. -/
def span : List (Data n) → List (Data n)
  | [] => [zero n]
  | g::gs =>
    let tail := span gs
    tail ++ tail.map (plus g)

@[simp] theorem span_length (gs : List (Data n)) : (span gs).length=2^gs.length := by
  induction gs with
  | nil => simp [span]
  | cons g gs ih => simp [span,ih,pow_succ]; omega

theorem directions_length (rows : List (Scope n)) (todo : List (Fin n)) :
    (directions rows todo).length≤todo.length := by
  induction todo generalizing rows with
  | nil => simp [directions]
  | cons i todo ih =>
    have h := ih ({i}::rows)
    unfold directions; split <;> simp only [List.length_cons] <;> omega

private theorem probe_miss (rows : List (Scope n)) (i : Fin n)
    (miss : gaussian (probeRows rows i)=none) (x : Data n) (h : Kernel rows x) : x.get i=false := by
  cases e : x.get i with
  | false => rfl
  | true =>
    obtain ⟨u,hu⟩ := gaussian_complete ((probe_spec rows i x).mpr ⟨e,h⟩)
    rw [miss] at hu; contradiction

/-- The generator list gives the whole homogeneous solution space, injectively,
when the coordinates outside the scan are already fixed to zero. -/
theorem basis (rows : List (Scope n)) (todo : List (Fin n))
    (pinned : ∀x,Kernel rows x→∀i,i∉todo→x.get i=false) :
    let xs := span (directions rows todo)
    xs.Nodup ∧ ∀x,x∈xs ↔ Kernel rows x := by
  induction todo generalizing rows with
  | nil =>
    simp only [directions,span,List.nodup_cons,List.not_mem_nil,not_false_eq_true,List.nodup_nil,
      and_self,true_and,List.mem_singleton]
    intro x
    constructor
    · rintro rfl; exact zero_kernel _
    · intro h; apply ext; intro j; simpa using pinned x h j (by simp)
  | cons i todo ih =>
    let next := span (directions ({i}::rows) todo)
    have nextProp := ih ({i}::rows) (by
      intro x hx j hj
      obtain ⟨base,rest⟩ := (pin_zero ..).mp hx
      by_cases same : j=i
      · simpa [same] using base
      · exact pinned x rest j (by simp [same,hj]))
    obtain ⟨nodup,mem⟩ := nextProp
    change next.Nodup at nodup
    change ∀x,x∈next ↔ Kernel ({i}::rows) x at mem
    have iffNext (x : Data n) : x∈next ↔ x.get i=false ∧ Kernel rows x :=
      (mem x).trans (pin_zero ..)
    cases e : gaussian (probeRows rows i) with
    | none =>
      simp only [directions,e]
      refine ⟨nodup,fun x=>?_⟩
      exact ⟨fun hx=>((iffNext x).mp hx).2,fun hx=>(iffNext x).mpr ⟨probe_miss rows i e x hx,hx⟩⟩
    | some g =>
      obtain ⟨one,kg⟩ := (probe_spec rows i g).mp (gaussian_sound e)
      simp only [directions,e,span]
      change (next ++ next.map (plus g)).Nodup ∧ _
      constructor
      · apply List.nodup_append.mpr
        refine ⟨nodup,nodup.map (fun x y h=>?_j),?_⟩
        case _j => simpa using congrArg (plus g) h
        intro x hx hx'
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx'
        have zeroX := ((iffNext _).mp hx).1
        have zeroY := ((iffNext _).mp hy).1
        simp [one,zeroY] at zeroX
      · intro x
        change x∈next ++ next.map (plus g) ↔ _
        rw [List.mem_append,List.mem_map]
        constructor
        · rintro (plain|⟨y,hy,rfl⟩)
          · exact ((iffNext _).mp plain).2
          · exact kernel_plus _ _ _ kg ((iffNext _).mp hy).2
        · intro hx
          cases value : x.get i with
          | false => exact Or.inl ((iffNext _).mpr ⟨value,hx⟩)
          | true =>
            exact Or.inr ⟨plus g x,(iffNext _).mpr ⟨by simp [one,value],kernel_plus _ _ _ kg hx⟩,
              plus_twice ..⟩

end PhysicalPnp.ClauseFrontierAffine
