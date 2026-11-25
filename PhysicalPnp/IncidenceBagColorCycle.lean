import PhysicalPnp.IncidenceBagColor

/-! On an odd cycle, two copies of a boundary described by sparse pairwise
exclusions accept every proper request and reject the full request. Any CNF
on demand bits alone expressing that join needs a clause spanning the cycle. -/
namespace PhysicalPnp.IncidenceBag.Color.Cycle

open Std.Sat

def size (k : ℕ) := 2*k+3

def next (i : Fin (size k)) : Fin (size k) :=
  if h:i.val+1<size k then ⟨i.val+1,h⟩ else ⟨0,by simp [size]⟩

def edges (k : ℕ) : Edges (size k) := (List.finRange (size k)).map fun i => (i,next i)

private theorem present (i : Fin (size k)) : (i,next i)∈edges k :=
  List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩

private theorem sum_one (p q : Fin 2) (ne : p≠q) : p.val+q.val=1 := by
  have := p.isLt
  have := q.isLt
  have diff : p.val≠q.val := fun e => ne (Fin.ext e)
  omega

theorem full_impossible (k : ℕ) : ¬ Colorable (edges k) 2 (fun _ => true) := by
  rintro ⟨color,valid⟩
  let c (i : Fin (size k)) := color i rfl
  let origin : Fin (size k) := ⟨0,by simp [size]⟩
  have step (i : Fin (size k)) : (c i).val+(c (next i)).val=1 :=
    sum_one _ _ (valid (i,next i) (present i) rfl rfl)
  have zeroBound := (c origin).isLt
  have walk (j : ℕ) (inside : j<size k) : (c ⟨j,inside⟩).val =
      if j%2=0 then (c origin).val else 1-(c origin).val := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have old := ih (by omega)
      have moving : next (⟨j,by omega⟩ : Fin (size k))=⟨j+1,inside⟩ := dif_pos inside
      have pulse:=step (⟨j,by omega⟩ : Fin (size k))
      rw [moving] at pulse
      split_ifs at old ⊢ <;> omega
  let last : Fin (size k) := ⟨2*k+2,by simp [size]⟩
  have wraps : next last=origin := by simp [next,last,origin,size]
  have endPulse:=step last
  rw [wraps] at endPulse
  have endValue : (c last).val=(c origin).val := by
    simpa [last] using walk (2*k+2) (by simp [size])
  omega

/-- Split the parity coloring at one missing vertex, including either end
of the row-major numbering. -/
theorem with_hole {k : ℕ} (f : Bits (size k)) (hole : Fin (size k)) (off : f hole=false) :
    Colorable (edges k) 2 f := by
  let paint (i : Fin (size k)) : Fin 2 :=
    ⟨(i.val+(if i.val<hole.val then 1 else 0))%2,Nat.mod_lt _ (by decide)⟩
  refine ⟨fun i _ => paint i,?_⟩
  intro e mem hi hj eq
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem
  change f i=true at hi
  change f (next i)=true at hj
  have apart {j : Fin (size k)} (on : f j=true) : j.val≠hole.val := fun e => by
    rw [Fin.ext e,off] at on; contradiction
  have leftOff:=apart hi
  have rightOff:=apart hj
  have leftBound:=i.isLt
  have holeBound:=hole.isLt
  have same := congrArg Fin.val eq
  change (paint i).val=(paint (next i)).val at same
  by_cases go : i.val+1<size k
  · simp only [paint,next,dif_pos go] at same rightOff
    split_ifs at same <;> omega
  · simp only [paint,next,dif_neg go] at same rightOff
    unfold size at go leftBound holeBound
    split_ifs at same <;> omega

theorem join_request (k : ℕ) (f : Bits (size k)) :
    (nilBits,f)∈(layers (edges k) 2).table ↔ ∃ i,f i=false := by
  rw [colorable_iff]
  constructor
  · intro ok
    by_contra! allOn
    have full : f=fun _ => true := funext fun i => Bool.eq_true_of_not_eq_false (allOn i)
    exact full_impossible k (full ▸ ok)
  · rintro ⟨i,off⟩
    exact with_hole f i off

def clause (n : ℕ) : CNF.Clause (Fin n) := (List.finRange n).map fun i => (i,false)

theorem one_clause (k : ℕ) (f : Bits (size k)) :
    CNF.eval f [clause (size k)]=true ↔
      (nilBits,f)∈(layers (edges k) 2).table := by
  rw [join_request]
  simp [clause,CNF.Clause.eval,List.any_eq_true]

theorem clause_length (n : ℕ) : (clause n).length=n := by simp [clause]

def missing (i : Fin n) : Bits n := fun j => decide (j≠i)

/-- A demand-only CNF can represent the answer, but at least one of its
clauses has to inspect every vertex, even if it uses signed literals. -/
theorem clause_width (k : ℕ) (F : CNF (Fin (size k)))
    (correct : ∀ f, F.eval f=true ↔ (nilBits,f)∈(layers (edges k) 2).table) :
    ∃ clause∈F, (∀ i : Fin (size k),(i,false)∈clause) ∧ size k≤clause.length := by
  have no : F.eval (fun _ => true) ≠ true := fun yes =>
    full_impossible k ((colorable_iff ..).mp ((correct _).mp yes))
  have falseClause : ∃ c∈F,c.eval (fun _ => true)≠true := by
    simpa [CNF.eval,List.all_eq_true] using no
  obtain ⟨c,hc,off⟩:=falseClause
  have includes (i : Fin (size k)) : (i,false)∈c := by
    have pass:=(correct (missing i)).mpr ((join_request ..).mpr ⟨i,by simp [missing]⟩)
    have hit := List.all_eq_true.mp pass c hc
    obtain ⟨⟨j,b⟩,inC,ok⟩ := List.any_eq_true.mp hit
    have neg : b=false := by
      cases b with
      | false => rfl
      | true => exact (off (List.any_eq_true.mpr ⟨(j,true),inC,rfl⟩)).elim
    subst b
    have equal : j=i := by simpa [missing] using ok
    exact equal ▸ inC
  have sub : (Finset.univ : Finset (Fin (size k))).image (fun i => (i,false)) ⊆ c.toFinset := by
    intro l h
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    exact List.mem_toFinset.mpr (includes i)
  have bound:=Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq),Finset.card_univ,Fintype.card_fin] at bound
  exact ⟨c,hc,includes,bound.trans (List.toFinset_card_le _)⟩

end PhysicalPnp.IncidenceBag.Color.Cycle
