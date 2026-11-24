import PhysicalPnp.ClauseFrontierSearch
import PhysicalPnp.ClauseOverlapLadder

/-! After the actual search has processed both private chains, its whole
remaining list represents odd parity on the public coordinates. The merge
cap and order of all private eliminations are arbitrary. -/
namespace PhysicalPnp.ClauseFrontier.ProjectionRun
open Std.Sat
open ClauseOverlapLadder (count index separator total common)

/-- The projected word is odd precisely when both zero-sign chains can
connect their opposite endpoints. This also holds at length zero. -/
def source (n : ℕ) := ClauseOverlapLadder.formula (fun _ : Fin n=>false) (fun _=>false)

private theorem source_projects (x : Fin n→Bool) :
    (∃ a,common a=x ∧ (source n).eval a=true) ↔ total x=true := by
  let z := fun _ : Fin n=>false
  have zeros : total z=false := ClauseOverlapLadder.total_false n
  constructor
  · rintro ⟨a,visible,yes⟩
    have good := ((ClauseOverlapLadder.formula_eval z z a).mp yes).1
    rw [visible] at good
    simpa only [zeros,Bool.not_false] using (ClauseOverlapLadder.chain_projection x z).mp ⟨_,good⟩
  · intro wanted
    obtain ⟨u,chain⟩ := (ClauseOverlapLadder.chain_projection x z).mpr (by simpa only [zeros,Bool.not_false] using wanted)
    refine ⟨ClauseOverlapLadder.assignment x u u,ClauseOverlapLadder.common_assignment ..,
      (ClauseOverlapLadder.formula_eval z z _).mpr ?_⟩
    simpa using And.intro chain chain

def port (v : Fin (count n)) : Option (Fin n) :=
  match (index n).symm v with
  | .inl i => some i
  | .inr _ => none

@[simp] theorem port_separator (j : Fin n) : port (separator j)=some j := by simp [port,separator]

theorem port_iff (v : Fin (count n)) (j : Fin n) : port v=some j ↔ v=separator j := by
  obtain ⟨p,rfl⟩ := (index n).surjective v
  cases p <;> simp [port,separator]

def visible (x : Fin n→Bool) (v : Fin (count n)) := ((port v).map x).getD false

@[simp] theorem visible_separator (x : Fin n→Bool) (j : Fin n) : visible x (separator j)=x j := by simp [visible]

def hiddenKeys (n : ℕ) : List (Fin (count n)) :=
  (List.finRange (count n)).filter (fun v=>(port v).isNone)

theorem mem_hidden (n : ℕ) (v : Fin (count n)) : v∈hiddenKeys n ↔ port v=none := by simp [hiddenKeys]

/-- Existentially eliminating the listed sites is exact pointwise on all
other bits even when the public merge cap combines incomparable CNFs. -/
theorem run_iff [DecidableEq V] (cap : Option ℕ) (ks : List V) (fs : Frontier V) (y : V→Bool) :
    accepts (ks.foldl (fun current i=>step cap i current) fs) y=true ↔
      ∃ x,(∀i,i∉ks → x i=y i) ∧ accepts fs x=true := by
  induction ks generalizing fs with
  | nil =>
    simp only [List.foldl_nil,List.not_mem_nil,not_false_eq_true,true_implies]
    exact ⟨fun h=>⟨y,fun _=>rfl,h⟩,fun ⟨x,agree,h⟩=>(funext agree) ▸ h⟩
  | cons v vs ih =>
    rw [List.foldl_cons,ih]
    constructor
    · rintro ⟨z,agree,pass⟩
      have lift (b : Bool) (h : accepts fs (Function.update z v b)=true) :
          ∃ x,(∀i,i∉v::vs → x i=y i) ∧ accepts fs x=true := by
        refine ⟨_,fun i missing=>?_,h⟩
        have ne : i≠v := fun eq=>missing (List.mem_cons.mpr (.inl eq))
        rw [Function.update_of_ne ne]
        exact agree i (fun mem=>missing (List.mem_cons_of_mem _ mem))
      rw [step_exact,Bool.or_eq_true] at pass
      exact pass.elim (lift false) (lift true)
    · rintro ⟨x,agree,pass⟩
      let z := Function.update x v (y v)
      refine ⟨z,fun i out=>?_,?_⟩
      · by_cases eq : i=v
        · subst i; exact Function.update_self ..
        · rw [show z i=x i from Function.update_of_ne eq ..]
          exact agree i (by simpa [eq] using out)
      · have restore : Function.update z v (x v)=x := by
          change Function.update (Function.update x v (y v)) v (x v)=x
          rw [Function.update_idem,Function.update_eq_self]
        rw [step_exact,Bool.or_eq_true]
        have yes : accepts fs (Function.update z v (x v))=true := by rw [restore]; exact pass
        cases b : x v
        · exact .inl (b ▸ yes)
        · exact .inr (b ▸ yes)

def actual (cap : Option ℕ) (ks : List (Fin (count n))) : Frontier (Fin (count n)) :=
  ks.foldl (fun fs i=>step cap i fs) [source n]

theorem actual_exact (cap : Option ℕ) (ks : List (Fin (count n))) (order : ks.Perm (hiddenKeys n))
    (x : Fin n→Bool) : accepts (actual cap ks) (visible x)=total x := by
  apply Bool.eq_iff_iff.mpr
  rw [actual,run_iff,←source_projects]
  have fixed (a : Fin (count n)→Bool) : (∀i,i∉ks → a i=visible x i) ↔ common a=x := by
    constructor
    · intro h
      funext i
      have unseen : separator i∉ks := fun mem=>by
        have h' := (mem_hidden n _).mp (order.mem_iff.mp mem)
        simp at h'
      exact (h _ unseen).trans (visible_separator x i)
    · intro all_ i unseen
      cases hi : port i with
      | none => exact (unseen (order.mem_iff.mpr ((mem_hidden n i).mpr hi))).elim
      | some j =>
        obtain rfl := (port_iff i j).mp hi
        exact (congrFun all_ j).trans (visible_separator x j).symm
  simp only [fixed,accepts,List.any_cons,List.any_nil,Bool.or_false]

/-- Substitute zero for every private coordinate and translate the public
indices back to Fin n. A satisfied private literal removes its clause. -/
def sliceRow : CNF.Clause (Fin (count n)) → Option (CNF.Clause (Fin n))
  | [] => some []
  | (v,b)::rest =>
    match port v with
    | none => if b then sliceRow rest else none
    | some j => (sliceRow rest).map ((j,b)::·)

def slice (F : CNF (Fin (count n))) : CNF (Fin n) := F.filterMap sliceRow

theorem sliceRow_eval (c : CNF.Clause (Fin (count n))) (x : Fin n→Bool) :
    ((sliceRow c).map (CNF.Clause.eval x)).getD true=c.eval (visible x) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    obtain ⟨v,b⟩ := l
    cases h : port v with
    | none => cases b <;> simp [sliceRow,visible,h] at ih ⊢; exact ih
    | some j =>
      cases tail : sliceRow c <;> simp [sliceRow,visible,h,tail] at ih ⊢ <;> simp [←ih]

theorem slice_eval (F : CNF (Fin (count n))) (x : Fin n→Bool) : (slice F).eval x=F.eval (visible x) := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    have expected := sliceRow_eval c x
    cases choice : sliceRow c <;> simp [slice,List.filterMap_cons,choice] at ih ⊢ expected <;> simp [←expected,ih]

theorem sliceRow_length (c : CNF.Clause (Fin (count n))) (d : CNF.Clause (Fin n)) (got : sliceRow c=some d) :
    d.length≤c.length := by
  induction c generalizing d with
  | nil => simp [sliceRow] at got; simp [←got]
  | cons l c ih =>
    obtain ⟨v,b⟩ := l
    cases h : port v with
    | none =>
      cases b <;> simp [sliceRow,h] at got
      exact (ih d got).trans (Nat.le_succ _)
    | some i =>
      simp only [sliceRow,h] at got
      obtain ⟨tail,ht,rfl⟩ := Option.map_eq_some_iff.mp got
      exact Nat.succ_le_succ (ih tail ht)

theorem slice_length (F : CNF (Fin (count n))) : (slice F).length≤F.length := List.length_filterMap_le ..

def publicList (cap : Option ℕ) (ks : List (Fin (count n))) : Frontier (Fin n) := (actual cap ks).map slice

theorem public_exact (cap : Option ℕ) (ks : List (Fin (count n))) (order : ks.Perm (hiddenKeys n))
    (x : Fin n→Bool) : accepts (publicList cap ks) x=total x := by
  simpa only [publicList,accepts,List.any_map,Function.comp_def,slice_eval] using actual_exact cap ks order x

theorem public_alternatives (cap : Option ℕ) (ks : List (Fin (count n))) :
    (publicList cap ks).length=(actual cap ks).length := List.length_map _

theorem public_rows (cap : Option ℕ) (ks : List (Fin (count n))) :
    ((publicList cap ks).map List.length).sum≤((actual cap ks).map List.length).sum := by
  let list := actual cap ks
  change ((list.map slice).map List.length).sum≤(list.map List.length).sum
  induction list with
  | nil => rfl
  | cons F list ih => exact Nat.add_le_add (slice_length F) ih

theorem public_width (cap : Option ℕ) (ks : List (Fin (count n)))
    (small : ∀F∈actual cap ks,∀c∈F,c.length≤w) : ∀F∈publicList cap ks,∀c∈F,c.length≤w := by
  intro G mem d hd
  obtain ⟨F,mF,rfl⟩ := List.mem_map.mp mem
  obtain ⟨c,mc,hit⟩ := List.mem_filterMap.mp hd
  exact (sliceRow_length c d hit).trans (small F mF c mc)

end PhysicalPnp.ClauseFrontier.ProjectionRun
