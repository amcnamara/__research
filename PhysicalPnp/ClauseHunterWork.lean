import PhysicalPnp.ClauseHunterSearch
import PhysicalPnp.ClauseFrontierForestWork

/-! Indexed accounting. The initial square table stores one Gaussian
intersection per ordered pair. Each Prim comparison only consults this
table. Each conditional lower bound uses its original fixed clause links.
Numerical charges include the bit widths of the counts and vertex indices. -/
namespace PhysicalPnp.ClauseHunter.Work

open Std.Sat (CNF)
open ClauseLocalAffine (Equation)
open ClauseFrontierFlatCount (failureCount failureReport)
open ClauseFrontierForest (Plan lower walk)
open ClauseFrontierForest.Work (Job Row Width queryCost lowerReport walkReport lowerCost walkCost)
open private query_work from PhysicalPnp.ClauseFrontierForestWork

theorem cut_size (seen todo : List V) : (cut seen todo).length=todo.length*seen.length := by
  induction todo with
  | nil => simp [cut]
  | cons a todo ih => simp [cut,Nat.add_mul] at ih ⊢; omega

private def stepCost (n m : ℕ) (seen todo : List V) :=
  (n+m+8)*(2*((cut seen todo).length+1)+seen.length+todo.length+8)

def stepBound (n m : ℕ) := (n+m+8)*(2*((m+1)^2+1)+m+8)

private theorem step_bound (n m : ℕ) (seen todo : List V) (size : seen.length+todo.length≤m) :
    stepCost n m seen todo ≤ stepBound n m := by
  simp only [stepCost,stepBound,cut_size]
  apply Nat.mul_le_mul_left
  have mul : todo.length*seen.length ≤ (m+1)^2 := by
    rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  omega

private def growReport [DecidableEq V] (w : V→V→ℕ) (n m : ℕ) : ℕ→List V→List V→Job (List (Edge V))
  | 0,_,_ => ⟨[],0,1⟩
  | k+1,seen,todo =>
    let used := stepCost n m seen todo
    match pick w seen todo with
    | none => ⟨[],0,used+1⟩
    | some (a,p) =>
      let child := growReport w n m k (a::seen) (todo.erase a)
      ⟨(a,p)::child.value,0,used+child.work⟩

private theorem grow_value [DecidableEq V] (w : V→V→ℕ) (n m k : ℕ) (seen todo : List V) :
    (growReport w n m k seen todo).value=grow w k seen todo := by
  induction k generalizing seen todo with
  | zero => rfl
  | succ k ih => cases e : pick w seen todo with
    | none => simp [growReport,grow,e]
    | some p => obtain ⟨a,p⟩ := p; simp [growReport,grow,e,ih]

private theorem grow_work [DecidableEq V] (w : V→V→ℕ) (n m k : ℕ) (seen todo : List V)
    (size : seen.length+todo.length≤m) :
    (growReport w n m k seen todo).work≤1+k*stepBound n m := by
  induction k generalizing seen todo with
  | zero => simp [growReport]
  | succ k ih =>
    have one := step_bound n m seen todo size
    cases e : pick w seen todo with
    | none => simp only [growReport,e,Nat.add_mul,one_mul]; omega
    | some pair =>
      obtain ⟨a,p⟩ := pair
      have ha := (pick_spec w seen todo a p e).1
      have next := ih (a::seen) (todo.erase a) (by
        rw [List.length_cons,List.length_erase_of_mem ha]; have := List.length_pos_of_mem ha; omega)
      simp only [growReport,e,Nat.add_mul,one_mul]; omega

private def treeReport [DecidableEq V] (w : V→V→ℕ) (n : ℕ) (vs : List V) : Job (List (Link V)) :=
  match vs with
  | [] => ⟨[],0,1⟩
  | r::rs =>
    let grown := growReport w n (rs.length+1) rs.length [r] rs
    ⟨attach [(r,none)] grown.value,0,grown.work+5*(rs.length+1)+3⟩

private theorem tree_value [DecidableEq V] (w : V→V→ℕ) (n : ℕ) (vs : List V) :
    (treeReport w n vs).value=tree w vs := by cases vs <;> simp [treeReport,tree,grow_value]

def treeBound (m n : ℕ) := 4+m*stepBound n m+5*m

private theorem tree_work [DecidableEq V] (w : V→V→ℕ) (n : ℕ) (vs : List V) :
    (treeReport w n vs).work≤treeBound vs.length n := by
  cases vs with
  | nil => simp [treeReport,treeBound]
  | cons r rs =>
    have run := grow_work w n (rs.length+1) rs.length [r] rs (by simp [Nat.add_comm])
    simp only [treeReport,treeBound,List.length_cons,Nat.add_mul,one_mul]
    omega

private def reports (es : List (Equation n)) (cs : CNF (Fin n)) :=
  let rows := cs.toArray
  Vector.ofFn fun i : Fin cs.length => Vector.ofFn fun j : Fin cs.length =>
    failureReport es [rows[i.val]'(by simp [rows]),rows[j.val]'(by simp [rows])]

private theorem report_get (es : List (Equation n)) (cs : CNF (Fin n)) (i j : Fin cs.length) :
    ((reports es cs).get i).get j=failureReport es [cs.get i,cs.get j] := by simp [reports,Vector.get]

/-- emit both the materialized pair table and the sequence of selected links.
The cost of `rows.get` when projecting the links is charged as a list visit. -/
def prepareReport (es : List (Equation n)) (cs : CNF (Fin n)) : Job (Plan (Row n)) :=
  let m := cs.length
  let cells := reports es cs
  let data := treeReport (fun i j=>((cells.get i).get j).value) n (List.finRange m)
  let work := ∑ i : Fin m, ∑ j : Fin m, ((cells.get i).get j).work
  ⟨⟨data.value.map (relink cs.get),false⟩, m*m,work+data.work+8*(m+1)^2+4⟩

theorem prepare_value (es : List (Equation n)) (cs : CNF (Fin n)) :
    (prepareReport es cs).value=planRows (failureCount es) cs := by
  have eq : (fun i j=>(((reports es cs).get i).get j).value)=
      (fun i j=>((pairTable (failureCount es) cs).get i).get j) := by
    funext i j; rw [report_get,(ClauseFrontierFlatCount.failure_report ..).1]
    simp [pairTable,Vector.get]
  simp only [prepareReport,planRows,tree_value,eq]

def prepareCost (m n e w : ℕ) := m^2*queryCost n e w 2+treeBound m n+8*(m+1)^2+4

theorem prepare_budget (es : List (Equation n)) (cs : CNF (Fin n)) (w : ℕ) (width : ∀ c∈cs,c.length≤w) :
    (prepareReport es cs).fits=cs.length^2 ∧ (prepareReport es cs).work≤prepareCost cs.length n es.length w := by
  have one (i j : Fin cs.length) : (((reports es cs).get i).get j).work ≤ queryCost n es.length w 2 := by
    rw [report_get]
    exact query_work es [cs.get i,cs.get j] w 2 (by simp) (by simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using And.intro (width (cs.get i) (List.get_mem ..)) (width (cs.get j) (List.get_mem ..)))
  have grid := Finset.sum_le_sum (s:=Finset.univ) fun (i:Fin cs.length) _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun (j:Fin cs.length) _=>one i j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at grid
  have t := tree_work (fun i j=>(((reports es cs).get i).get j).value) n (List.finRange cs.length)
  rw [List.length_finRange] at t
  simp only [prepareReport,prepareCost,pow_two,←Nat.mul_assoc] at *
  exact ⟨trivial,by omega⟩

private theorem links_width {ls : List (Link (Row n))} (good : Legal ls) (w : ℕ)
    (own : ∀ l∈ls,l.1.length≤w) : Width ls w := by
  induction ls with
  | nil => intro _ h; cases h
  | cons edge rest ih =>
    have past := ih good.2 (fun e h=>own e (List.mem_cons_of_mem _ h))
    intro l h
    obtain rfl|later := List.mem_cons.mp h
    · refine ⟨own l List.mem_cons_self,?_⟩
      intro p hp
      have member := good.1 p hp
      obtain ⟨e,mem,rfl⟩ := List.mem_map.mp member
      exact own e (List.mem_cons_of_mem l mem)
    · exact past l later

def searchReport (es : List (Equation n)) (cs : CNF (Fin n)) : Job (Option (ClauseFrontierAffine.Data n)) :=
  let P := prepareReport es cs
  let score := lowerReport P.value es
  if 0 < score.value then
    let child := walkReport P.value (List.finRange n) es
    ⟨child.value,P.fits+score.fits+child.fits,P.work+score.work+child.work+4*n+6⟩
  else ⟨none,P.fits+score.fits,P.work+score.work+3⟩

theorem search_value (F : CNF (Fin n)) :
    (searchReport (ClauseFrontierAffine.constraints F) (ClauseFrontierAffine.residual F)).value=candidate F := by
  simp only [searchReport,prepare_value,ClauseFrontierForest.Work.lower_value,candidate]
  split <;> simp [ClauseFrontierForest.Work.walk_value]

def searchCost (m n e w : ℕ) := prepareCost m n e w+lowerCost m n e w+walkCost m n (e+n) w n+4*n+6

theorem search_budget (es : List (Equation n)) (cs : CNF (Fin n)) (w : ℕ)
    (width : ∀c∈cs,c.length≤w) :
    (searchReport es cs).fits≤cs.length^2+(n+1)*(1+2*cs.length)+1 ∧
    (searchReport es cs).work≤searchCost cs.length n es.length w := by
  let P := (prepareReport es cs).value
  have spec := planRows_spec (failureCount es) cs
  rw [←prepare_value] at spec
  have perm : (P.links.map Prod.fst).Perm cs := spec.2
  have len : P.links.length=cs.length := by simpa using perm.length_eq
  have good := links_width spec.1 w (fun e h=> width _ (perm.mem_iff.mp (List.mem_map.mpr ⟨e,h,rfl⟩)))
  obtain ⟨pf,pw⟩ := prepare_budget es cs w width
  obtain ⟨lf,lw⟩ := ClauseFrontierForest.Work.lower_budget P es w good
  obtain ⟨cf,cw⟩ := ClauseFrontierForest.Work.walk_budget P (List.finRange n) es w (es.length+n) good (by simp)
  rw [len] at lf lw
  simp only [len,List.length_finRange] at cf cw
  unfold searchCost
  have value : (prepareReport es cs).value=P := rfl
  simp only [searchReport,value]
  split <;> simp only [Nat.add_mul,one_mul] <;> omega

end PhysicalPnp.ClauseHunter.Work
