import PhysicalPnp.WiringTernaryRead
import PhysicalPnp.ClauseLocalBlocksPack

/-! An indexed-operation audit for the affine search. The counters measure
the Gaussian junction passes and the actual attempts to normalize a column
during discovery. Rows have fixed-width coefficient vectors. An active
column filters at most n rows, scales each copied row and removes duplicate
vectors from a list of length at most n. Pairwise deduplication costs at
most n² vector comparisons, each on n+1 ternary scalars. -/
namespace PhysicalPnp.WiringTernary.Work

open SharingCircle (Triple)
open WiringResidue (Wiring)
open ClauseEnergyPolynomial (Meter)

def search (as : List (Form d)) : List (Fin d)→Meter (Option (Fin d))
  | []=>⟨none,0⟩
  | j::js=>if (active j as).length≤2 then ⟨some j,1⟩ else
    let r:=search as js;⟨r.value,r.work+1⟩

theorem search_eq (as : List (Form d)) (js : List (Fin d)) :
    (search as js).value=js.find? (fun j=>decide ((active j as).length≤2)) := by
  induction js with
  | nil=>rfl
  | cons j js ih=>by_cases ok:(active j as).length≤2 <;> simp [search,ok,ih]

theorem search_calls (as : List (Form d)) (js : List (Fin d)) : (search as js).work≤js.length := by
  induction js with
  | nil=>rfl
  | cons j js ih=>by_cases ok:(active j as).length≤2 <;> simp [search,ok];omega

def plan : ℕ→List (Fin d)→List (Form d)→Meter (Option (List (Fin d)))
  | 0,_,as=>⟨if permitted as (blank d) then some [] else none,0⟩
  | fuel+1,cols,as=>
    let step:=search as cols
    match step.value with
    | none=>⟨none,step.work⟩
    | some j=>
      let tail:=plan fuel (cols.erase j) (inactive j as)
      ⟨tail.value.map (j::·),step.work+tail.work⟩

theorem plan_eq (s : ℕ) (cols : List (Fin d)) (as : List (Form d)) :
    (plan s cols as).value=discover s cols as := by
  induction s generalizing cols as with
  | zero=>rfl
  | succ s ih=>
    cases e:cols.find? (fun j=>decide ((active j as).length≤2)) <;> simp [plan,discover,search_eq,e,ih]

theorem plan_calls (s : ℕ) (cols : List (Fin d)) (as : List (Form d)) :
    (plan s cols as).work≤s*cols.length := by
  induction s generalizing cols as with
  | zero=>simp [plan]
  | succ s ih=>
    have first:=search_calls as cols
    simp only [plan,Nat.succ_mul]
    cases e:(search as cols).value with
    | none=>simp;omega
    | some j=>
      have cap : (cols.erase j).length≤cols.length:=(List.erase_sublist).length_le
      have tail:=(ih (cols.erase j) (inactive j as)).trans (Nat.mul_le_mul_left s cap)
      simp;omega

theorem plan_length (s : ℕ) (cols : List (Fin d)) (as : List (Form d)) (out : List (Fin d))
    (found : (plan s cols as).value=some out) : out.length≤s := by
  rw [plan_eq] at found
  induction s generalizing cols as out with
  | zero=>
    simp only [discover] at found;split at found
    · obtain rfl:=Option.some.inj found;rfl
    · contradiction
  | succ s ih=>
    simp only [discover] at found
    split at found
    · contradiction
    · obtain ⟨tail,h,rfl⟩:=Option.map_eq_some_iff.mp found
      exact Nat.succ_le_succ (ih _ _ _ h)

def gaussian (W : Wiring (Fin n)) (C : Option (Chart n d)) : Meter (Option (Chart n d)) :=
  match W,C with
  | [],C=>⟨C,0⟩
  | _::_,none=>⟨none,0⟩
  | t::ts,some C=>
    let tail:=gaussian ts (oneRow C t)
    ⟨tail.value,tail.work+1⟩

theorem gaussian_eq (W : Wiring (Fin n)) (C : Option (Chart n d)) : (gaussian W C).value=rows W C := by
  induction W generalizing C with
  | nil=>rfl
  | cons t ts ih=>cases C <;> simp [gaussian,rows,ih]

theorem gaussian_calls (W : Wiring (Fin n)) (C : Option (Chart n d)) : (gaussian W C).work≤W.length := by
  induction W generalizing C with
  | nil=>rfl
  | cons t ts ih=>cases C with
    | none=>simp [gaussian]
    | some C=>simpa [gaussian] using ih (oneRow C t)

theorem active_size (j : Fin d) (as : List (Form d)) : (active j as).length≤as.length :=
  (List.dedup_sublist _).length_le.trans
    ((List.length_map ..).le.trans (List.length_filter_le ..))

theorem inactive_size (j : Fin d) (as : List (Form d)) : (inactive j as).length≤as.length :=
  List.length_filter_le ..

/-- In a successful execution there is one further active-column calculation
per recovered parameter, in addition to the attempts in the planning pass. -/
theorem total_columns (C : Chart n n) (o : List (Fin n))
    (hit : (plan n (List.finRange n) (entries C)).value=some o) :
    (plan n (List.finRange n) (entries C)).work+o.length ≤ n*n+n := by
  have raw : (plan n (List.finRange n) (entries C)).work≤n*n:=by simpa using plan_calls n (List.finRange n) (entries C)
  exact Nat.add_le_add raw (plan_length _ _ _ _ hit)

/-- A polynomial envelope for list-based coefficient work. A Gaussian pass
has at most n dense scale/add pairs on rows of n+1 scalars. A column test
has at most n² equality comparisons on vectors of n+1 scalars. The factors
below budget for row creation, membership tests, additions and copies. -/
def indexedBudget (n m : ℕ) := 32*((m+1)*(n+1)^2+(n*n+n+1)*(n+1)^3)

theorem budget_raw (w : Word) (p : SpectralRawFormula.Packed) (loaded : SpectralRawFormula.parse w=some p)
    (W : Wiring (Fin p.names.length)) (recognized : parseRows p.formula=some W) :
    (ClauseLocalBlocks.parsePacked w).work+indexedBudget p.names.length W.length ≤
    35*(w.length+1)^3+indexedBudget w.length w.length := by
  have n := (SpectralRawFormula.parameter_bounds w p loaded).1
  have c := (SpectralRawFormula.parameter_bounds w p loaded).2.1
  have rows (W : Wiring (Fin p.names.length)) : (WiringResidue.formula W).length=4*W.length := by
    induction W with
    | nil=>rfl
    | cons t ts ih=>change (t.rows++WiringResidue.formula ts).length=_;simp [ih,Triple.rows,Nat.mul_succ]
  have m : W.length≤w.length := by rw [←parseRows_eq _ _ recognized,rows] at c;omega
  apply Nat.add_le_add (ClauseLocalBlocks.parsePacked_work _)
  unfold indexedBudget
  gcongr

end PhysicalPnp.WiringTernary.Work
