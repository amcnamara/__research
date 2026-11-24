import PhysicalPnp.ClauseCubicCut
import PhysicalPnp.ClauseQuadraticSolver

/-! Read the canonical public monomial table, including cancellations,
then lower its cubic terms to a cut. Validated output assignments are
witnesses for the original clause list. -/
namespace PhysicalPnp.ClauseCubicCut

open LocalReferenceSpin (Formula)
open ClauseEnergyPolynomial (Terms Term bit mono evaluate coeff table collect Answer)
open private mono_insert keys live from PhysicalPnp.ClauseEnergyPolynomial

/-- Ascending dense addresses of the support. The scan visits n addresses
per canonical monomial and avoids enumerating a powerset. -/
def members (s : Finset (Fin n)) := (List.finRange n).filter (fun i=>decide (i∈s))

private theorem members_set (s : Finset (Fin n)) : (members s).toFinset=s := by
  ext i
  simp [members]

def triple? (r : Term n) : Option (Triple n) :=
  match members r.1 with
  | [i,j,k]=>some ⟨i,j,k,r.2⟩
  | _=>none

theorem triple_spec (r : Term n) (t : Triple n) (hit : triple? r=some t) :
    r.1={t.i,t.j,t.k} ∧ r.2=t.c ∧ t.i≠t.j ∧ t.i≠t.k ∧ t.j≠t.k := by
  unfold triple? at hit
  split at hit
  · rename_i i j k eq
    obtain rfl := Option.some.inj hit
    have support := members_set r.1
    have fresh : (members r.1).Nodup := (List.nodup_finRange _).filter _
    simp [eq] at support fresh
    exact ⟨support.symm,rfl,fresh.1.1,fresh.1.2,fresh.2⟩
  · contradiction

theorem triple_eval (r : Term n) (t : Triple n) (hit : triple? r=some t) (x : Fin n→Bool) :
    t.energy x=r.2*mono r.1 x := by
  obtain ⟨support,coef,_⟩ := triple_spec r t hit
  rw [support,coef]
  simp only [Triple.energy,mono_insert]
  cases h : x t.k <;> simp [mono,bit,h]

def split : Terms n→Model n
  | []=>⟨[],[]⟩
  | r::rs=>let g:=split rs
           match triple? r with
           | none=>⟨r::g.base,g.triples⟩
           | some t=>⟨g.base,t::g.triples⟩

theorem split_energy (p : Terms n) (x : Fin n→Bool) : energy (split p) x=evaluate x p := by
  induction p with
  | nil=>rfl
  | cons r rs ih=>
    cases h : triple? r with
    | none=>simp [split,h,energy,evaluate,←ih,add_assoc]
    | some t=>simp [split,h,energy,evaluate,←ih,triple_eval r t h x,add_left_comm]

def compile (F : Formula n) := split (table F)
def recognized (F : Formula n) := recognize (compile F)
def assignment (F : Formula n) := minimum (compile F)

theorem compile_energy (F : Formula n) (x : Fin n→Bool) : energy (compile F) x=EqualityChainCut.violations F x :=
  (split_energy _ _).trans (ClauseEnergyPolynomial.table_exact F x)

theorem optimal_formula (F : Formula n) (ok : recognized F=true) (x : Fin n→Bool) :
    EqualityChainCut.violations F (assignment F)≤EqualityChainCut.violations F x := by
  have h:=optimal (compile F) ok x
  rw [compile_energy,compile_energy] at h
  exact_mod_cast h

def solve (F : Formula n) : Answer n :=
  let g:=compile F
  let x:=minimum g
  if F.eval x then .found x else if recognize g then .unsat else .unknown

theorem found_sound (F : Formula n) (x : Fin n→Bool) (h : solve F=.found x) : F.eval x=true := by
  have read (v : Fin n→Bool) (ok : Bool) (hit :
      (if F.eval v then .found v else if ok then .unsat else .unknown : Answer n)=.found x) : F.eval x=true := by
    cases pass : F.eval v with
    | false=>cases ok <;> simp [pass] at hit
    | true=>
      have eq : v=x := Answer.found.inj (by simpa only [pass,if_true] using hit)
      exact eq ▸ pass
  exact read (assignment F) (recognized F) h

theorem decision (F : Formula n) (ok : recognized F=true) :
    F.eval (assignment F)=true ↔ ∃x,F.eval x=true := by
  refine ⟨fun yes=>⟨_,yes⟩,?_⟩
  rintro ⟨x,hit⟩
  have bound:=optimal_formula F ok x
  rw [(EqualityChainCut.zero_violations ..).mpr hit] at bound
  exact (EqualityChainCut.zero_violations ..).mp (by omega)

theorem reported_unsat (F : Formula n) (ok : recognized F=true) :
    solve F=.unsat ↔ ¬∃x,F.eval x=true := by
  rw [←decision F ok]
  change (if F.eval (assignment F) then .found (assignment F) else if recognized F then .unsat else .unknown : Answer n)=.unsat ↔ _
  cases val : F.eval (assignment F) <;> simp [ok]

theorem found_cut (F : Formula n) (x : Fin n→Bool) (hit : solve F=.found x) :
    IsingImprovement.weight F (EqualityChainCut.candidate F x) = -2 := by
  rw [EqualityChainCut.candidate_weight,(EqualityChainCut.zero_violations ..).mpr (found_sound F x hit)]
  decide

/-- For a pair key, this is its original signed coefficient plus all
positive cubic contributions incident on that key, with both the base and
the compensated terms collected even if they came from different rows. -/
theorem adjusted_coeff (g : Model n) (s : Finset (Fin n)) :
    coeff (adjusted g) s=coeff g.base s+(g.triples.map (fun t=>coeff t.pairs s)).sum := by
  have append (l r : Terms n) : coeff (l++r) s=coeff l s+coeff r s := by
    induction l with
    | nil=>simp [coeff]
    | cons t l ih=>simp [coeff,ih,add_assoc]
  have cubes (ts : List (Triple n)) : coeff (ts.flatMap Triple.pairs) s=(ts.map (fun t=>coeff t.pairs s)).sum := by
    induction ts with
    | nil=>rfl
    | cons t ts ih=>simp [append,ih]
  rw [adjusted,ClauseEnergyPolynomial.collect_coeff,append,cubes]

theorem pair_contribution (t : Triple n) (s : Finset (Fin n)) :
    coeff t.pairs s=if 0<t.c then (if {t.i,t.j}=s then t.c else 0)+
      (if {t.i,t.k}=s then t.c else 0)+(if {t.j,t.k}=s then t.c else 0) else 0 := by
  by_cases h : 0<t.c <;> simp [Triple.pairs,h,coeff,add_assoc]

private theorem recorded (l : Terms n) (r : Term n) (m : r∈collect l) :
    r.1∈l.map Prod.fst ∧ r.2=coeff l r.1 := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp m
  exact ⟨List.mem_dedup.mp (List.mem_filter.mp hs).1,rfl⟩

theorem recognize_of_coefficients (g : Model n) (small : ∀r∈g.base,r.1.card≤2)
    (pairs : ∀s : Finset (Fin n),s.card=2 → coeff g.base s+(g.triples.map (fun t=>coeff t.pairs s)).sum≤0) :
    recognize g=true := by
  apply List.all_eq_true.mpr
  intro r hr
  apply decide_eq_true
  obtain ⟨key,its⟩:=recorded _ r hr
  obtain ⟨w,hw,sw⟩:=List.mem_map.mp key
  refine ⟨?_,fun two=>?_⟩
  · rw [←sw]
    rcases List.mem_append.mp hw with low|high
    · exact small w low
    · obtain ⟨t,_,hw⟩:=List.mem_flatMap.mp high
      by_cases h : 0<t.c
      · simp [Triple.pairs,h] at hw
        rcases hw with rfl|rfl|rfl <;> exact (Finset.card_insert_le ..).trans (by simp)
      · simp [Triple.pairs,h] at hw
  · have co:=ClauseEnergyPolynomial.collect_coeff (g.base++g.triples.flatMap Triple.pairs) r.1
    rw [←its] at co
    exact co ▸ (adjusted_coeff g r.1 ▸ pairs r.1 two)

end PhysicalPnp.ClauseCubicCut
