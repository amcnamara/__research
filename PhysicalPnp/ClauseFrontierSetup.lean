import PhysicalPnp.ClauseFrontierSetupGroups

/-! Public setup for projected affine search. The output preserves the
original ordering of equations and residual sites, including duplicate
literals, empty clauses, and formulas containing wide scopes. -/
namespace PhysicalPnp.ClauseFrontierSetup

open Std.Sat (CNF)
open ClauseEnergyPolynomial (Meter)
open LocalReferenceSpin (Formula)
open ClauseFrontierAffine (Scope covered constraints exposed residual)
open ClauseLocalBlocks (Tagged label keys scope literals)
open private unique unique_value unique_work from PhysicalPnp.ClauseWalshTemplateCost

/-- Collect every occurrence in the still nonlinear rows of the original
formula, retaining the original literal order. -/
def remaining (ss : List (Scope n)) : List (Tagged n)→Meter (List (Fin n))
  | [] => ⟨[],1⟩
  | t::ts =>
    let hit := seek t.1 ss
    let r := remaining ss ts
    ⟨if hit.value then r.value else t.2.map Prod.fst++r.value,
      r.work+hit.work+3*t.2.length+3⟩

private theorem remaining_value (ss : List (Scope n)) (F : Formula n) :
    (remaining ss (label F)).value =
      (F.filter (fun c=>!(ss.contains (scope c)))).flatMap (List.map Prod.fst) := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    by_cases h:scope c∈ss <;> simp [label,remaining,seek_value,h,List.contains_eq_mem] at ih ⊢ <;> exact ih

private theorem remaining_size (ss : List (Scope n)) (F : Formula n) :
    (remaining ss (label F)).value.length≤literals F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    change (if (seek (scope c) ss).value then (remaining ss (label F)).value else
      c.map Prod.fst++(remaining ss (label F)).value).length≤c.length+literals F
    split <;> (try simp only [List.length_append,List.length_map]) <;> omega

private theorem remaining_work (ss : List (Scope n)) (F : Formula n) :
    (remaining ss (label F)).work≤1+F.length*(4+ss.length*scopeCost n)+3*literals F := by
  induction F with
  | nil => simp [remaining,label,literals]
  | cons c F ih =>
    have h := seek_work (scope c) ss
    change (remaining ss (label F)).work+(seek (scope c) ss).work+3*c.length+3≤
      1+(F.length+1)*(4+ss.length*scopeCost n)+3*(c.length+literals F)
    simp only [Nat.add_mul,one_mul]
    omega

/-- Share the tags and each local truth table between its two consumers.
The last deduplication compares only individual dense numeric coordinates. -/
def prepare (F : Formula n) : Meter (List (ClauseLocalAffine.Equation n) × List (Fin n)) :=
  let ts := ClauseLocalBlocks.labelMeter F
  let ss := uniqueScopes (ts.value.1.map Prod.fst)
  let table := classify ts.value.1 ss.value
  let names := remaining table.value.2 ts.value.1
  let sites := unique names.value
  ⟨(table.value.1,sites.value),ts.work+3*ts.value.1.length+ss.work+table.work+names.work+sites.work+8⟩

theorem prepare_value (F : Formula n) : (prepare F).value=(constraints F,exposed F) := by
  simp only [prepare,ClauseLocalBlocks.label_value,uniqueScopes_value]
  change ((classify (label F) (keys (label F))).value.1,
    (unique (remaining (classify (label F) (keys (label F))).value.2 (label F)).value).value) = _
  simp only [classify_value,unique_value,remaining_value]
  rfl

def allowance (n R : ℕ) :=
  (1+5*R+R*(2*R+4))+3*R+(R+1)^2*(scopeCost n+3)+(1+R*perGroup n R)+
    (1+R*(4+R*scopeCost n)+3*R)+(R+1)^2+8

theorem prepare_bound (F : Formula n) (R : ℕ) (cs : F.length≤R) (ls : literals F≤R) :
    (prepare F).work≤allowance n R := by
  let ts := label F
  let ks := keys ts
  have tl : ts.length=F.length := List.length_map ..
  have keysCap : ks.length≤R := (List.dedup_sublist _).length_le.trans
    ((List.length_map ..).le.trans (tl.le.trans cs))
  have solvedCap : (covered F).length≤R := (List.length_filter_le ..).trans keysCap
  have tagCost := (ClauseLocalBlocks.label_work F R ls).trans
    (show 1+5*F.length+literals F*(2*R+4)≤1+5*R+R*(2*R+4) by gcongr)
  have keyCost := (uniqueScopes_work (ts.map Prod.fst)).trans
    (show _≤(R+1)^2*(scopeCost n+3) by rw [List.length_map,tl]; gcongr)
  have tabCost := (classify_work F R cs ls ks).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ keysCap) 1)
  have nameCost := (remaining_work (covered F) F).trans
    (show _≤1+R*(4+R*scopeCost n)+3*R by gcongr)
  have siteCost := (unique_work (remaining (covered F) ts).value).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right ((remaining_size _ F).trans ls) 1) 2)
  simp only [prepare,ClauseLocalBlocks.label_value,uniqueScopes_value]
  change (ClauseLocalBlocks.labelMeter F).work+3*ts.length+(uniqueScopes (ts.map Prod.fst)).work+
    (classify ts ks).work+(remaining (classify ts ks).value.2 ts).work+
    (unique (remaining (classify ts ks).value.2 ts).value).work+8≤_
  have tables : (classify ts ks).value=(constraints F,covered F) := classify_value F
  rw [tables,tl]
  unfold allowance
  dsimp only [ts,Prod.snd] at *
  omega

theorem prepare_work (F : Formula n) : (prepare F).work≤allowance n (LocalCNF.records F) :=
  prepare_bound F _ (LocalCNF.counts_le_records F).1 (LocalCNF.counts_le_records F).2

/-- The setup term is a fixed polynomial in the number of densely numbered
sites and the clause-and-literal records. -/
theorem allowance_mono {n N r R : ℕ} (sites : n≤N) (entries : r≤R) :
    allowance n r≤allowance N R := by
  unfold allowance perGroup scopeCost
  gcongr

def evaluate (F : Formula n) : Meter (ClauseFrontierAffine.Report n) :=
  let data := prepare F
  let run := ClauseFrontierAffine.Work.search F data.value.1 data.value.2
  ⟨run.result,data.work+run.searchWork+2⟩

theorem evaluate_value (F : Formula n) : (evaluate F).value=ClauseFrontierAffine.projected F := by
  simp only [evaluate,prepare_value]
  exact ClauseFrontierAffine.Work.evaluate_value F

theorem evaluate_work (F : Formula n) :
    (evaluate F).work≤allowance n (LocalCNF.records F)+
      ClauseFrontierAffine.Work.budget n (8*F.length) (exposed F).length (LocalCNF.records F)+2 := by
  simp only [evaluate,prepare_value]
  gcongr
  · exact prepare_work F
  · exact (ClauseFrontierAffine.Work.search_budget F (constraints F) (exposed F)).2.2.trans
      (ClauseFrontierAffine.Work.budget_mono n (ClauseFrontierAffine.constraints_size F) le_rfl le_rfl)

end PhysicalPnp.ClauseFrontierSetup
