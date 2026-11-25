import PhysicalPnp.WiringNinePhase
import PhysicalPnp.AnchoredPhaseGridReadout

/-! Numerical feasibility of the junction equations in the parsed binary
CNF. Every positive ternary row imposes a sum of one. For Boolean values the
three accompanying negative rows enforce exactly the same condition on
literal occurrences. All four rows survive arbitrary name embeddings and
independent permutations of the row and literal orders. -/

namespace PhysicalPnp.WiringNinePhase.Raw

open Std.Sat (CNF)
open SharingCircle

def PositiveThree (c : CNF.Clause α) : Prop :=
  c.length=3 ∧ ∀ l∈c,l.2=true

def rowSum [AddMonoid R] (c : CNF.Clause α) (a : α → R) : R :=
  (c.map (fun l => a l.1)).sum

def Sums [AddMonoid R] [One R] (F : CNF α) (a : α → R) : Prop :=
  ∀ c∈F, PositiveThree c → rowSum c a=1

def Feasible (R : Type*) [AddMonoid R] [One R] (w : Word) : Prop :=
  ∃ (G : CNF ℕ) (a : ℕ → R), HistoryCNF.parse w=some G ∧ Sums G a

abbrev Spells (e σ : Order n) (name : Site n ↪ ℕ) (w : Word) :=
  AnchoredPhaseGrid.Readout.Spells (formula e σ) name w

def natural (n : ℕ) : Site n ↪ ℕ :=
  finProdFinEquiv.toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩

theorem canonical (e σ : Order n) : Spells e σ (natural n) (word e σ) := by
  obtain ⟨G,H,parse_,outer,inner⟩ := AnchoredPhaseGrid.Readout.original (coded e σ)
  refine ⟨G,H,parse_,?_,inner⟩
  convert outer using 1
  simp [coded,CNF.relabel,CNF.Clause.relabel,List.map_map,Function.comp_def,natural,Prod.map]

private theorem named_positive (f : α → β) (c : CNF.Clause α) :
    PositiveThree (c.relabel f) ↔ PositiveThree c := by
  simp [PositiveThree,CNF.Clause.relabel]

private theorem named_sum [AddMonoid R] (f : α → β) (c : CNF.Clause α) (a : β → R) :
    rowSum (c.relabel f) a = rowSum c (a ∘ f) := by
  simp [rowSum,CNF.Clause.relabel,List.map_map,Function.comp_def]

private theorem sums_relabel [AddMonoid R] [One R] (f : α → β) (F : CNF α) (a : β → R) :
    Sums (F.relabel f) a ↔ Sums F (a ∘ f) := by
  simp only [Sums,CNF.relabel,List.forall_mem_map,named_positive,named_sum]

open private all_rows same_eval from PhysicalPnp.AnchoredPhaseGridReadout

private theorem reorder [AddCommMonoid R] [One R] {F H G : CNF α}
    (outer : F.Perm H) (inner : List.Forall₂ List.Perm H G) (a : α → R) :
    Sums F a ↔ Sums G a := by
  apply all_rows outer inner
  intro c d perm
  have same := (perm.map (fun l => a l.1)).sum_eq
  simp only [PositiveThree,perm.length_eq,perm.mem_iff,rowSum,same]

private theorem append [AddMonoid R] [One R] (F G : CNF α) (a : α → R) :
    Sums (F++G) a ↔ Sums F a ∧ Sums G a := by
  simp only [Sums,List.forall_mem_append]

private theorem packet_sum [AddMonoid R] [One R] (t : Triple α) (a : α → R) :
    Sums t.rows a ↔ a t.a+a t.b+a t.c=1 := by
  simp [Sums,PositiveThree,Triple.rows,rowSum,add_assoc]

private def Full [Add R] [One R] (e σ : Order n) (a : Site n → R) : Prop :=
  ∀ j : Junction n, let t := triple e σ j
    a t.a+a t.b+a t.c=1

private theorem sums_formula [AddMonoid R] [One R] (e σ : Order n) (a : Site n → R) :
    Sums (formula e σ) a ↔ Full e σ a := by
  have each : Sums (formula e σ) a ↔ ∀ i,Sums (block e σ i) a := by
    simp only [Sums,formula,List.forall_mem_flatMap,List.mem_finRange,true_implies]
  rw [each]
  simp only [block,append,packet_sum]
  constructor
  · rintro h ⟨i,j⟩
    fin_cases j
    · exact (h i).1.1
    · exact (h i).1.2
    · exact (h i).2
  · exact fun h i => ⟨⟨h (i,0),h (i,1)⟩,h (i,2)⟩

/-- The values at the four sites of a station are `x,x,1−x,0`. -/
def expand [AddGroup R] [One R] (x : Fin n → R) (s : Site n) : R :=
  match s.2.val with | 0 | 1 => x s.1 | 2 => 1-x s.1 | _ => 0

theorem expand_sums [AddCommGroup R] [One R] (e σ : Order n) (x : Fin n → R)
    (ok : Affine R e σ x) : Sums (formula e σ) (expand x) := by
  apply (sums_formula ..).mpr
  rintro ⟨i,j⟩
  fin_cases j
  · exact ok i
  all_goals change x i+(1-x i)+0=1; abel

theorem project_sums [AddRightCancelMonoid R] [One R]
    (e σ : Order n) (a : Site n → R) (ok : Sums (formula e σ) a) :
    Affine R e σ (a ∘ data) := by
  have full := (sums_formula ..).mp ok
  have agree (i : Fin n) : a (copy i)=a (data i) := by
    have h := (full (i,2)).trans (full (i,1)).symm
    exact add_right_cancel (add_right_cancel h)
  intro i
  have window := full (i,0)
  change a (data i)+a (data (e i))+a (copy (σ i))=1 at window
  rwa [agree] at window

/-- Every clause of any of the three junction packets at any station occurs
in the actual numerical parse, including all three pairwise exclusions. -/
theorem packet {e σ : Order n} {name : Site n ↪ ℕ} {w : Word} (spells : Spells e σ name w)
    (j : Junction n) (c : CNF.Clause (Site n)) (member : c ∈ (triple e σ j).rows) :
    ∃ G : CNF ℕ, HistoryCNF.parse w=some G ∧ ∃ d∈G,(c.relabel name).Perm d := by
  obtain ⟨G,H,parsed,rows,lits⟩ := spells
  have inside : c ∈ formula e σ := by
    apply List.mem_flatMap.mpr
    refine ⟨j.1,List.mem_finRange _,?_⟩
    obtain ⟨i,j⟩ := j
    fin_cases j <;> simp_all [block]
  have inH := rows.mem_iff.mp (List.mem_map_of_mem (f:=CNF.Clause.relabel name) inside)
  obtain ⟨i,at_⟩ := List.mem_iff_get.mp inH
  let j := i.cast lits.length_eq
  exact ⟨G,parsed,G.get j,List.get_mem G j,at_ ▸ lits.get i.isLt j.isLt⟩

theorem feasible_iff [AddCommGroup R] [One R] {e σ : Order n} {name : Site n ↪ ℕ}
    {w : Word} (spells : Spells e σ name w) :
    Feasible R w ↔ ∃ x, Affine R e σ x := by
  obtain ⟨G,H,parsed,rows,lits⟩ := spells
  constructor
  · rintro ⟨D,a,raw_,ok⟩
    obtain rfl := Option.some.inj (raw_.symm.trans parsed)
    exact ⟨_,project_sums e σ (a ∘ name) ((sums_relabel ..).mp ((reorder rows lits a).mpr ok))⟩
  · rintro ⟨x,ok⟩
    let a := Function.extend name (expand x) (fun _ => 0)
    have back : a ∘ name=expand x := funext (name.injective.extend_apply (expand x) (fun _ => 0))
    exact ⟨G,a,parsed,(reorder rows lits a).mp ((sums_relabel ..).mpr (back ▸ expand_sums e σ x ok))⟩

/-- On Boolean assignments the extracted sums over natural zeroes and ones
are equivalent to satisfaction of the entire parsed CNF. -/
theorem boolean_exact {e σ : Order n} {name : Site n ↪ ℕ} {w : Word}
    (spells : Spells e σ name w) {G : CNF ℕ} (parsed : HistoryCNF.parse w=some G) (a : ℕ → Bool) :
    G.eval a=true ↔ Sums G (fun j => (a j).toNat) := by
  obtain ⟨G',H,p,rows,lits⟩ := spells
  obtain rfl := Option.some.inj (p.symm.trans parsed)
  rw [←same_eval rows lits a,CNF.eval_relabel,SharingCircle.eval_iff,
    ←reorder rows lits, sums_relabel, sums_formula]
  rfl

theorem spelling_field (K : Type*) [Field K] (down : Order m) (mask : Fin m → Bool)
    {name : Site (m*6) ↪ ℕ} {w : Word} (spells : Spells (rot _) (wires down mask false) name w) :
    Feasible K w := (feasible_iff spells).mpr (WiringNinePhase.every_field K down mask)

theorem spelling_no_nine (down : Order m) (mask : Fin m → Bool) (outside : ¬3∣m)
    {name : Site (m*6) ↪ ℕ} {w : Word} (spells : Spells (rot _) (wires down mask false) name w) :
    ¬Feasible (ZMod 9) w := fun h => WiringNinePhase.no_nine down mask outside ((feasible_iff spells).mp h)

theorem spelling_positive (down : Order m) (mask : Fin m → Bool)
    {name : Site (m*6) ↪ ℕ} {w : Word} (spells : Spells (rot _) (wires down mask true) name w) :
    ∃ (G : CNF ℕ) (a : ℕ → Bool), HistoryCNF.parse w=some G ∧
      G.eval a=true ∧ Sums G (fun j => (a j).toNat) := by
  obtain ⟨G,H,p,rows,lits⟩ := spells
  let x : Site (m*6) → Bool := SharingCircle.lift (WiringNinePhase.selected ∘ WiringCrossingDefect.lane)
  let a := Function.extend name x (fun _ => false)
  have back : a ∘ name=x := funext (name.injective.extend_apply x (fun _ => false))
  have ok := (SharingCircle.eval_iff ..).mpr (checks_lift _ (WiringNinePhase.positive down mask))
  have yes : G.eval a=true := (same_eval rows lits a).mp (by rw [CNF.eval_relabel,back]; exact ok)
  exact ⟨G,a,p,yes,(boolean_exact ⟨G,H,p,rows,lits⟩ p a).mp yes⟩

theorem every_field (K : Type*) [Field K] (down : Order m) (mask : Fin m → Bool) :
    Feasible K (word (rot _) (wires down mask false)) := spelling_field K down mask (canonical ..)

theorem no_nine (down : Order m) (mask : Fin m → Bool) (outside : ¬3∣m) :
    ¬Feasible (ZMod 9) (word (rot _) (wires down mask false)) := spelling_no_nine down mask outside (canonical ..)

theorem positive (down : Order m) (mask : Fin m → Bool) :
    ∃ (G : CNF ℕ) (a : ℕ → Bool), HistoryCNF.parse (word (rot _) (wires down mask true))=some G ∧
      G.eval a=true ∧ Sums G (fun j => (a j).toNat) := spelling_positive down mask (canonical ..)

end PhysicalPnp.WiringNinePhase.Raw
