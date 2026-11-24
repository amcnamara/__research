import PhysicalPnp.ClausePairProbe
import PhysicalPnp.ClausePairBlindRestriction

/-! Look at the first three occurrences of a long clause. If deleting a set
of names leaves at most two literals in every clause, one of those three
occurrences must name a member of that set. Try both signs at those names,
then solve the binary leaves. No deletion set is given to the algorithm.
For the strong backdoor approach see Nishimura, Ragde and Szeider (2004),
https://ac.tuwien.ac.at/files/pub/nishimura-ragde-szeider-2004.pdf. -/

namespace PhysicalPnp.ClauseCoverSearch

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClausePairBlindRestriction (restrict)

def Covers (names : Finset (Fin n)) (F : Formula n) : Prop :=
  ∀ c ∈ F, (c.filter (fun l => decide (l.1 ∉ names))).length ≤ 2

def firstThree : CNF.Clause (Fin n) → Option (List (Fin n))
  | a::b::c::_ => some [a.1,b.1,c.1]
  | _ => none

def pivot (F : Formula n) := F.findSome? firstThree

def choices (sites : List (Fin n)) := sites.flatMap fun i => [(i,false),(i,true)]

private theorem narrow_iff (c : CNF.Clause (Fin n)) : (firstThree c).isSome = false ↔ c.length ≤ 2 := by
  rcases c with _|⟨a,c⟩ <;> try simp [firstThree]
  rcases c with _|⟨b,c⟩ <;> try simp [firstThree]
  cases c <;> simp [firstThree]

theorem narrow (F : Formula n) (h : pivot F = none) : ∀ c ∈ F, c.length ≤ 2 := by
  intro c mem
  apply (narrow_iff c).mp
  apply Bool.eq_false_iff.mpr
  intro long
  have hit := List.findSome?_isSome_iff.mpr ⟨c,mem,long⟩
  change (pivot F).isSome=true at hit
  simp [h] at hit

theorem pivot_hits (F : Formula n) (names : Finset (Fin n)) (cover : Covers names F)
    (sites : List (Fin n)) (found : pivot F = some sites) : ∃ i ∈ sites, i ∈ names := by
  obtain ⟨c,mem,read⟩ := List.exists_of_findSome?_eq_some found
  have width := cover c mem
  rcases c with _|⟨a,c⟩ <;> try contradiction
  rcases c with _|⟨b,c⟩ <;> try contradiction
  rcases c with _|⟨d,c⟩ <;> try contradiction
  have eq : [a.1,b.1,d.1]=sites := Option.some.inj read
  subst sites
  by_contra! avoid
  have ha := avoid a.1 (by simp)
  have hb := avoid b.1 (by simp)
  have hd := avoid d.1 (by simp)
  simp [ha,hb,hd] at width

theorem covers_restrict {names : Finset (Fin n)} {F : Formula n} (cover : Covers names F)
    (i : Fin n) (b : Bool) (selected : i ∈ names) : Covers (names.erase i) (restrict F i b) := by
  intro r mem
  obtain ⟨c,source,kept⟩ := List.mem_filterMap.mp mem
  unfold ClausePairBlindRestriction.row at kept
  split at kept
  · contradiction
  · cases kept
    rw [List.filter_filter]
    have test (l : Fin n × Bool) :
        (decide (l.1 ∉ names.erase i) && decide (l.1 ≠ i)) = decide (l.1 ∉ names) := by
      by_cases h : l.1=i <;> simp_all
    simpa only [test] using cover c source

/-- Every returned leaf has passed the original residual, including width
violations and the zero-variable formula containing an empty clause. -/
def leaf : {n : ℕ} → Formula n → Option (Vector Bool n)
  | 0,F => if F.eval (fun _ => false) then some #v[] else none
  | _+1,F => (GroundReadoutBinarySolver.solve (F.flatMap (ClausePairProbe.lower 0))).filter
      (fun v => F.eval v.get)

theorem leaf_sound (F : Formula n) (v : Vector Bool n) (hit : leaf F=some v) : F.eval v.get=true := by
  cases n with
  | zero =>
    have eq : v.get=(fun _=>false) := funext (fun i=>Fin.elim0 i)
    rw [eq]
    simpa [leaf] using (show (leaf F).isSome=true by simp [hit])
  | succ n =>
    unfold leaf at hit
    cases found : GroundReadoutBinarySolver.solve (F.flatMap (ClausePairProbe.lower 0)) with
    | none => simp [found,Option.filter] at hit
    | some u =>
      by_cases accepts : F.eval u.get=true
      · have eq : u=v := by simpa [found,Option.filter,accepts] using hit
        simpa [←eq] using accepts
      · simp [found,Option.filter,accepts] at hit

theorem leaf_complete (F : Formula n) (width : ∀ c ∈ F,c.length≤2) (x : Fin n→Bool)
    (sat : F.eval x=true) : (leaf F).isSome=true := by
  cases n with
  | zero =>
    have eq : x=fun _=>false := funext (fun i=>Fin.elim0 i)
    subst x
    simp [leaf,sat]
  | succ n =>
    have exact_rows (y : Fin (n+1)→Bool) :
        GroundReadoutBinary.holds (F.flatMap (ClausePairProbe.lower 0)) y ↔ F.eval y=true := by
      constructor
      · intro h
        apply List.all_eq_true.mpr
        intro c hc
        exact (ClausePairProbe.lower_iff 0 c y).mp
          (fun q hq=>h q (List.mem_flatMap.mpr ⟨c,hc,hq⟩)) (width c hc)
      · intro h q hq
        obtain ⟨c,mc,member⟩ := List.mem_flatMap.mp hq
        exact (ClausePairProbe.lower_iff 0 c y).mpr (fun _=>List.all_eq_true.mp h c mc) q member
    obtain ⟨v,hit⟩ := (GroundReadoutBinarySolver.complete _).mpr ⟨x,(exact_rows x).mpr sat⟩
    have ok := (exact_rows v.get).mp (GroundReadoutBinarySolver.sound _ v hit)
    simp [leaf,hit,Option.filter,ok]

def put (v : Vector Bool n) (i : Fin n) (b : Bool) := v.set i.val b i.isLt

theorem put_get (v : Vector Bool n) (i : Fin n) (b : Bool) :
    (put v i b).get = Function.update v.get i b := by
  funext j
  by_cases same : j=i
  · subst j; simp [put,Vector.get]
  · have index : j.val≠i.val := fun h=>same (Fin.ext h)
    simp [put,Vector.get,Function.update_of_ne same,index,Ne.symm index]

def run : ℕ → Formula n → Option (Vector Bool n)
  | 0,F => leaf F
  | k+1,F =>
    match pivot F with
    | none => leaf F
    | some sites => (choices sites).findSome? fun (i,b) =>
        (run k (restrict F i b)).map (fun v => put v i b)

theorem sound (k : ℕ) (F : Formula n) (v : Vector Bool n) (hit : run k F=some v) :
    F.eval v.get=true := by
  induction k generalizing F v with
  | zero => exact leaf_sound F v hit
  | succ k ih =>
    unfold run at hit
    split at hit
    · exact leaf_sound F v hit
    · obtain ⟨⟨i,b⟩,_,taken⟩ := List.exists_of_findSome?_eq_some hit
      obtain ⟨u,hu,eq⟩ := Option.map_eq_some_iff.mp taken
      subst v
      rw [put_get,←ClausePairBlindRestriction.eval_restrict]
      exact ih _ u hu

theorem complete (k : ℕ) (F : Formula n) (names : Finset (Fin n)) (bound : names.card≤k)
    (cover : Covers names F) (x : Fin n→Bool) (sat : F.eval x=true) : (run k F).isSome=true := by
  induction k generalizing F names with
  | zero =>
    have e : names=∅ := Finset.card_eq_zero.mp (by omega)
    subst names
    exact leaf_complete F (by simpa [Covers] using cover) x sat
  | succ k ih =>
    simp only [run]
    cases found : pivot F with
    | none => exact leaf_complete F (narrow F found) x sat
    | some sites =>
      obtain ⟨i,atSite,inSet⟩ := pivot_hits F names cover sites found
      have smaller : (names.erase i).card≤k := by
        rw [Finset.card_erase_of_mem inSet]; omega
      have ok : (restrict F i (x i)).eval x=true := by
        simpa only [ClausePairBlindRestriction.eval_restrict,Function.update_eq_self] using sat
      apply List.findSome?_isSome_iff.mpr
      refine ⟨(i,x i),List.mem_flatMap.mpr ⟨i,atSite,?_⟩,?_⟩
      · cases x i <;> simp
      · simpa using ih _ (names.erase i) smaller (covers_restrict cover i (x i) inSet) ok

end PhysicalPnp.ClauseCoverSearch
