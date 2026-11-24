import PhysicalPnp.ClauseSyndromeTransversalConnected

/-! Select a basis of distinct public signals by Gaussian elimination, then
match its members to physical cells once. A successful installation decodes
every in-span target. On connected label boards this procedure decides exactly
whether a spanning fixed installation exists. -/
namespace PhysicalPnp.ClauseSyndrome.Transversal

open Independent (basis axisCells axisCellsWith label Free)
open scoped symmDiff

/-- Keep a generator precisely when its suffix cannot already synthesize it. -/
def basisReport : (xs : List (Signal r)) → Counted (Signal xs.length)
  | [] => ⟨∅,0⟩
  | a::xs =>
    let next := basisReport xs
    ⟨Fiber.prependBit (!gauss xs a) next.value,next.calls+1⟩

abbrev selected (xs : List (Signal r)) := (basisReport xs).value

@[simp] theorem basis_calls (xs : List (Signal r)) : (basisReport xs).calls=xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [basisReport,ih]

theorem selected_span (xs ys : List (Signal r))
    (has : ∀i∈selected xs,xs.get i∈span ys) : span xs⊆span ys := by
  induction xs with
  | nil => exact span_le (by simp)
  | cons a xs ih =>
    have small : span xs⊆span ys := ih (fun j hj=>has j.succ (by
      rw [←Independent.mem_tail,selected,basisReport,Fiber.prefix_tail]
      exact hj))
    have first : a∈span ys := by
      cases dep : gauss xs a with
      | true => exact small ((gauss_iff ..).mp dep)
      | false => exact has (0 : Fin (xs.length+1)) (by
          change 0∈Fiber.prependBit (!gauss xs a) (selected xs)
          simp [dep,Fiber.prependBit])
    apply span_le
    intro v mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact first
    · exact small (generator _ _ tail)

theorem selected_full (xs : List (Signal r)) : selected xs=Finset.univ ↔ Free xs := by
  induction xs with
  | nil => simp [selected,basisReport,Free]
  | cons a xs ih =>
    change Fiber.prependBit (!gauss xs a) (selected xs)=Finset.univ ↔ a∉span xs ∧ Free xs
    have head : Independent.head (Finset.univ : Signal (xs.length+1))=true := by simp [Independent.head]
    have tail : Independent.tail (Finset.univ : Signal (xs.length+1))=Finset.univ := by ext; simp
    constructor
    · intro eq
      have one := (Fiber.prefix_head _ _).symm.trans ((congrArg Independent.head eq).trans head)
      have two := (Fiber.prefix_tail _ _).symm.trans ((congrArg Independent.tail eq).trans tail)
      exact ⟨fun h=>by simp [(gauss_iff ..).mpr h] at one,ih.mp two⟩
    · rintro ⟨fresh,rest⟩
      have off : gauss xs a=false := Bool.eq_false_iff.mpr (fun h=>fresh ((gauss_iff ..).mp h))
      apply Fiber.separate <;> simp only [Fiber.prefix_head,Fiber.prefix_tail,off,Bool.not_false,head,tail,ih.mpr rest]

private def side : Choice → Bool
  | .right => true
  | _ => false

/-- Off cells receive an arbitrary left orientation. The returned bank has
exactly one stored rail choice for each cell in its original order. -/
def orient : List (Cell r) → List Choice → List (Cell r×Bool)
  | [],_ => []
  | c::cs,[] => (c,false)::orient cs []
  | c::cs,k::ks => (c,side k)::orient cs ks

@[simp] theorem orient_cells (cs : List (Cell r)) (ks : List Choice) : (orient cs ks).map Prod.fst=cs := by
  induction cs generalizing ks with
  | nil => cases ks <;> rfl
  | cons c cs ih => cases ks <;> simp [orient,ih]

private theorem offered_label (xs : List (Signal r)) (a : Signal r) (i : Fin xs.length)
    (mem : i∈label xs a) : xs.get i=a := by
  unfold label at mem
  split at mem
  · obtain rfl := Finset.mem_singleton.mp mem
    exact List.idxOf_get _
  · simp at mem

theorem orient_contains (xs : List (Signal r)) (cs : List (Cell r)) (ks : List Choice)
    (u : Signal xs.length) (hit : reading (axisCellsWith xs cs) ks=some u) :
    ∀i∈u,xs.get i∈(orient cs ks).map Rails.column := by
  induction cs generalizing ks u with
  | nil =>
    cases ks <;> simp [axisCellsWith,reading] at hit
    subst u; simp
  | cons c cs ih =>
    cases ks with
    | nil=>simp [axisCellsWith,reading] at hit
    | cons k ks =>
      obtain ⟨s,found,rfl⟩:=Option.map_eq_some_iff.mp hit
      intro i hi
      change _ ∈ Rails.column (c,side k) :: (orient cs ks).map Rails.column
      by_cases h : i∈s
      · exact List.mem_cons_of_mem _ (ih ks s found i h)
      · apply List.mem_cons.mpr ∘ Or.inl
        have picked : i∈(Tile.liftCell (label xs) c).read k := by
          rcases Finset.mem_symmDiff.mp hi with q|q
          · exact q.1
          · exact (h q.1).elim
        cases k with
        | off => simp [Cell.read] at picked
        | left => exact offered_label _ _ _ picked
        | right => exact offered_label _ _ _ picked

def install (cs : List (Cell r)) : Option (List (Cell r×Bool)) :=
  let xs := basis cs
  (Axis.solve (axisCellsWith xs cs) (selected xs)).map (orient cs)

theorem install_iff (cs : List (Cell r)) : (install cs).isSome=true ↔
    Axis.Represents (axisCells cs) (selected (basis cs)) := by
  change ((Axis.solve (axisCells cs) (selected (basis cs))).map (orient cs)).isSome=true ↔ _
  have same {A B : Type} (f : A→B) (q : Option A) : (q.map f).isSome=q.isSome := by cases q <;> rfl
  rw [same]
  exact (Axis.complete _ (Independent.aligned cs) _).trans (Axis.matching_iff _ (Independent.aligned cs) _)

theorem install_sound (cs : List (Cell r)) (ps : List (Cell r×Bool)) (hit : install cs=some ps) :
    ps.map Prod.fst=cs ∧ covers ps=true := by
  obtain ⟨ks,got,rfl⟩:=Option.map_eq_some_iff.mp hit
  refine ⟨orient_cells ..,(covers_iff _).mpr ?_⟩
  rw [orient_cells,←dictionary_span]
  apply selected_span
  intro i mem
  exact generator _ _ (orient_contains _ _ _ _ (Axis.sound _ _ _ got) i mem)

theorem install_connected (cs : List (Cell r)) (joined : Cohesive (axisCells cs)) :
    (install cs).isSome=true ↔ ¬Free (basis cs) ∨ Enough cs := by
  rw [install_iff,connected_matching _ (Independent.aligned cs) joined]
  exact or_congr (not_congr (selected_full _)) Iff.rfl

/-- The output is a once-for-all public installation. This equivalence
concerns the existence of a spanning fixed orientation; individual targets
can still be reachable when the compiler rejects. -/
theorem optimal_connected (cs : List (Cell r)) (joined : Cohesive (axisCells cs)) :
    (install cs).isSome=true ↔ ∃ps,ps.map Prod.fst=cs ∧ covers ps=true := by
  constructor
  · intro yes
    obtain ⟨ps,found⟩:=Option.isSome_iff_exists.mp yes
    exact ⟨ps,install_sound cs ps found⟩
  · rintro ⟨ps,eq,full⟩
    have inside : allLabels cs∈span (columns cs) := dictionary_span cs ▸ Independent.mix_mem _ _
    have yes : (Rails.write ps (allLabels cs)).isSome=true :=
      (Rails.write_iff ..).mpr ((covers_iff _).mp full (eq ▸ inside))
    have reachable := (universal ps full _).mp yes
    rw [eq,connected_outputs cs joined] at reachable
    exact (install_connected cs joined).mpr (by simpa only [ne_eq,not_true_eq_false,or_false] using reachable.2)

end PhysicalPnp.ClauseSyndrome.Transversal
