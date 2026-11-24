import PhysicalPnp.TourSwitchTranslationMatched
import PhysicalPnp.TourSwitchOddRingOptimal

/-! The positive and negative reflection benchmark words themselves have
the sharply large odd-ring parameters. Their residue solver and the two
generic strategies therefore price exactly the same input bytes. -/
namespace PhysicalPnp.TourSwitchTranslation

open TourSwitchOddRing (side)
open TourSwitchParse (Board Represents)

def matchedBase (m : ℕ) (yes : Bool) : TourSwitchOddRing.Base m := fun l=>
  let c:=matched m yes l
  (c.motion c.negative).perm

private theorem successor_option (m : ℕ) (yes : Bool) (i x : Lane (index m)) :
    let c:=matched m yes i
    (c.motion c.negative).perm (finRotate (index m+1) x)=(c.motion (!c.negative)).perm x := by
  dsimp only [matched]
  cases !yes && decide (i=0) <;> simp [Layer.motion,Layer.pick,Motion.perm,signed]

theorem matched_matrix (m : ℕ) (yes : Bool) : matrix (matched m yes)=
    TourSwitchOddRing.matrix (TourSwitchOddRing.number m) (matchedBase m yes) := by
  funext i j
  let e:=TourSwitchOddRing.number m
  change edge (matched m yes) (e i) (e j)=TourSwitchOddRing.edge (matchedBase m yes) (e i) (e j)
  apply Bool.eq_iff_iff.mpr
  simp only [edge,TourSwitchOddRing.edge,decide_eq_true_eq]
  apply and_congr_right
  intro _
  let c:=matched m yes (e i).1
  change (_=(c.motion false).perm _ ∨ _=(c.motion true).perm _) ↔
    (_=(c.motion c.negative).perm _ ∨ _=(c.motion c.negative).perm (finRotate (index m+1) (e i).2))
  rw [successor_option m yes (e i).1 (e i).2]
  change _ ↔ (_=(c.motion c.negative).perm _ ∨ _=(c.motion (!c.negative)).perm _)
  have choices (P : Bool→Prop) (t : Bool) : (P false ∨ P true) ↔ (P t ∨ P (!t)) := by
    cases t
    · exact Iff.rfl
    · exact or_comm
  exact choices (fun t=>(e j).2=(c.motion t).perm (e i).2) c.negative

private theorem geometry (e : Fin (n+1)≃TourSwitchOddRing.Vertex m) (p : TourSwitchOddRing.Base m) :
    let w:=TourSwitchWord.encode (TourSwitchOddRing.matrix e p)
    (∀hint,TourSwitchHybrid.exponent (TourSwitchHybrid.measureWith hint w).value=side m) ∧
    IsLeast (Set.range (fun hint=>TourSwitchFrontier.widthAt hint (n+1) w)) (3*side m-1) := by
  let w:=TourSwitchWord.encode (TourSwitchOddRing.matrix e p)
  have parseSome := (TourSwitchParse.parse_isSome (n+1) w).mpr
    ⟨TourSwitchWord.encode_length _,by simpa [w] using TourSwitchOddRing.regular e p⟩
  obtain ⟨B,found⟩ := Option.isSome_iff_exists.mp parseSome
  have spec : Represents B (TourSwitchOddRing.matrix e p) := by
    simpa only [w,TourSwitchWord.matrix_encode] using TourSwitchParse.parse_spec _ _ B found
  let D:=B.directory
  let rs:=TourSwitchOddRing.cyclicOrder D e
  have full:=TourSwitchOddRing.cyclic_perm D e p spec
  have width' (h : Option (List ℕ)) : TourSwitchFrontier.widthAt h (n+1) w=
      TourSwitchFrontier.width (TourSwitchFrontier.groups D (TourSwitchFrontier.orderFor D h)) := by
    simp [TourSwitchFrontier.widthAt,found,D]
  have lower (h : Option (List ℕ)) : 3*side m-1≤TourSwitchFrontier.widthAt h (n+1) w := by
    rw [width']
    exact TourSwitchOddRing.second_cut D e p spec _ (TourSwitchFrontier.orderFor_perm _ _)
  constructor
  · intro h
    rw [TourSwitchHybrid.measure_parsed h w B found]
    change min D.large.length (TourSwitchFrontier.width (TourSwitchFrontier.groups D
      (TourSwitchFrontier.orderFor D h)))=side m
    rw [(TourSwitchOddRing.directory_counts D e p spec).1,←width']
    exact min_eq_left ((show side m≤3*side m-1 by unfold side; omega).trans (lower h))
  · refine ⟨⟨some (rs.map Fin.val),?_⟩,?_⟩
    · change TourSwitchFrontier.widthAt (some (rs.map Fin.val)) (n+1) w=3*side m-1
      rw [width',TourSwitchFrontier.orderFor_named D rs full]
      exact TourSwitchOddRing.cyclic_width D e p spec
    · rintro _ ⟨h,rfl⟩
      exact lower h

theorem matched_widths (m : ℕ) (yes : Bool) :
    let w:=word (matched m yes)
    (∀hint,TourSwitchHybrid.exponent (TourSwitchHybrid.measureWith hint w).value=side m) ∧
    IsLeast (Set.range (fun hint=>TourSwitchFrontier.widthAt hint (TourSwitchOddRing.size m) w)) (3*side m-1) := by
  unfold word
  rw [matched_matrix]
  exact geometry (TourSwitchOddRing.number m) (matchedBase m yes)

theorem matched_connected (m : ℕ) (yes : Bool) (i j : Fin (TourSwitchOddRing.size m)) :
    Relation.ReflTransGen (fun a b=>matrix (matched m yes) a b=true) i j := by
  rw [matched_matrix]
  exact TourSwitchOddRing.strongly_connected _ _ i j

end PhysicalPnp.TourSwitchTranslation
