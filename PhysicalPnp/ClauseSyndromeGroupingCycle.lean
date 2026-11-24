import PhysicalPnp.ClauseSyndromeGrouping
import PhysicalPnp.ClauseSyndromeCycle

/-! The actual grouping pass on a ring, with arbitrary target syndrome. Its
minimum successful block width equals the entire ring size. -/
namespace PhysicalPnp.ClauseSyndrome.Grouping

open private addCalls split_perm from PhysicalPnp.ClauseSyndromeGrouping

def ring (n : ℕ) : Vector (Cell (n+1)) (n+1) := Vector.ofFn Cycle.cell

private theorem read_sites (n : ℕ) (is : List (Fin (n+1))) :
    is.map (ring n).get=is.map Cycle.cell := by simp [ring,Vector.get]

private theorem only_whole (n : ℕ) (is : List (Fin (n+1))) (sub : is.Sublist (List.finRange (n+1)))
    (pos : 0<is.length) : promotes (context (ring n) []) (is.map (ring n).get)=true ↔
      is=List.finRange (n+1) := by
  change promotes [] _=true ↔ _
  rw [empty_context,read_sites]
  constructor
  · intro good
    have nd := (List.nodup_finRange _).sublist sub
    have nonempty : is.toFinset.Nonempty := by
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil is (List.ne_nil_of_length_pos pos)
      exact ⟨a,List.mem_toFinset.mpr ha⟩
    have all_ : is.toFinset=Finset.univ := by
      apply Classical.byContradiction
      intro other
      obtain ⟨possible,missed⟩ := Cycle.missed_in_order is nd nonempty other
      exact missed (good possible)
    have sz := congrArg Finset.card all_
    apply sub.eq_of_length
    simpa only [List.toFinset_card_of_nodup nd,List.length_finRange,
      Finset.card_univ,Fintype.card_fin] using sz
  · rintro rfl s _
    exact Cycle.all_targets _

theorem ring_stalls (n k : ℕ) (short : k<n+1) :
    let p := discover (ring n) k
    p.rest=List.finRange (n+1) ∧ p.accepted=[] ∧
      p.tested=(candidates k (List.finRange (n+1))).length := by
  have absent : (trial (ring n) k (List.finRange _) []).value=none := by
    apply (trial_stuck ..).mpr
    rintro g ⟨sub,pos,lim⟩
    apply Bool.eq_false_iff.mpr
    intro good
    have eq := (only_whole n g sub pos).mp good
    simp only [eq,List.length_finRange] at lim
    omega
  have price := seek_all (fun g : List (Fin (n+1))=>promotes (context (ring n) []) (g.map (ring n).get))
    (candidates k (List.finRange _)) absent
  simpa only [discover,run,absent,true_and] using price

private theorem empty_run (cells : Vector (Cell r) n) (k fuel : ℕ) (prev) :
    (run cells k fuel [] prev).rest=[] ∧ (run cells k fuel [] prev).accepted=prev := by
  cases fuel <;> simp [run,trial,candidates,seek]

theorem ring_saturates (n k : ℕ) (wide : n+1≤k) :
    let p := discover (ring n) k
    p.rest=[] ∧ p.accepted=[List.finRange (n+1)] := by
  let xs := List.finRange (n+1)
  have full : promotes (context (ring n) []) (xs.map (ring n).get)=true :=
    (only_whole n xs (List.Sublist.refl _) (by simp [xs])).mpr rfl
  cases attempt : (trial (ring n) k xs []).value with
  | none=>
    have miss := (trial_stuck ..).mp attempt xs ⟨List.Sublist.refl _,by simp [xs],by simpa [xs] using wide⟩
    rw [full] at miss
    contradiction
  | some g=>
    obtain ⟨⟨sub,pos,_⟩,pass⟩ := trial_hit _ _ _ _ _ attempt
    obtain rfl : g=xs := (only_whole n g sub pos).mp pass
    have rest : xs.diff xs=[] := by
      have len := (split_perm (List.Sublist.refl xs)).length_eq
      simp only [List.length_append] at len
      exact List.length_eq_zero_iff.mp (by omega)
    change (run (ring n) k (n+1) xs []).rest=[] ∧ (run (ring n) k (n+1) xs []).accepted=[xs]
    simp only [run,attempt,addCalls,rest]
    exact empty_run (ring n) k n [xs]

theorem ring_threshold (n k : ℕ) : (discover (ring n) k).rest=[] ↔ n+1≤k := by
  constructor
  · intro empty
    by_contra! small
    have same := (ring_stalls n k small).1.symm.trans empty
    have len := congrArg List.length same
    simp at len
  · exact fun h=>(ring_saturates n k h).1

end PhysicalPnp.ClauseSyndrome.Grouping
