import PhysicalPnp.ClauseHunterMaximum
import PhysicalPnp.ClauseHunterSearch

/-! The stored numerical matrix is the actual pair table on the affine
candidate space, including duplicate row indices. The signed score is the
ambient count minus all single failures plus the selected overlaps. -/
namespace PhysicalPnp.ClauseHunter

open Std.Sat
open ClauseLocalAffine (Equation)
open ClauseFrontierFlatCount (affineCount failureCount space)
open ClauseFrontierForest (actual meet fails lower Plan volume fit)

theorem pair_get (q : ClauseFrontierForest.Query V) (rows : List V) (i j : Fin rows.length) :
    ((pairTable q rows).get i).get j=q [rows.get i,rows.get j] := by
  simp [pairTable,Vector.get]

private theorem symmetric (es : List (Equation n)) (a b : CNF.Clause (Fin n)) :
    failureCount es [a,b]=failureCount es [b,a] := by
  rw [ClauseFrontierForest.query_exact,ClauseFrontierForest.query_exact]
  simp only [actual,meet,Finset.inter_left_comm]

/-- The executable plan on indexed clause occurrences maximizes the retained
pair correction even among competing forests in arbitrary rooted orders. -/
theorem maximum_correction (es : List (Equation n)) (rows : CNF (Fin n))
    (comp : List (Link (Fin rows.length))) (ok : Legal comp)
    (number : (comp.map Prod.fst).Perm (List.finRange rows.length)) :
    let w := fun i j=>failureCount es [rows.get i,rows.get j]
    (comp.map (weight w)).sum ≤ ((planRows (failureCount es) rows).links.map
      (weight (fun a b=>failureCount es [a,b]))).sum := by
  let w := fun i j=>failureCount es [rows.get i,rows.get j]
  have result := maximum w (fun i j=>symmetric es _ _) (List.finRange rows.length) (List.nodup_finRange _)
    comp ok number
  have eq : (fun i j=>((pairTable (failureCount es) rows).get i).get j)=w := by
    funext i j; exact pair_get ..
  have rel (l : Link (Fin rows.length)) :
      weight (fun a b=>failureCount es [a,b]) (relink rows.get l)=weight w l := by
    obtain ⟨i,_|j⟩ := l <;> rfl
  simpa only [planRows,eq,List.map_map,Function.comp_def,rel] using result

def singles (q : ClauseFrontierForest.Query V) (ls : List (Link V)) := (ls.map fun a=>q [a.1]).sum

def correction (q : ClauseFrontierForest.Query V) (ls : List (Link V)) := (ls.map (weight (fun a b=>q [a,b]))).sum

/-- This integer represents the potentially negative certificate before
the nonnegative clipping used by the witness search. -/
def score (es : List (Equation n)) (ls : List (Link (CNF.Clause (Fin n)))) : ℤ :=
  (affineCount es : ℤ) - singles (failureCount es) ls + correction (failureCount es) ls

theorem corrected_volume (es : List (Equation n)) (ls : List (Link (CNF.Clause (Fin n)))) :
    volume (failureCount es) ls + correction (failureCount es) ls=singles (failureCount es) ls := by
  induction ls with
  | nil => simp [volume,correction,singles]
  | cons e ls ih =>
    rcases e with ⟨a,p⟩
    have incl (b : CNF.Clause (Fin n)) : failureCount es [a,b] ≤ failureCount es [a] := by
      rw [ClauseFrontierForest.query_exact,ClauseFrontierForest.query_exact]
      apply Finset.card_le_card
      intro x h
      simp only [meet,Finset.mem_inter] at h ⊢
      exact ⟨h.1,h.2.2⟩
    cases p with
    | none => simp [volume,correction,singles,weight] at ih ⊢; omega
    | some b =>
      have := incl b
      simp only [volume,correction,singles,weight,Option.elim_some,List.map_cons,List.sum_cons] at ih ⊢
      omega

theorem score_eq (es : List (Equation n)) (ls : List (Link (CNF.Clause (Fin n)))) :
    score es ls=(affineCount es:ℤ)-volume (failureCount es) ls := by
  have h := corrected_volume es ls
  unfold score
  omega

theorem score_lower (es : List (Equation n)) (P : Plan (CNF.Clause (Fin n))) :
    (score es P.links).toNat=lower P es := by rw [score_eq,lower]; omega

theorem score_split (es : List (Equation n)) (ls : List (Link (CNF.Clause (Fin n)))) (i : Fin n) :
    score (fit es i false) ls + score (fit es i true) ls = score es ls := by
  let L := space (fit es i false)
  let R := space (fit es i true)
  have both : L ∪ R=space es := by
    ext x; cases eq : x i <;> simp [L,R,ClauseFrontierForest.fit_space,eq]
  have dis : Disjoint L R := Finset.disjoint_left.mpr (fun x hx hy =>
    Bool.noConfusion ((ClauseFrontierForest.fit_pins es i false hx).symm.trans
      (ClauseFrontierForest.fit_pins es i true hy)))
  have size := Finset.card_union_of_disjoint dis
  have sums := ClauseFrontierForest.volume_split L R dis fails ls
  rw [both] at size sums
  simp only [score_eq,ClauseFrontierFlatCount.affineCount_eq,show ∀ e, failureCount (n:=n) e =
    actual (space e) fails from fun e => funext (ClauseFrontierForest.query_exact e)]
  change ((L.card:ℤ)-_)+((R.card:ℤ)-_)=_
  change volume (actual (space es) fails) ls=volume (actual L fails) ls+volume (actual R fails) ls at sums
  change ((L.card:ℤ)-volume (actual L fails) ls)+((R.card:ℤ)-volume (actual R fails) ls)=_
  omega

/-- A nonpositive optimized initial score rules out a positive certificate
from any other initial tree on those rows. -/
theorem alternative_score_le (es : List (Equation n)) (rows : CNF (Fin n))
    (comp : List (Link (Fin rows.length))) (ok : Legal comp)
    (number : (comp.map Prod.fst).Perm (List.finRange rows.length)) :
    score es (comp.map (relink rows.get)) ≤ score es (planRows (failureCount es) rows).links := by
  let q := failureCount es
  have h := maximum_correction es rows comp ok number
  have rel (l : Link (Fin rows.length)) :
      weight (fun a b=>q [a,b]) (relink rows.get l)=weight (fun i j=>q [rows.get i,rows.get j]) l := by
    obtain ⟨i,_|j⟩ := l <;> rfl
  have cor : correction q (comp.map (relink rows.get)) ≤ correction q (planRows q rows).links := by
    simpa only [correction,List.map_map,Function.comp_def,rel,q] using h
  have num := number.map rows.get
  rw [List.finRange_map_get] at num
  have names : ((comp.map (relink rows.get)).map Prod.fst).Perm rows := by
    simpa only [List.map_map,Function.comp_def,relink] using num
  have sums (ls : List (Link (CNF.Clause (Fin n)))) (perm : (ls.map Prod.fst).Perm rows) :
      singles q ls = (rows.map (fun a=>q [a])).sum := by
    simpa [singles,List.map_map,Function.comp_def] using (perm.map (fun a=>q [a])).sum_eq
  have left := sums _ names
  have right := sums _ (planRows_spec q rows).2
  change (affineCount es:ℤ)-singles q _+correction q _ ≤ (affineCount es:ℤ)-singles q _+correction q _
  change (affineCount es:ℤ) - singles q (comp.map (relink rows.get)) + correction q (comp.map (relink rows.get)) ≤
    (affineCount es:ℤ) - singles q (planRows q rows).links + correction q (planRows q rows).links
  rw [left,right]
  exact add_le_add_left (Int.ofNat_le.mpr cor) _

end PhysicalPnp.ClauseHunter
