import PhysicalPnp.TourSwitchPairedDiscoveryRoots
import PhysicalPnp.TourSwitchPairedFrontier

/-! The public order uses whichever first block the scan finds. Rotating
all block numbers by the same amount preserves the matrix, so that order
has the same frontier bound under every renumbering of the vertices. -/
namespace PhysicalPnp.TourSwitchPairedDiscovery

open TourSwitchLaneIndex (Block)
open TourSwitchPaired (Vertex straight turn graph matrix)
open TourSwitchParse (Board Represents)
open private front back from PhysicalPnp.TourSwitchPairedGeometry

def shift (s : Block m) : Vertex m ≃ Vertex m where
  toFun u := (u.1,u.2.1,u.2.2+s)
  invFun u := (u.1,u.2.1,u.2.2-s)
  left_inv := by rintro ⟨l,a,i⟩; simp
  right_inv := by rintro ⟨l,a,i⟩; simp

private theorem shift_key (s : Block m) (u : Vertex m) :
    key (shift s u) = ((key u).1,(key u).2+s) := rfl

private theorem shift_turn (s : Block m) (u : Vertex m) :
    shift s (turn m u) = turn m (shift s u) := rfl

private theorem shift_straight (s : Block m) (u : Vertex m) :
    shift s (straight m u) = straight m (shift s u) := by
  obtain ⟨l,a,i⟩ := u
  fin_cases l
  · change shift s (straight m (0,a,i)) = straight m (0,a,i+s)
    rw [front,front]
    rfl
  · change shift s (straight m (1,a,i)) = straight m (1,a,i+s)
    rw [back,back]
    fin_cases a
    · rfl
    · rfl
    · change ((0,0,finRotate _ i+s) : Vertex m)=(0,0,finRotate _ (i+s))
      simp [finRotate_succ_apply,add_assoc,add_comm,add_left_comm]

theorem graph_shift (s : Block m) (u v : Vertex m) : graph m (shift s u) (shift s v) = graph m u v := by
  simp only [graph,←shift_straight,←shift_turn,(shift s).injective.eq_iff]

theorem matrix_shift (e : Fin n ≃ Vertex m) (s : Block m) : matrix (e.trans (shift s)) = matrix e :=
  funext fun u => funext fun v => graph_shift s (e u) (e v)

private theorem rotate_iter (i : Block m) (k : ℕ) : (finRotate (m+1))^[k] i = i + (k : Block m) := by
  induction k with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply',ih,finRotate_succ_apply,add_assoc]

private theorem at_pair (e : Fin n ≃ Vertex m) (start : Block m) (plan : List (Fin n × Fin n))
    (keys : plan.map (keyPair e) = (List.iterate (finRotate (m+1)) start (m+1)).map pairs)
    (i : Block m) : ∃ u v, plan[i.val]? = some (u,v) ∧
      key (e u) = (0,start+i) ∧ key (e v) = (1,start+i) := by
  have h := congrArg (fun rows => rows[i.val]?) keys
  change (plan.map (keyPair e))[i.val]? = ((List.iterate _ start (m+1)).map pairs)[i.val]? at h
  simp only [List.getElem?_map, List.getElem?_iterate _ _ _ _ i.isLt,rotate_iter,
    Fin.cast_val_eq_self, Option.map_some] at h
  cases eq : plan[i.val]? with
  | none => simp [eq] at h
  | some p =>
    obtain ⟨u,v⟩ := p
    rw [eq] at h
    have matched := Option.some.inj h
    exact ⟨u,v,rfl,congrArg Prod.fst matched,congrArg Prod.snd matched⟩

/-- Convert each chosen representative to its parser root. The traversal
reads a stored array of pairs in block order. -/
def flatten (B : Board (n+1)) (m : ℕ) (plan : List (Fin (n+1) × Fin (n+1))) : List (Fin (n+1)) :=
  let data := plan.toArray
  let dir := B.directory
  List.ofFn fun ev : TourSwitchPaired.Geometry.Event m =>
    let k := TourSwitchPaired.Geometry.eventKey m ev
    let p := (data[k.2.val]?).getD (0,0)
    dir.root (if k.1=0 then p.1 else p.2)

theorem flatten_shift (B : Board (n+1)) (e : Fin (n+1) ≃ Vertex m) (spec : Represents B (matrix e))
    (start : Block m) (plan : List (Fin (n+1) × Fin (n+1)))
    (keys : plan.map (keyPair e) = (List.iterate (finRotate (m+1)) start (m+1)).map pairs) :
    flatten B m plan = TourSwitchPaired.Geometry.order B.directory (e.trans (shift (-start))) := by
  let e' := e.trans (shift (-start))
  have spec' : Represents B (matrix e') := by rwa [matrix_shift]
  unfold flatten TourSwitchPaired.Geometry.order
  apply congrArg List.ofFn
  funext ev
  let k := TourSwitchPaired.Geometry.eventKey m ev
  obtain ⟨u,v,at_,hu,hv⟩ := at_pair e start plan keys k.2
  change B.directory.root (if k.1=0 then ((plan.toArray[k.2.val]?).getD (0,0)).1
    else ((plan.toArray[k.2.val]?).getD (0,0)).2) =
    B.directory.root (TourSwitchWeights.Paired.representative e' k)
  simp only [List.getElem?_toArray,at_,Option.getD_some]
  apply (directory_iff e' B spec' ..).2
  have hk : key (e (if k.1=0 then u else v)) = (k.1,start+k.2) := by
    by_cases h : k.1=0
    · simpa only [if_pos h,h] using hu
    · have h1 := (by decide : ∀ l : Fin 2,l≠0→l=1) _ h
      simpa only [if_neg h,h1] using hv
  change key (shift (-start) (e _)) = key (e' (TourSwitchWeights.Paired.representative e' k))
  rw [shift_key,hk]
  calc
    _ = k := by simp [add_assoc,add_left_comm,add_comm]
    _ = _ := (TourSwitchWeights.Paired.key_representative e' k).symm

def propose (B : Board (n+1)) (m : ℕ) (A : TourSwitchParse.Matrix (n+1)) :
    Option (List (Fin (n+1))) :=
  if m=0 then some B.directory.roots else (order (groups A) (m+1)).map (flatten B m)

private theorem ambient (past : TourSwitchFrontier.Region n) (gs : List (TourSwitchFrontier.Group n)) :
    TourSwitchFrontier.widthFrom past gs ≤ n := by
  induction gs generalizing past with
  | nil => simp [TourSwitchFrontier.widthFrom]
  | cons g gs ih =>
    apply max_le
    · simpa using (TourSwitchFrontier.bag past g gs).card_le_univ
    · exact ih _

/-- Neither the raw representatives nor their starting block are supplied.
The numbering in the hypothesis certifies the input family only. -/
theorem propose_seven (B : Board (n+1)) (e : Fin (n+1) ≃ Vertex m) (spec : Represents B (matrix e)) :
    ∃ rs, propose B m (matrix e) = some rs ∧ rs.Perm B.directory.roots ∧
      TourSwitchFrontier.width (TourSwitchFrontier.groups B.directory rs) ≤ 7 := by
  by_cases h : m=0
  · subst m
    refine ⟨_,by simp [propose],List.Perm.refl _,?_⟩
    have size := Fintype.card_congr e
    simp [Vertex,TourSwitchLaneIndex.Dot,Block] at size
    exact (ambient _ _).trans (by omega)
  · obtain ⟨start,plan,found,keys⟩ := recovered e (by omega)
    let e' := e.trans (shift (-start))
    have spec' : Represents B (matrix e') := by rwa [matrix_shift]
    refine ⟨_,?_,TourSwitchPaired.Geometry.order_perm B.directory e' spec',
      TourSwitchPaired.Geometry.width_seven B.directory e' spec'⟩
    simp only [propose,if_neg h,found,Option.map_some]
    exact congrArg some (flatten_shift B e spec start plan keys)

end PhysicalPnp.TourSwitchPairedDiscovery
