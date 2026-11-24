import PhysicalPnp.TourSwitchRingAffineBackend

/-! Materialize the two numbered target arrays for every observed layer
starting at a chosen raw vertex. A returned flag list writes one ordinary
destination per source and the verifier checks it against the input bytes. -/
namespace PhysicalPnp.TourSwitchRingDiscovery
open TourSwitchTranslation (Lane)
open TourSwitchMerge (Table)
open TourSwitchTranslationExceptional (Witness)

def rootVector (o : Layout n) (r : Fin n) (b : ℕ) : Vector (Fin n) (b+1) :=
  ⟨(List.iterate o.next r (b+1)).toArray,by simp⟩

theorem rootVector_get (o : Layout n) (r : Fin n) (j : Fin (b+1)) :
    (rootVector o r b).get j = o.next^[j.val] r := by
  change (List.iterate o.next r (b+1)).toArray[j.val]=_
  rw [List.getElem_toArray]
  exact List.getElem_iterate ..

def assemble (o : Layout n) (rs : Vector (Fin n) (b+1)) (s : ℕ) :
    Vector (Table (s+1) × Table (s+1)) (b+1) :=
  Vector.ofFn (fun i => let t := tables o (rs.get i) (rs.get (finRotate _ i)) s; (t false,t true))

def asBank (v : Vector (Table (s+1) × Table (s+1)) (b+1)) : Bank b s :=
  fun i f => if f then (v.get i).2 else (v.get i).1

theorem assembled (o : Layout n) (rs : Vector (Fin n) (b+1)) (s : ℕ) (j : Fin (b+1)) :
    asBank (assemble o rs s) j = tables o (rs.get j) (rs.get (finRotate _ j)) s := by
  funext f
  cases f <;> simp [asBank,assemble,Vector.get]

def output (o : Layout n) (rs : Vector (Fin n) (b+1)) (w : Witness) : List ℕ :=
  let fs := (w.1::w.2).toArray
  let roots := rs.toList
  let choices := Vector.ofFn (fun j : Fin n => fs[roots.idxOf j]?.getD false)
  List.ofFn fun i : Fin n => (o.arrow (choices.get (o.owner.get i)) i).val

private theorem index_flag (w : Witness) (i : Fin (b+1)) :
    (w.1::w.2).toArray[i.val]?.getD false = useFlags w i := by
  induction i using Fin.cases with
  | zero => simp [useFlags]
  | succ j => simp [useFlags,TourSwitchTranslation.flags,Fin.val_succ]

theorem output_at (o : Layout n) (rs : Vector (Fin n) (b+1)) (w : Witness)
    (nd : rs.toList.Nodup) (i : Fin n) (j : Fin (b+1)) (hr : o.owner.get i=rs.get j) :
    (output o rs w)[i.val]?=some (o.arrow (useFlags w j) i).val := by
  have hj : j.val<rs.toList.length := by simp
  have pos : rs.toList.idxOf (rs.get j)=j.val := by simpa [Vector.get] using List.idxOf_getElem nd j.val hj
  have cell {v : ℕ} (g : Fin v → Bool) (i : Fin v) : (Vector.ofFn g).get i=g i := by simp [Vector.get]
  change (List.ofFn _)[i.val]? = _
  rw [List.getElem?_ofFn,dif_pos i.isLt]
  simp only [cell,hr,pos,index_flag]

def trial (w : Word) (o : Layout n) (r : Fin n) (b s : ℕ) : Option (List ℕ) :=
  let rs := rootVector o r b
  let t := asBank (assemble o rs s)
  ((backend t).map (output o rs)).filter (TourSwitchRawBranch.verify w)

def searchLayout (w : Word) (o : Layout n) : Option (List ℕ) :=
  let b := o.layers.length-1
  o.layers.findSome? (fun r => trial w o r b ((o.members r).card-1))

def solve (w : Word) : Option (List ℕ) := (read w).bind (searchLayout w)

theorem solve_verified (w : Word) (ans : List ℕ) (hit : solve w=some ans) :
    TourSwitchRawBranch.verify w ans=true := by
  obtain ⟨o,_,found⟩ := Option.bind_eq_some.mp hit
  obtain ⟨_,_,_,_,some_,_⟩ := List.findSome?_eq_some_iff.mp found
  exact (Option.filter_eq_some.mp some_).2

end PhysicalPnp.TourSwitchRingDiscovery
