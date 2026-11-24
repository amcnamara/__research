import PhysicalPnp.TourSwitchBranchWork

/-! A successful successor vector also yields an ordinary tour in visit
order, using one indexed read per vertex. The final cursor certifies the
closing edge back to the starting vertex. -/
namespace PhysicalPnp.TourSwitchBranch
open Equiv Equiv.Perm TourSwitchMerge

def trip (v : Table n) (a : Fin n) : ℕ→Meter (List (Fin n) × Fin n)
  | 0=>⟨([],a),1⟩
  | k+1=>
    let rest:=trip v (v.get a) k
    ⟨(a::rest.value.1,rest.value.2),rest.work+3⟩

theorem trip_spec (p : Permutation n) (v : Table n) (stored : Stores v p) (a : Fin n) (k : ℕ) :
    (trip v a k).value=((List.range k).map (fun i=>(p^i) a),(p^k) a) := by
  induction k generalizing a with
  | zero=>simp [trip]
  | succ k ih=>
    simp only [trip,ih,stored a,List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,
      pow_succ,mul_apply,pow_zero,one_apply]

theorem trip_work (v : Table n) (a : Fin n) (k : ℕ) : (trip v a k).work=3*k+1 := by
  induction k generalizing a with
  | zero=>rfl
  | succ k ih=>simp only [trip,ih]; omega

theorem returned_trip (p : Permutation n) (large : List (Permutation n)) (small : List (Pair n))
    (w : Witness n) (found : solve p large small=some w) (a : Fin n) :
    (trip w.next a n).value.1.Nodup ∧ (∀j,j∈(trip w.next a n).value.1) ∧
      (trip w.next a n).value.2=a := by
  have valid:=sound p large small w found
  let q:=candidate p large w
  have all_ : q.IsCycleOn (Finset.univ : Finset (Fin n)) := by simpa [q] using valid.tour
  let sites:=(trip w.next a n).value.1
  have visit (j : Fin n) : j∈sites := by
    obtain ⟨i,small_i,hits⟩:=all_.exists_pow_eq (Finset.mem_univ a) (Finset.mem_univ j)
    change j∈(trip w.next a n).value.1
    rw [trip_spec q _ valid.stored]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by simpa using small_i),hits⟩
  have full : sites.toFinset=Finset.univ := Finset.eq_univ_of_forall (fun j=>List.mem_toFinset.mpr (visit j))
  have len : sites.length=n := by simp [sites,trip_spec q _ valid.stored]
  have count : sites.toFinset.card=sites.length := by simp [full,len]
  have different : sites.Nodup :=
    (Multiset.toFinset_card_eq_card_iff_nodup (m:=(sites : Multiset (Fin n)))).mp count
  refine ⟨different,visit,?_⟩
  rw [trip_spec q _ valid.stored]
  simpa using all_.pow_card_apply (Finset.mem_univ a)

end PhysicalPnp.TourSwitchBranch
