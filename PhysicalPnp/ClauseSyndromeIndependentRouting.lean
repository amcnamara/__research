import PhysicalPnp.ClauseSyndromeIndependentSolver

/-! A public ring can exchange the ends of each sensor, reorder the sensors,
and reroute each auxiliary end to an arbitrary label before a single unknown
change of reading coordinates. Each sensor still offers its own original site.
The reader consumes only the resulting columns and the requested signal. -/
namespace PhysicalPnp.ClauseSyndrome.Independent.Routing

open scoped symmDiff

def cell (other : Fin n→Fin n) (flip : Fin n→Bool) (i : Fin n) : Cell n :=
  if flip i then ⟨{other i},{i}⟩ else ⟨{i},{other i}⟩

def take (flip : Fin n→Bool) (t : Signal n) (i : Fin n) : Choice :=
  if i∈t then (if flip i then .right else .left) else .off

private theorem local_read (other : Fin n→Fin n) (flip : Fin n→Bool) (t : Signal n) (i : Fin n) :
    (cell other flip i).read (take flip t i)=if i∈t then {i} else ∅ := by
  cases fl : flip i <;> by_cases yes : i∈t <;> simp [cell,take,fl,yes,Cell.read]

theorem aligned (other : Fin n→Fin n) (flip : Fin n→Bool) (order : List (Fin n)) :
    Axis.Aligned (order.map (cell other flip)) := by
  intro c hc
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hc
  cases fl : flip i <;> simp [cell,fl]

private theorem partial_read (other : Fin n→Fin n) (flip : Fin n→Bool) (t : Signal n)
    (order : List (Fin n)) (nd : order.Nodup) :
    reading (order.map (cell other flip)) (order.map (take flip t))=some (order.toFinset∩t) := by
  induction order with
  | nil=>simp [reading]
  | cons i is ih=>
    obtain ⟨fresh,rest⟩:=List.nodup_cons.mp nd
    simp only [List.map_cons,reading,ih rest,Option.map_some,List.toFinset_cons,local_read]
    apply congrArg some
    ext j
    by_cases hi : i∈t <;> by_cases hj : j=i <;> simp_all [Finset.mem_symmDiff]

theorem all (other : Fin n→Fin n) (flip : Fin n→Bool) (t : Signal n) (order : List (Fin n))
    (covers : order.Perm (List.finRange n)) : t∈outputs (order.map (cell other flip)) := by
  have full : order.toFinset=Finset.univ :=
    Finset.eq_univ_of_forall fun i=>List.mem_toFinset.mpr (covers.mem_iff.mpr (List.mem_finRange _))
  apply (reachable ..).mpr ⟨order.map (take flip t),?_⟩
  simpa [full] using partial_read other flip t order (covers.nodup_iff.mpr (List.nodup_finRange _))

/-- Neither the site permutation, rerouting map, rail orientations nor a left
inverse to the linear embedding is used as an input to `solve`. -/
theorem solve_iff (other : Fin n→Fin n) (flip : Fin n→Bool) (order : List (Fin n))
    (covers : order.Perm (List.finRange n)) (f : Signal n→Signal r) (zero : f ∅=∅)
    (add : ∀u v,f (u ∆ v)=f u ∆ f v) (inj : Function.Injective f) (t : Signal r) :
    (solve ((order.map (cell other flip)).map (Tile.liftCell f)) t).isSome=true ↔ ∃u,f u=t := by
  rw [complete _ (hidden_axes f zero add inj _ (aligned other flip order)),Tile.lifted_outputs f zero add,Finset.mem_image]
  exact ⟨fun ⟨u,_,h⟩=>⟨u,h⟩,fun ⟨u,h⟩=>⟨u,all other flip u order covers,h⟩⟩

end PhysicalPnp.ClauseSyndrome.Independent.Routing
