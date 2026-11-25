import PhysicalPnp.IncidenceBagColorTwoThirdSearch

/-! An include-first search with a pool which is itself a valid third class
never calls its exclusion continuation. Its meter is exactly the sum along
the successful chain, including every core computation on that chain. -/
namespace PhysicalPnp.IncidenceBag.Color.PoolExact

open Third
open private attempt pay has_pick restrict_yes from PhysicalPnp.IncidenceBagColorTwoThirdSearch

/-- The list records the actual nominations inserted by the original search.
It ends as soon as the current class passes, including at fuel zero. -/
inductive Route (E : Edges n) (D : Sites n) :
    ℕ→Sites n→Sites n→List (Fin n)→Packing n→Prop where
  | stop {k H A w} (ok : (check E D H).value=some w) : Route E D k H A [] w
  | take {k H A i vs w} (again_ : (check E D H).value=none)
      (next : pick E H A (core E (D\H)).value=some i)
      (tail : Route E D k (insert i H) (A.erase i) vs w) : Route E D (k+1) H A (i::vs) w

def charge (E : Edges n) (D : Sites n) : Sites n→List (Fin n)→ℕ
  | H,[] => (check E D H).work
  | H,i::vs => (check E D H).work+((core E (D\H)).work+scanCost n E.length+charge E D (insert i H) vs)

/-- The actual output and exact charge agree with this one path. In particular
the excluded branch contributes zero work at every listed nomination. -/
theorem Route.realizes {E : Edges n} {D H A : Sites n} {k vs w} (r : Route E D k H A vs w) :
    (Third.run E D k H A).value=some w ∧ (Third.run E D k H A).work=charge E D H vs := by
  induction r with
  | @stop k H A w ok=>cases k <;> simp [Third.run,attempt,ok,charge]
  | take again_ next _ ih=>
    obtain ⟨hit,work⟩:=ih
    simp [Third.run,attempt,pay,again_,next,hit,work,charge]

theorem Route.length {E : Edges n} {D H A : Sites n} {k vs w} (r : Route E D k H A vs w) :
    vs.length≤A.card := by
  induction r with
  | stop=>simp
  | take _ chosen _ ih=>
    have eq:=Finset.card_erase_add_one (pick_mem chosen).2.1
    simp only [List.length_cons]; omega

theorem Route.output {E : Edges n} {D H A : Sites n} {k vs w} (r : Route E D k H A vs w) :
    w.third=H∪vs.toFinset := by
  induction r with
  | stop hit=>simpa using (check_sound _ _ _ _ hit).1
  | take again_ next tail ih=>
    rw [ih]
    ext u
    simp only [Finset.mem_union,Finset.mem_insert,List.toFinset_cons]
    tauto

/-- Every eligible bit of A lies in the valid target T. The input invariant
does not require H and A to be disjoint. -/
theorem realizes_target (E : Edges n) (D : Sites n) (k : ℕ) (H A T : Sites n)
    (enough : A.card≤k) (fit : Fits E D H A T) (exactPool : A⊆T) :
    ∃vs w,Route E D k H A vs w := by
  induction k generalizing H A with
  | zero=>
    obtain ⟨w,ok⟩:=Option.isSome_iff_exists.mp (run_complete E D 0 H A T enough fit)
    exact ⟨[],w,.stop ok⟩
  | succ k ih=>
    cases ok:(check E D H).value with
    | some w=>exact ⟨[],w,.stop ok⟩
    | none=>
      have miss : ¬Possible E (D\H) := by
        intro possible
        have pass:=(check_iff ..).mpr ⟨fit.1.trans fit.2.2.1,free_subset fit.2.2.2.1 fit.1,possible⟩
        rw [ok] at pass; contradiction
      obtain ⟨i,next⟩:=has_pick E D H A T fit miss
      have member:=(pick_mem next).2.1
      have size:=Finset.card_erase_add_one member
      obtain ⟨vs,w,rest⟩:=ih (insert i H) (A.erase i) (by omega)
        (restrict_yes (exactPool member) fit) ((Finset.erase_subset ..).trans exactPool)
      exact ⟨i::vs,w,.take ok next rest⟩

theorem charge_bound (E : Edges n) (D H : Sites n) (vs : List (Fin n)) :
    charge E D H vs≤(vs.length+1)*nodeBudget n E.length := by
  induction vs generalizing H with
  | nil=>
    have check_:=check_work E D H
    simp only [charge,List.length_nil,Nat.zero_add,one_mul,nodeBudget]
    omega
  | cons i vs ih=>
    have old:=ih (insert i H)
    have checked:=check_work E D H
    have cut:=core_work E (D\H)
    have common : (check E D H).work+((core E (D\H)).work+scanCost n E.length)≤nodeBudget n E.length := by
      unfold nodeBudget; omega
    rw [charge,List.length_cons,Nat.succ_mul (vs.length+1)]
    omega

theorem search_route (E : Edges n) (d : Vector Bool n) (pool : Sites n) (good : Valid E (wanted d) pool) :
    ∃vs w,Route E (wanted d) pool.card ∅ pool vs w ∧ (Third.search E d pool).value=some w ∧
      (Third.search E d pool).work=8*(n+1)^2+charge E (wanted d) ∅ vs ∧ vs.length≤pool.card := by
  obtain ⟨vs,w,path⟩:=realizes_target E (wanted d) pool.card ∅ pool pool (le_refl _)
    ⟨Finset.empty_subset _,by simp,good⟩ Finset.Subset.rfl
  exact ⟨vs,w,path,path.realizes.1,congrArg (8*(n+1)^2+·) path.realizes.2,path.length⟩

/-- Includes the setup and all visited nodes in exactly the same indexed
meter as the unrestricted reader. It can stop with a proper subset of pool. -/
theorem search_work (E : Edges n) (d : Vector Bool n) (pool : Sites n) (good : Valid E (wanted d) pool) :
    (Third.search E d pool).value.isSome=true ∧ (Third.search E d pool).work≤
      8*(n+1)^2+(pool.card+1)*(1400*(n+E.length+1)^5) := by
  obtain ⟨vs,w,_,hit,total,size⟩:=search_route E d pool good
  refine ⟨by rw [hit]; rfl,?_⟩
  rw [total]
  exact Nat.add_le_add_left ((charge_bound ..).trans (Nat.mul_le_mul (Nat.succ_le_succ size) (node_polynomial ..))) _

end PhysicalPnp.IncidenceBag.Color.PoolExact
