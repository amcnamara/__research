import PhysicalPnp.IncidenceBagColorTwoThirdCore

/-! A designated pool contains all eligible members of the third color.
Both branches remove one live nomination. A positive branch is tried only on
a vertex in the residual obstruction compatible with the current third class. -/
namespace PhysicalPnp.IncidenceBag.Color.Third
open ClauseLocalAffineWork (Meter)

private def attempt (p : Meter (Option α)) (next : Unit→Meter (Option α)) : Meter (Option α) :=
  match p.value with
  | some _=>p
  | none=>let q:=next (); ⟨q.value,p.work+q.work⟩

private theorem attempt_found (p : Meter (Option α)) (q : Unit→Meter (Option α)) (x : α) :
    (attempt p q).value=some x ↔ p.value=some x ∨ (p.value=none ∧ (q ()).value=some x) := by
  cases h:p.value <;> simp [attempt,h]

private theorem attempt_yes (p : Meter (Option α)) (q : Unit→Meter (Option α)) :
    (attempt p q).value.isSome=true ↔ p.value.isSome=true ∨ (q ()).value.isSome=true := by
  cases h:p.value <;> simp [attempt,h]

private theorem attempt_work (p : Meter (Option α)) (q : Unit→Meter (Option α)) :
    (attempt p q).work ≤ p.work+(q ()).work := by cases h:p.value <;> simp [attempt,h]

private def pay (b : ℕ) (p : Meter α) : Meter α := ⟨p.value,b+p.work⟩

def pick (E : Edges n) (H A C : Sites n) : Option (Fin n) :=
  (List.finRange n).find? fun i=>decide (i∈C) && decide (i∈A) && free E (insert i H)

theorem pick_mem {E : Edges n} {H A C : Sites n} {i : Fin n} (chosen : pick E H A C=some i) :
    i∈C ∧ i∈A ∧ Free E (insert i H) := by
  have hit:=List.find?_some chosen
  simp only [Bool.and_eq_true,decide_eq_true_eq,free_iff] at hit
  tauto

def scanCost (n m : ℕ) := 40*(n+1)^2*(m+1)+8*(n+1)^2

def run (E : Edges n) (D : Sites n) : ℕ→Sites n→Sites n→Meter (Option (Packing n))
  | 0,H,_=>check E D H
  | k+1,H,A=>attempt (check E D H) fun _=>
    let cut:=core E (D\H)
    pay (cut.work+scanCost n E.length) <|
      match pick E H A cut.value with
      | none=>⟨none,1⟩
      | some i=>attempt (run E D k (insert i H) (A.erase i)) fun _=>run E D k H (A.erase i)

def Fits (E : Edges n) (D H A T : Sites n) := H⊆T ∧ T⊆H∪A ∧ Valid E D T

private theorem immediate (E : Edges n) (D H A : Sites n) (w : Packing n)
    (hit : (check E D H).value=some w) :
    Fits E D H A w.third ∧ Two.solve E (mask (D\w.third))=some w.rest := by
  obtain ⟨eq,valid,ok⟩:=check_sound E D H w hit
  rw [eq]
  exact ⟨⟨Finset.Subset.rfl,Finset.subset_union_left,valid⟩,ok⟩

private theorem widen_yes {E : Edges n} {D H A T : Sites n} {i : Fin n} (hi : i∈A)
    (hit : Fits E D (insert i H) (A.erase i) T) : Fits E D H A T := by
  obtain ⟨lo,up,ok⟩:=hit
  refine ⟨(Finset.subset_insert _ _).trans lo,fun j hj=>?_,ok⟩
  rcases Finset.mem_union.mp (up hj) with old|avail
  · rcases Finset.mem_insert.mp old with rfl|h
    · exact Finset.mem_union_right _ hi
    · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_erase.mp avail).2

private theorem widen_no {E : Edges n} {D H A T : Sites n} {i : Fin n}
    (hit : Fits E D H (A.erase i) T) : Fits E D H A T :=
  ⟨hit.1,hit.2.1.trans (Finset.union_subset_union_right (Finset.erase_subset ..)),hit.2.2⟩

theorem run_sound (E : Edges n) (D : Sites n) (k : ℕ) (H A : Sites n) (w : Packing n)
    (hit : (run E D k H A).value=some w) :
    Fits E D H A w.third ∧ Two.solve E (mask (D\w.third))=some w.rest := by
  induction k generalizing H A with
  | zero=>exact immediate E D H A w hit
  | succ k ih=>
    rcases (attempt_found ..).mp hit with yes|⟨_,no⟩
    · exact immediate E D H A w yes
    · dsimp only [pay] at no
      split at no
      next=>contradiction
      next i pick_=>
        rcases (attempt_found ..).mp no with yes|⟨_,back⟩
        · obtain ⟨f,ok⟩:=ih _ _ yes
          exact ⟨widen_yes (pick_mem pick_).2.1 f,ok⟩
        · obtain ⟨f,ok⟩:=ih _ _ back
          exact ⟨widen_no f,ok⟩

private theorem has_pick (E : Edges n) (D H A T : Sites n) (fit : Fits E D H A T)
    (bad : ¬Possible E (D\H)) :
    ∃i,pick E H A (core E (D\H)).value=some i := by
  let C:=(core E (D\H)).value
  obtain ⟨sub,notPossible,_⟩:=core_spec E (D\H) bad
  have intersection : ∃i∈C,i∈T := by
    by_contra! disjoint
    apply notPossible (possible_subset fit.2.2.2.2 ?_)
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (sub hi)).1,disjoint _ hi⟩
  obtain ⟨j,inC,inT⟩:=intersection
  have a : j∈A := (Finset.mem_union.mp (fit.2.1 inT)).resolve_left (Finset.mem_sdiff.mp (sub inC)).2
  have independent:=free_subset fit.2.2.2.1 (Finset.insert_subset inT fit.1)
  cases q:pick E H A C with
  | some i=>exact ⟨i,rfl⟩
  | none=>
    have notHit:=(List.find?_eq_none.mp q) j (List.mem_finRange j)
    simp [inC,a,(free_iff ..).mpr independent] at notHit

private theorem restrict_yes {E : Edges n} {D H A T : Sites n} {i : Fin n} (hi : i∈T)
    (fit : Fits E D H A T) : Fits E D (insert i H) (A.erase i) T := by
  refine ⟨Finset.insert_subset hi fit.1,fun j hj=>?_,fit.2.2⟩
  by_cases e:j=i
  · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (.inl e))
  · rcases Finset.mem_union.mp (fit.2.1 hj) with h|a
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e,a⟩)

private theorem restrict_no {E : Edges n} {D H A T : Sites n} {i : Fin n} (hi : i∉T)
    (fit : Fits E D H A T) : Fits E D H (A.erase i) T := by
  refine ⟨fit.1,fun j hj=>?_,fit.2.2⟩
  rcases Finset.mem_union.mp (fit.2.1 hj) with h|a
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨fun eq=>hi (eq ▸ hj),a⟩)

theorem run_complete (E : Edges n) (D : Sites n) (k : ℕ) (H A T : Sites n) (enough : A.card≤k)
    (fit : Fits E D H A T) : (run E D k H A).value.isSome=true := by
  induction k generalizing H A with
  | zero=>
    have empty : A=∅ := Finset.card_eq_zero.mp (by omega)
    have eq : H=T := Finset.Subset.antisymm fit.1 (by simpa [empty] using fit.2.1)
    exact (check_iff ..).mpr (eq ▸ fit.2.2)
  | succ k ih=>
    apply (attempt_yes ..).mpr
    by_cases win : Valid E D H
    · exact .inl ((check_iff ..).mpr win)
    · right
      have bad : ¬Possible E (D\H) := fun ok=>win ⟨fit.1.trans fit.2.2.1,free_subset fit.2.2.2.1 fit.1,ok⟩
      obtain ⟨i,picked⟩:=has_pick E D H A T fit bad
      dsimp only [pay]; rw [picked]
      apply (attempt_yes ..).mpr
      have member:=(pick_mem picked).2.1
      have smaller : (A.erase i).card≤k := by
        have h:=Finset.card_erase_add_one member; omega
      by_cases take : i∈T
      · exact .inl (ih _ _ smaller (restrict_yes take fit))
      · exact .inr (ih _ _ smaller (restrict_no take fit))

/-- Empty and repeated raw nominations are allowed after taking their finite set. -/
def search (E : Edges n) (d : Vector Bool n) (pool : Sites n) :=
  pay (8*(n+1)^2) (run E (wanted d) pool.card ∅ pool)

theorem search_iff (E : Edges n) (d : Vector Bool n) (pool : Sites n) :
    (search E d pool).value.isSome=true ↔ ∃T⊆pool,Valid E (wanted d) T := by
  constructor
  · intro win; obtain ⟨w,hit⟩:=Option.isSome_iff_exists.mp win
    have good:=(run_sound E (wanted d) pool.card ∅ pool w hit).1
    exact ⟨w.third,by simpa using good.2.1,good.2.2⟩
  · rintro ⟨T,sub,ok⟩
    exact run_complete E (wanted d) pool.card ∅ pool T (Nat.le_refl _) ⟨Finset.empty_subset _,by simpa using sub,ok⟩

theorem search_sound (E : Edges n) (d : Vector Bool n) (pool : Sites n) (w : Packing n)
    (hit : (search E d pool).value=some w) :
    w.third⊆pool ∧ Valid E (wanted d) w.third ∧ Two.solve E (mask (wanted d\w.third))=some w.rest := by
  obtain ⟨f,eq⟩:=run_sound E (wanted d) pool.card ∅ pool w hit
  exact ⟨by simpa using f.2.1,f.2.2,eq⟩

/-- All three returned classes are independent on the original graph, and
their bitwise union is exactly the original demand. -/
theorem classes (E : Edges n) (d : Vector Bool n) (pool : Sites n) (w : Packing n)
    (hit : (search E d pool).value=some w) :
    Independent E (mask w.third).get ∧ Independent E w.rest.first.get ∧ Independent E w.rest.second.get ∧
    mergeBits (mask w.third).get (mergeBits w.rest.first.get w.rest.second.get)=d.get := by
  obtain ⟨_,good,fit⟩:=search_sound E d pool w hit
  obtain ⟨_,first,second,union_,_⟩:=Two.sound _ _ _ fit
  refine ⟨(free_independent ..).mpr good.2.1,first,second,?_⟩
  rw [union_]
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [mergeBits,Bool.or_eq_true,mask_on,Finset.mem_sdiff,mem_wanted]
  by_cases member:i∈w.third
  · exact ⟨fun _=>(mem_wanted ..).mp (good.1 member),fun _=>.inl member⟩
  · tauto

theorem unrestricted (E : Edges n) (d : Vector Bool n) :
    (search E d Finset.univ).value.isSome=true ↔ (nilBits,d.get)∈(layers E 3).table := by
  rw [←wanted_bits d,three_iff,search_iff]
  simp [wanted_bits]

def nodeCount : ℕ→ℕ
  | 0=>1
  | k+1=>1+2*nodeCount k

theorem node_count (k : ℕ) : nodeCount k+1=2^(k+1) := by
  induction k with
  | zero=>decide
  | succ k ih=>rw [nodeCount,pow_succ _ (k+1),←ih]; omega

def nodeBudget (n m : ℕ) :=
  16*(n+1)*(n+m+1)+Two.budget n m+
  (1+n*(Two.budget n m+8*(n+1)^2))+scanCost n m+1

theorem run_work (E : Edges n) (D : Sites n) (k : ℕ) (H A : Sites n) :
    (run E D k H A).work≤nodeCount k*nodeBudget n E.length := by
  induction k generalizing H A with
  | zero=>
    have base:=check_work E D H
    simp only [run,nodeCount,one_mul,nodeBudget]; omega
  | succ k ih=>
    have base:=check_work E D H
    have cut:=core_work E (D\H)
    have eq:nodeCount (k+1)*nodeBudget n E.length=nodeBudget n E.length+2*(nodeCount k*nodeBudget n E.length) := by
      rw [nodeCount]; ring
    rw [eq]
    apply (attempt_work ..).trans
    dsimp only [pay]
    cases h:pick E H A (core E (D\H)).value with
    | none=>
      dsimp only
      have per : (check E D H).work+((core E (D\H)).work+scanCost n E.length+1)≤nodeBudget n E.length := by
        unfold nodeBudget; omega
      omega
    | some i=>
      have kids:=attempt_work (run E D k (insert i H) (A.erase i)) (fun _=>run E D k H (A.erase i))
      have l:=ih (insert i H) (A.erase i)
      have r:=ih H (A.erase i)
      have per : (check E D H).work+((core E (D\H)).work+scanCost n E.length)≤nodeBudget n E.length := by
        unfold nodeBudget; omega
      dsimp only at kids ⊢
      omega

theorem node_polynomial (n m : ℕ) : nodeBudget n m≤1400*(n+m+1)^5 := by
  unfold nodeBudget scanCost Two.budget ClauseLocalAffineWork.gaussianBound ClauseLocalAffineWork.pivotBound
  ring_nf
  omega

/-- Work in the indexed model, including all failed nodes, demand builds,
compatibility scans, Gaussian calls, and reconstruction of the three classes. -/
theorem search_work (E : Edges n) (d : Vector Bool n) (pool : Sites n) :
    (search E d pool).work≤8*(n+1)^2+(2^(pool.card+1)-1)*(1400*(n+E.length+1)^5) := by
  have cap:=run_work E (wanted d) pool.card ∅ pool
  have count:=node_count pool.card
  have eq : nodeCount pool.card=2^(pool.card+1)-1 := by omega
  exact Nat.add_le_add_left (cap.trans (Nat.mul_le_mul (Nat.le_of_eq eq) (node_polynomial n _))) _

end PhysicalPnp.IncidenceBag.Color.Third
