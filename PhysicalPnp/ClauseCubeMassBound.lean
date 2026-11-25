import PhysicalPnp.ClauseCubeMass

/-! The table contains a single nonzero integer per live key. Any public
family closed under the consistent intersections bounds every intermediate
layer. Integer coefficients have signed bit width linear in the row count. -/
namespace PhysicalPnp.ClauseCubeMass

open Std.Sat
def keys (T : Table n) := T.map Prod.fst

def Good (allowed : Key n→Prop) (T : Table n) : Prop :=
  (keys T).Nodup ∧ ∀p∈T,allowed p.1 ∧ p.2≠0

private theorem keys_put (s : Key n) (z : ℤ) (T : Table n) {u : Key n} (hit : u∈keys (put s z T)) :
    u=s ∨ u∈keys T := by
  induction T with
  | nil=>
    by_cases hz:z=0
    · simp [put,keys,hz] at hit
    · simp [put,keys,hz] at hit;exact .inl hit
  | cons p ts ih=>
    obtain ⟨t,w⟩:=p
    by_cases eq:t=s
    · subst t;by_cases cancel:w+z=0 <;> simp [put,keys,cancel] at hit ⊢ <;> tauto
    · simp only [put,if_neg eq,keys,List.map_cons,List.mem_cons] at hit ⊢
      rcases hit with rfl|old
      · exact .inr (.inl rfl)
      · rcases ih old with h|h
        · exact .inl h
        · exact .inr (.inr h)

theorem put_good (allowed : Key n→Prop) (s : Key n) (ok : allowed s) (z : ℤ) (T : Table n)
    (good : Good allowed T) : Good allowed (put s z T) := by
  induction T with
  | nil=>by_cases hz:z=0 <;> simp [put,Good,keys,hz,ok]
  | cons p ts ih=>
    obtain ⟨t,w⟩:=p
    have tail : Good allowed ts:=⟨(List.nodup_cons.mp good.1).2,fun q h=>good.2 q (List.mem_cons_of_mem _ h)⟩
    have original:=good.2 (t,w) List.mem_cons_self
    have absent:= (List.nodup_cons.mp good.1).1
    by_cases same:t=s
    · subst t;by_cases canceled:w+z=0
      · simpa [put,canceled] using tail
      · rw [put,if_pos rfl,if_neg canceled]
        refine ⟨List.nodup_cons.mpr ⟨absent,tail.1⟩,?_⟩
        intro q h
        rcases List.mem_cons.mp h with rfl|ht
        · exact ⟨ok,canceled⟩
        · exact tail.2 _ ht
    · rw [put,if_neg same]
      have next_:=ih tail
      refine ⟨List.nodup_cons.mpr ⟨fun h=>(keys_put s z _ h).elim same absent,next_.1⟩,?_⟩
      intro q h
      rcases List.mem_cons.mp h with rfl|ht
      · exact original
      · exact next_.2 _ ht

private theorem subtract_good (allowed : Key n→Prop) (veto : Key n) (T acc : Table n)
    (within : ∀p∈T,Consistent (p.1∪veto)→allowed (p.1∪veto)) (base_ : Good allowed acc) :
    Good allowed (subtractInto veto T acc) := by
  induction T generalizing acc with
  | nil=>exact base_
  | cons p ts ih=>
    obtain ⟨s,z⟩:=p
    apply ih _ (fun q h=>within q (List.mem_cons_of_mem _ h))
    by_cases ok:Consistent (s∪veto)
    · simp only [if_pos ok];exact put_good _ _ (within (s,z) List.mem_cons_self ok) _ _ base_
    · simpa only [if_neg ok] using base_

/-- Public carriers need contain only consistent extensions that can
actually be inserted. The root key is the unconstrained cube. -/
def Closed (F : Formula n) (allowed : Key n→Prop) : Prop :=
  allowed ∅ ∧ ∀c∈F,∀s,allowed s→Consistent (s∪c.toFinset)→allowed (s∪c.toFinset)

theorem step_good (allowed : Key n→Prop) (T : Table n) (c : CNF.Clause (Fin n)) (good : Good allowed T)
    (closed : ∀s,allowed s→Consistent (s∪c.toFinset)→allowed (s∪c.toFinset)) :
    Good allowed (step T c) :=
  subtract_good _ _ _ _ (fun p hp=>closed p.1 (good.2 p hp).1) good

theorem fold_good (allowed : Key n→Prop) (F : Formula n) (T : Table n) (good : Good allowed T)
    (next_ : ∀c∈F,∀s,allowed s→Consistent (s∪c.toFinset)→allowed (s∪c.toFinset)) :
    Good allowed (F.foldl step T) := by
  induction F generalizing T with
  | nil=>exact good
  | cons c cs ih=>exact ih _ (step_good _ T c good (next_ c List.mem_cons_self)) (fun q h=>next_ q (List.mem_cons_of_mem _ h))

theorem table_good (F : Formula n) (allowed : Key n→Prop) (closed : Closed F allowed) :
    Good allowed (table F) := by
  apply fold_good allowed F (initial n) _ closed.2
  simp [Good,initial,keys,closed.1]

theorem reduced (F : Formula n) : Good Consistent (table F) :=
  table_good F Consistent ⟨by simp [Consistent],fun _ _ _ _ h=>h⟩

theorem good_size (U : Finset (Key n)) (T : Table n) (good : Good (·∈U) T) : T.length≤U.card := by
  have sub : (keys T).toFinset⊆U := by
    intro u hu;obtain ⟨p,h,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hu)
    exact (good.2 p h).1
  have le_:=Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup good.1] at le_
  simpa only [keys,List.length_map] using le_

theorem size (F : Formula n) (U : Finset (Key n)) (closed : Closed F (·∈U)) :
    (table F).length≤U.card := good_size U (table F) (table_good F _ closed)

theorem prefix_size (F : Formula n) (U : Finset (Key n)) (closed : Closed F (·∈U)) (j : ℕ) :
    (table (F.take j)).length≤U.card := size _ U ⟨closed.1,fun c hc=>closed.2 c (List.mem_of_mem_take hc)⟩

def weight (T : Table n) := (T.map (fun p=>p.2.natAbs)).sum

private theorem put_weight (s : Key n) (z : ℤ) (T : Table n) :
    weight (put s z T)≤weight T+z.natAbs := by
  induction T with
  | nil=>by_cases zero:z=0 <;> simp [put,zero,weight]
  | cons p ts ih=>
    obtain ⟨t,w⟩:=p
    by_cases same:t=s
    · subst t;by_cases cancel:w+z=0
      · simp [put,cancel,weight];omega
      · simp [put,cancel,weight];have:=Int.natAbs_add_le w z;omega
    · simp only [put,if_neg same,weight,List.map_cons,List.sum_cons] at ih ⊢;omega

private theorem subtract_weight (veto : Key n) (T acc : Table n) :
    weight (subtractInto veto T acc)≤weight acc+weight T := by
  induction T generalizing acc with
  | nil=>simp [subtractInto,weight]
  | cons p ts ih=>
    obtain ⟨s,z⟩:=p
    simp only [subtractInto];split
    · apply (ih _).trans
      have h:=put_weight (s∪veto) (-z) acc
      simp only [Int.natAbs_neg] at h
      change _≤weight acc+(z.natAbs+weight ts);omega
    · apply (ih _).trans
      change _≤weight acc+(z.natAbs+weight ts);omega

theorem coefficient_budget (F : Formula n) : weight (table F)≤2^F.length := by
  have cap (l : Formula n) (T : Table n) : weight (l.foldl step T)≤weight T*2^l.length := by
    induction l generalizing T with
    | nil=>simp
    | cons c cs ih=>
      apply (ih _).trans
      have w : weight (step T c)≤2*weight T:=by simpa [step,two_mul] using subtract_weight c.toFinset T T
      have h:=Nat.mul_le_mul_right (2^cs.length) w
      simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h
  simpa [table,initial,weight] using cap F (initial n)

end PhysicalPnp.ClauseCubeMass
