import PhysicalPnp.TourSwitchTranslationGraph

/-! Every genuinely two-choice layer with a generating relative shift adds
at least one reachable residue until all lanes are represented. In particular
a ring of sufficiently many purely rotational free layers must admit a tour.
A reflected lap can still fail on all histories even when every offset occurs. -/
namespace PhysicalPnp.TourSwitchTranslation

def translate (k : Lane s) (t : Finset (Lane s)) := t.map (Equiv.addRight k).toEmbedding

@[simp] theorem translate_card (k : Lane s) (t : Finset (Lane s)) : (translate k t).card=t.card := by
  simp [translate]

theorem mem_translate (j k : Lane s) (t : Finset (Lane s)) : j∈translate k t ↔ j-k∈t := by
  constructor
  · intro h
    obtain ⟨a,ha,eq⟩ := Finset.mem_map.mp h
    change a+k=j at eq
    simpa [←eq] using ha
  · intro h
    exact Finset.mem_map.mpr ⟨j-k,h,by change j-k+k=j; abel⟩

theorem union_grows (t : Finset (Lane s)) (start : t.Nonempty) (a b : Lane s)
    (unit : inverseTest (b-a)=true) :
    min (s+1) (t.card+1) ≤ (translate a t ∪ translate b t).card := by
  let u := translate a t ∪ translate b t
  change _≤u.card
  by_contra! small
  have le : u.card≤t.card := by omega
  have inclusion : translate a t ⊆ u := Finset.subset_union_left
  have equality : translate a t=u := Finset.eq_of_subset_of_card_le inclusion (by simpa using le)
  have advance (j : Lane s) (hj : j∈t) : j+(b-a)∈t := by
    have mem : j+b∈u := Finset.mem_union_right _ ((mem_translate ..).2 (by simpa using hj))
    rw [←equality] at mem
    have next := (mem_translate ..).1 mem
    simpa [sub_eq_add_neg,add_assoc] using next
  obtain ⟨i,hi⟩ := start
  have run (k : ℕ) : ((Motion.perm ⟨false,b-a⟩)^k) i∈t := by
    induction k with
    | zero => exact hi
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply]; exact advance _ ih
  have full : t=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    obtain ⟨k,_,eq⟩ := ((rotation_iff _).2 unit).2 (Set.mem_univ i) (Set.mem_univ j) |>.exists_pow_eq'
    exact eq ▸ run k
  have card : t.card=s+1 := by simp [full,Lane]
  have big : t.card≤u.card := by simpa using Finset.card_le_card inclusion
  omega

def states (cs : List (Layer s)) : Finset (Lane s) := Finset.univ.filter fun r => ((table cs).get r).isSome

@[simp] theorem mem_states (cs : List (Layer s)) (r : Lane s) :
    r∈states cs ↔ ((table cs).get r).isSome=true := by simp [states]

theorem states_nil (s : ℕ) : states ([] : List (Layer s))={0} := by
  ext i
  by_cases h : i=0 <;> simp [h]

theorem states_cons (c : Layer s) (cs : List (Layer s)) : states (c::cs) =
    translate (signed (table cs).negative c.first) (states cs) ∪
    translate (signed (table cs).negative c.second) (states cs) := by
  ext i
  simp only [mem_states,table_cons_get,Finset.mem_union,mem_translate]
  cases x : (table cs).get (previous (table cs) c false i) <;>
    cases y : (table cs).get (previous (table cs) c true i) <;>
      simp only [previous,Layer.pick,Bool.false_eq_true,↓reduceIte] at x y <;>
      simp [entry,previous,Layer.pick,x,y]

private theorem generator (c : Layer s) (f : Bool) (ne : c.first ≠ c.second) (ok : linked c=true) :
    inverseTest (signed f c.second-signed f c.first)=true := by
  have inv : IsUnit (delta c) := (inverse_iff _).1 (by simpa [linked,ne] using ok)
  obtain ⟨p,a,b⟩ := c
  rw [inverse_iff]
  have respect (d : Bool) (v : Lane s) : IsUnit (signed d v) ↔ IsUnit v := by
    cases d <;> simp [signed]
  have orig := (respect p (b-a)).mp inv
  cases f
  · exact orig
  · change IsUnit (-b - -a)
    rw [show -b - -a = -(b-a) by abel]
    exact (respect true (b-a)).2 orig

theorem state_count (cs : List (Layer s)) (free : ∀c∈cs,c.first≠c.second ∧ linked c=true) :
    min (s+1) (cs.length+1) ≤ (states cs).card := by
  induction cs with
  | nil => simp [states_nil]
  | cons c cs ih =>
    have old := ih (fun l hl=>free l (List.mem_cons_of_mem _ hl))
    have positive : 0<(states cs).card := by omega
    obtain ⟨ne,ok⟩ := free c List.mem_cons_self
    have inc := union_grows (states cs) (Finset.card_pos.mp positive) _ _ (generator c (table cs).negative ne ok)
    rw [states_cons]
    simp only [List.length_cons]
    omega

theorem saturated (cs : List (Layer s)) (free : ∀c∈cs,c.first≠c.second ∧ linked c=true) (many : s≤cs.length) :
    states cs=Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  simpa [Lane,Nat.min_eq_left (Nat.succ_le_succ many)] using state_count cs free

theorem full_turn (cs : List (Layer s)) (free : ∀c∈cs,c.first≠c.second ∧ linked c=true)
    (many : s≤cs.length) (forward : (table cs).negative=false) : (solve cs).isSome=true := by
  have one : (1 : Lane s)∈states cs := by rw [saturated cs free many]; simp
  obtain ⟨fs,hit⟩ := Option.isSome_iff_exists.mp ((mem_states ..).1 one)
  refine (solve_iff cs).2 ⟨fs,_,stored cs 1 fs hit,(accepts_iff _).1 ?_⟩
  simp [accepts,forward,inverse_iff]

theorem rotation_threshold (cs : Fin (b+1)→Layer s)
    (rot : ∀i,(cs i).negative=false) (free : ∀i,(cs i).first≠(cs i).second ∧ linked (cs i)=true)
    (many : s≤b+1) : Tour cs := by
  apply (graph_iff cs (fun i=>(free i).2)).1
  have neg (rows : List (Layer s)) (hf : ∀ c∈rows,c.negative=false) : (table rows).negative=false := by
    induction rows with
    | nil => rfl
    | cons c rows ih =>
      change (c.negative ^^ (table rows).negative)=false
      rw [hf c List.mem_cons_self,ih (fun t ht=>hf t (List.mem_cons_of_mem _ ht))]
      rfl
  apply full_turn
  · intro c mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact free i
  · simpa only [List.length_ofFn] using many
  · apply neg
    intro c mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact rot i

end PhysicalPnp.TourSwitchTranslation
