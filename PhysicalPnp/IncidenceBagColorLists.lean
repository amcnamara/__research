import PhysicalPnp.IncidenceBagColorTwoThird

/-! A graph-independent shortlist of candidate third classes can be
exponentially long even for graphs on which the third class is read from
one anchor's adjacency list. The lower bound explicitly permits three
choices per graph and accounts for the global symmetry of the colors. -/
namespace PhysicalPnp.IncidenceBag.Color.Lists

open Third (Sites Valid)

def tripartite (label : Fin n → Fin 3) : Edges n :=
  (List.finRange n).flatMap fun u =>
    ((List.finRange n).filter fun v => label u != label v).map fun v => (u,v)

@[simp] theorem adjacent (label : Fin n → Fin 3) (u v : Fin n) :
    (u,v)∈tripartite label ↔ label u≠label v := by simp [tripartite]

def side (label : Fin n → Fin 3) (c : Fin 3) : Sites n := Finset.univ.filter fun u => label u=c

@[simp] theorem on_side (label : Fin n → Fin 3) (c : Fin 3) (u : Fin n) :
    u∈side label c ↔ label u=c := by simp [side]

private theorem palette (c u v : Fin 3) (a : u≠c) (b : v≠c) (diff : u≠v) :
    decide (u=c+1)≠decide (v=c+1) := by
  revert a b diff
  fin_cases c <;> fin_cases u <;> fin_cases v <;> decide

theorem valid_side (label : Fin n → Fin 3) (c : Fin 3) :
    Valid (tripartite label) Finset.univ (side label c) := by
  refine ⟨Finset.subset_univ _,fun ⟨u,v⟩ edge hu hv => ?_,?_⟩
  · exact ((adjacent ..).mp edge) (((on_side ..).mp hu).trans ((on_side ..).mp hv).symm)
  · refine ⟨fun u => decide (label u=c+1),fun ⟨u,v⟩ edge hu hv => ?_⟩
    apply palette _ _ _ _ _ ((adjacent ..).mp edge)
    · exact fun e => (Finset.mem_sdiff.mp hu).2 ((on_side ..).mpr e)
    · exact fun e => (Finset.mem_sdiff.mp hv).2 ((on_side ..).mpr e)

private theorem meets {label : Fin n → Fin 3} {H : Sites n}
    (valid : Valid (tripartite label) Finset.univ H) (reps : Fin 3 → Fin n)
    (labels : ∀ c,label (reps c)=c) : ∃ c,reps c∈H := by
  by_contra! missing
  obtain ⟨paint,ok⟩:=valid.2.2
  have keep (j : Fin 3) : reps j∈Finset.univ\H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,missing j⟩
  have inj : Function.Injective (paint ∘ reps) := by
    intro i j eq
    by_contra ne
    have bond : (reps i,reps j)∈tripartite label := (adjacent ..).mpr (by simpa [labels] using ne)
    exact ok _ bond (keep i) (keep j) eq
  have impossible:=Fintype.card_le_of_injective _ inj
  simp at impossible

theorem only_sides (label : Fin n → Fin 3) (anchor : Fin 3 → Fin n) (right : ∀ c,label (anchor c)=c)
    (H : Sites n) : Valid (tripartite label) Finset.univ H ↔ ∃c,H=side label c := by
  constructor
  · intro valid
    obtain ⟨c,base⟩:=meets valid anchor right
    have pinned (u : Fin n) (hu : u∈H) : label u=c := by
      by_contra ne
      exact valid.2.1 _ ((adjacent ..).mpr (by simpa [right] using ne)) hu base
    refine ⟨c,Finset.ext (fun u => ⟨fun h => (on_side ..).mpr (pinned u h),fun h => ?_⟩)⟩
    have same:label u=c := (on_side ..).mp h
    let reps:=Function.update anchor c u
    have still (j : Fin 3) : label (reps j)=j := by
      by_cases e:j=c
      · simpa [reps,e] using same
      · simpa [reps,Function.update_of_ne e] using right j
    obtain ⟨j,hj⟩:=meets valid reps still
    have eq:j=c := (still j).symm.trans (pinned _ hj)
    simpa [reps,eq] using hj
  · rintro ⟨c,rfl⟩
    exact valid_side label c

def vertex (i : Fin (k+1)) (b : Fin 3) := finProdFinEquiv (i,b)

def hidden (s : Bits k) (u : Fin ((k+1)*3)) : Fin 3 :=
  let p := finProdFinEquiv.symm u
  Fin.cases p.2 (fun i => if s i then p.2+1 else p.2) p.1

private theorem anchor_label (s : Bits k) (b : Fin 3) : hidden s (vertex 0 b)=b := by simp [hidden,vertex]
private theorem block_label (s : Bits k) (i : Fin k) (b : Fin 3) :
    hidden s (vertex i.succ b)=(if s i then b+1 else b) := by simp [hidden,vertex]

private theorem side_injective (s t : Bits k) (a b : Fin 3)
    (same : side (hidden s) a=side (hidden t) b) : s=t := by
  have anchor:=Finset.ext_iff.mp same (vertex 0 a)
  simp only [on_side,anchor_label,true_iff] at anchor
  subst b
  funext i
  have member:=Finset.ext_iff.mp same (vertex i.succ a)
  simp only [on_side,block_label] at member
  have rotate : a+1≠a := by fin_cases a <;> decide
  cases aBit:s i <;> cases bBit:t i <;> simp_all

/-- The menu contains full proposals for the third class. It may contain
proposals of any size and any number of invalid candidates. Only one valid
proposal per positive board is required. -/
theorem menu_lower (k : ℕ) (menu : Finset (Sites ((k+1)*3)))
    (cover : ∀ s : Bits k, ∃ H∈menu, Valid (tripartite (hidden s)) Finset.univ H) :
    2^k≤menu.card := by
  classical
  let choose (s : Bits k) := Classical.choose (cover s)
  have works (s : Bits k) : choose s∈menu ∧ Valid (tripartite (hidden s)) Finset.univ (choose s) :=
    Classical.choose_spec (cover s)
  let code (s : Bits k) : menu := ⟨choose s,(works s).1⟩
  have inj : Function.Injective code := by
    intro s t eq
    obtain ⟨a,sa⟩:=(only_sides _ (vertex 0) (anchor_label s) _).mp (works s).2
    obtain ⟨b,tb⟩:=(only_sides _ (vertex 0) (anchor_label t) _).mp (works t).2
    exact side_injective s t a b (sa.symm.trans ((congrArg Subtype.val eq).trans tb))
  simpa [Bits] using Fintype.card_le_of_injective code inj

noncomputable def smallest (k : ℕ) : Finset (Sites ((k+1)*3)) :=
  (Finset.univ : Finset (Bits k)).image (fun s => side (hidden s) 0)

theorem exact_menu (k : ℕ) :
    (smallest k).card=2^k ∧ ∀ s : Bits k,∃ H∈smallest k,Valid (tripartite (hidden s)) Finset.univ H := by
  constructor
  · rw [smallest,Finset.card_image_of_injective _ (fun s t eq => side_injective s t 0 0 eq)]
    simp [Bits]
  · intro s
    exact ⟨_,Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩,valid_side _ _⟩

/-- A fixed pool of nominated vertices is another way to specify a menu.
Trying all of its subsets still requires at least k nominated sites here. -/
theorem pool_lower (k : ℕ) (pool : Sites ((k+1)*3))
    (cover : ∀ s : Bits k,∃ H⊆pool,Valid (tripartite (hidden s)) Finset.univ H) : k≤pool.card := by
  have size:=menu_lower k pool.powerset (fun s => by
    obtain ⟨H,sub,good⟩:=cover s
    exact ⟨H,Finset.mem_powerset.mpr sub,good⟩)
  rw [Finset.card_powerset] at size
  by_contra! small
  exact (Nat.not_lt_of_le size) (Nat.pow_lt_pow_right (by decide) small)

def readSide (es : Edges n) (a : Fin n) : Sites n :=
  Finset.univ.filter (fun v => !(es.any (fun e => e==(a,v))))

theorem read_side (label : Fin n → Fin 3) (a : Fin n) :
    readSide (tripartite label) a=side label (label a) := by
  apply Finset.ext
  intro v
  have detect (es : Edges n) : es.any (fun e => e==(a,v))=decide ((a,v)∈es) :=
    Bool.eq_iff_iff.mpr (by simp [List.any_eq_true])
  simp only [readSide,Finset.mem_filter,Finset.mem_univ,true_and,detect,Bool.not_eq_true',
    decide_eq_false_iff_not,adjacent,not_not,on_side]
  exact eq_comm

theorem adaptive (s : Bits k) :
    Valid (tripartite (hidden s)) Finset.univ (readSide (tripartite (hidden s)) (vertex 0 0)) := by
  rw [read_side]; exact valid_side ..

end PhysicalPnp.IncidenceBag.Color.Lists
