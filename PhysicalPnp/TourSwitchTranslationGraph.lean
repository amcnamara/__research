import PhysicalPnp.TourSwitchTranslation

/-! The adjacency graph itself allows a separate choice at each source.
When the two alternatives coincide, or their relative translation generates
the lane group, any injective matching uses one flag throughout a layer. -/
namespace PhysicalPnp.TourSwitchTranslation

open Equiv Equiv.Perm TourSwitchLayers
abbrev Vertex (b s : ℕ) := Fin (b+1) × Lane s

def delta (c : Layer s) := signed c.negative (c.second-c.first)
def linked (c : Layer s) := decide (c.first=c.second) || inverseTest (delta c)

private theorem next_conflict (c : Layer s) (i : Lane s) :
    (c.motion false).perm (i+delta c) = (c.motion true).perm i := by
  obtain ⟨f,a,b⟩ := c
  cases f <;> simp [Layer.motion,Layer.pick,Motion.perm,delta,signed] <;> abel

private theorem delta_nonzero (c : Layer s) (ne : c.first≠c.second) : delta c≠0 := by
  obtain ⟨f,a,b⟩ := c
  cases f <;> simp_all [delta,signed,sub_eq_zero,eq_comm]

/-- A global conclusion about choices at distinct sources, from injectivity
and the adjacency bits alone. -/
theorem uniform (c : Layer s) (good : linked c=true) (g : Lane s → Lane s) (inj : Function.Injective g)
    (legal : ∀i, g i=(c.motion false).perm i ∨ g i=(c.motion true).perm i) :
    ∃ f : Bool, ∀i, g i=(c.motion f).perm i := by
  by_cases same : c.first=c.second
  · refine ⟨false,fun i => (legal i).elim id (fun h => ?_)⟩
    simpa [Layer.motion,Layer.pick,same] using h
  · have inv : inverseTest (delta c)=true := by simpa [linked,same] using good
    have ne := delta_nonzero c same
    by_cases any_ : ∃i, g i=(c.motion true).perm i
    · obtain ⟨i,hit⟩ := any_
      have advance (j : Lane s) (taken : g j=(c.motion true).perm j) :
          g (j+delta c)=(c.motion true).perm (j+delta c) := by
        rcases legal (j+delta c) with h|h
        · have clash := inj (h.trans ((next_conflict c j).trans taken.symm))
          exact False.elim (ne (add_eq_left.mp clash))
        · exact h
      have run (k : ℕ) : let j := ((Motion.perm ⟨false,delta c⟩)^k) i; g j=(c.motion true).perm j := by
        induction k with
        | zero => exact hit
        | succ k ih =>
          rw [pow_succ',mul_apply]
          exact advance _ ih
      refine ⟨true,fun j => ?_⟩
      obtain ⟨k,_,reach⟩ := ((rotation_iff _).2 inv).2 (Set.mem_univ i) (Set.mem_univ j) |>.exists_pow_eq'
      exact reach ▸ run k
    · exact ⟨false,fun i => (legal i).resolve_right (fun h => any_ ⟨i,h⟩)⟩

def edge (cs : Fin (b+1)→Layer s) (u v : Vertex b s) := decide
  (v.1=finRotate (b+1) u.1 ∧ (v.2=((cs u.1).motion false).perm u.2 ∨ v.2=((cs u.1).motion true).perm u.2))

def path (cs : Fin (b+1)→Layer s) (f : Fin (b+1)→Bool) : Perm (Vertex b s) :=
  lift (fun i => ((cs i).motion (f i)).perm)

def Cover (cs : Fin (b+1)→Layer s) (p : Perm (Vertex b s)) := ∀u, edge cs u (p u)=true
def Tour (cs : Fin (b+1)→Layer s) : Prop := ∃p, Cover cs p ∧ p.IsCycleOn Set.univ

theorem path_cover (cs : Fin (b+1)→Layer s) (f : Fin (b+1)→Bool) : Cover cs (path cs f) := by
  rintro ⟨i,a⟩
  apply decide_eq_true
  refine ⟨rfl,?_⟩
  change ((cs i).motion (f i)).perm a=_ ∨ ((cs i).motion (f i)).perm a=_
  cases f i <;> simp

theorem extract (cs : Fin (b+1)→Layer s) (good : ∀i,linked (cs i)=true)
    (p : Perm (Vertex b s)) (cover : Cover cs p) : ∃f, p=path cs f := by
  have ev (i) (a : Lane s) := of_decide_eq_true (cover (i,a))
  have local_ (i : Fin (b+1)) : ∃ f : Bool, ∀a : Lane s, (p (i,a)).2=((cs i).motion f).perm a := by
    apply uniform (cs i) (good i)
    · intro a b eq
      exact congrArg Prod.snd (p.injective (Prod.ext ((ev i a).1.trans (ev i b).1.symm) eq))
    · exact fun a => (ev i a).2
  choose f hf using local_
  exact ⟨f,Equiv.ext (fun ⟨i,a⟩=>Prod.ext (ev i a).1 (hf i a))⟩

def trace : {n : ℕ} → (Fin n → Layer s) → (Fin n → Bool) → Motion s
  | 0, _, _ => unitMotion s
  | _+1, cs, f => followed ((cs 0).motion (f 0)) (trace (fun i=>cs i.succ) (fun i=>f i.succ))

theorem trace_chosen (cs : Fin n→Layer s) (f : Fin n→Bool) :
    Chosen (List.ofFn cs) (List.ofFn f) (trace cs f) := by
  induction n with
  | zero => simp only [List.ofFn_zero,trace]; exact .nil
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact .cons (f 0) (ih _ _)

theorem trace_perm (cs : Fin n→Layer s) (f : Fin n→Bool) :
    (trace cs f).perm = runList (List.ofFn fun i => ((cs i).motion (f i)).perm) := by
  induction n with
  | zero => simp [trace,runList,unit_perm]
  | succ n ih => rw [trace,followed_perm,ih,List.ofFn_succ,runList]

theorem path_tour (cs : Fin (b+1)→Layer s) (f : Fin (b+1)→Bool) :
    (path cs f).IsCycleOn Set.univ ↔ (trace cs f).perm.IsCycleOn Set.univ := by
  rw [path,TourSwitchLayers.tour_iff,lap_list,trace_perm]

theorem Chosen.unique (a : Chosen cs fs t) (b : Chosen cs fs u) : t=u := by
  induction a generalizing u with
  | nil => cases b; rfl
  | cons f h ih => cases b with | cons _ rest => rw [ih rest]

def flags (fs : List Bool) : Fin n → Bool :=
  let bits := fs.toArray
  fun i => bits[i.val]?.getD false

theorem flags_list (fs : List Bool) (len : fs.length=n) : List.ofFn (flags fs : Fin n→Bool)=fs := by
  subst n
  conv_rhs => rw [←List.ofFn_getElem fs]
  apply congrArg List.ofFn
  funext i
  simp [flags,List.getElem?_eq_getElem i.isLt]

theorem graph_sound (cs : Fin (b+1)→Layer s) (fs : List Bool) (hit : solve (List.ofFn cs)=some fs) :
    Cover cs (path cs (flags fs)) ∧ (path cs (flags fs)).IsCycleOn Set.univ := by
  obtain ⟨t,h,tour⟩ := solve_sound _ _ hit
  have len : fs.length=b+1 := by simpa using h.length_eq
  have chosen := trace_chosen cs (flags fs)
  rw [flags_list fs len] at chosen
  refine ⟨path_cover cs (flags fs),(path_tour cs (flags fs)).2 ?_⟩
  rwa [chosen.unique h]

theorem graph_iff (cs : Fin (b+1)→Layer s) (good : ∀ i,linked (cs i)=true) :
    (solve (List.ofFn cs)).isSome=true ↔ Tour cs := by
  constructor
  · intro yes
    obtain ⟨fs,hit⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨_,graph_sound cs fs hit⟩
  · rintro ⟨p,legal,tour⟩
    obtain ⟨f,rfl⟩ := extract cs good p legal
    exact (solve_iff _).2 ⟨_,_,trace_chosen cs f,(path_tour cs f).1 tour⟩

end PhysicalPnp.TourSwitchTranslation
