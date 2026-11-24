import PhysicalPnp.TourSwitchPairedDiscoveryTables

/-! Discover the paired order without a chart. Uniform outgoing group
targets identify the first layer whenever there are at least two blocks.
Its unique partner exposes both the current and the next first-layer group.
For a single block either starting layer describes the only pair. -/
namespace PhysicalPnp.TourSwitchPairedDiscovery

open TourSwitchPaired (Vertex)
open TourSwitchLaneIndex (Block)

def targets (T : Groups n) (u : Fin n) : List (Fin n) :=
  (List.finRange n).filter (get T.arrow u)

@[simp] theorem mem_targets (T : Groups n) (u v : Fin n) :
    v ∈ targets T u ↔ get T.arrow u v = true := by simp [targets]

def uniform (T : Groups n) (u : Fin n) : Bool :=
  let vs := targets T u
  vs.all fun v => vs.all (get T.same v)

theorem uniform_iff (T : Groups n) (u : Fin n) :
    uniform T u = true ↔ ∀ v, get T.arrow u v = true →
      ∀ w, get T.arrow u w = true → get T.same v w = true := by
  simp [uniform, List.all_eq_true]

private def first (fallback : Fin n) (p : Fin n → Bool) : Fin n :=
  ((List.finRange n).find? p).getD fallback

private theorem first_ok (fallback : Fin n) (p : Fin n → Bool)
    (yes : ∃ v, p v = true) : p (first fallback p) = true := by
  obtain ⟨v, hv⟩ := yes
  cases eq : (List.finRange n).find? p with
  | none => exact False.elim (List.find?_eq_none.mp eq v (List.mem_finRange v) hv)
  | some k => simpa [first, eq] using List.find?_some eq

def partner (T : Groups n) (u : Fin n) := first u (get T.arrow u)
def following (T : Groups n) (u v : Fin n) :=
  first u (fun w => get T.arrow v w && !(get T.same u w))

def walk (T : Groups n) : ℕ → Fin n → List (Fin n × Fin n)
  | 0, _ => []
  | count+1, u =>
    let v := partner T u
    (u,v) :: walk T count (following T u v)

def order (T : Groups n) (count : ℕ) : Option (List (Fin n × Fin n)) :=
  ((List.finRange n).find? (uniform T)).map (walk T count)

private theorem key_surj (e : Fin n ≃ Vertex m) (k : Key m) : ∃ r, key (e r) = k := by
  obtain ⟨l,i⟩ := k
  exact ⟨e.symm (l,0,i), by simp [key]⟩

theorem rotate_ne (positive : 0 < m) (i : Block m) : finRotate (m+1) i ≠ i := by
  intro eq
  rw [finRotate_succ_apply] at eq
  have cancel : (1 : Fin (m+1)) = 0 := add_left_cancel (a := i) (by simpa using eq)
  have num := congrArg Fin.val cancel
  simp [Fin.val_one', Nat.mod_eq_of_lt (show 1 < m+1 by omega)] at num

private theorem uniform_left (e : Fin n ≃ Vertex m) (u : Fin n) (i : Block m)
    (here : key (e u) = (0,i)) : uniform (groups (TourSwitchPaired.matrix e)) u = true := by
  apply (uniform_iff ..).2
  intro v hv w hw
  have firstKey : key (e v) = (1,i) := by
    simpa only [here, Link, if_pos rfl] using (arrow_iff ..).1 hv
  have secondKey : key (e w) = (1,i) := by
    simpa only [here, Link, if_pos rfl] using (arrow_iff ..).1 hw
  exact (same_iff ..).2 (firstKey.trans secondKey.symm)

theorem uniform_key (e : Fin n ≃ Vertex m) (positive : 0 < m) (u : Fin n) :
    uniform (groups (TourSwitchPaired.matrix e)) u = true ↔ (e u).1 = 0 := by
  constructor
  · intro good
    by_contra wrong
    let i := (e u).2.2
    have one : (e u).1 = 1 := (by decide : ∀ l : Fin 2, l ≠ 0 → l = 1) _ wrong
    have src : key (e u) = (1,i) := Prod.ext one rfl
    obtain ⟨v,hv⟩ := key_surj e (0,i)
    obtain ⟨w,hw⟩ := key_surj e (0,finRotate (m+1) i)
    have a := (arrow_iff e u v).2 (by rw [src,hv]; exact Or.inl rfl)
    have b := (arrow_iff e u w).2 (by rw [src,hw]; exact Or.inr rfl)
    have clash := (same_iff ..).1 ((uniform_iff ..).1 good v a w b)
    rw [hv,hw] at clash
    exact rotate_ne positive i (congrArg Prod.snd clash.symm)
  · intro zero
    exact uniform_left e u (e u).2.2 (Prod.ext zero rfl)

private theorem partner_key (e : Fin n ≃ Vertex m) (u : Fin n) (i : Block m)
    (src : key (e u) = (0,i)) :
    key (e (partner (groups (TourSwitchPaired.matrix e)) u)) = (1,i) := by
  obtain ⟨v,hv⟩ := key_surj e (1,i)
  have exists_ := (arrow_iff e u v).2 (by rw [src,hv]; rfl)
  have got := first_ok u _ ⟨v,exists_⟩
  simpa only [src,Link,if_pos rfl] using (arrow_iff ..).1 got

private theorem following_key (e : Fin n ≃ Vertex m) (positive : 0 < m)
    (u v : Fin n) (i : Block m) (src : key (e u) = (0,i)) (dst : key (e v) = (1,i)) :
    key (e (following (groups (TourSwitchPaired.matrix e)) u v)) = (0,finRotate (m+1) i) := by
  let T := groups (TourSwitchPaired.matrix e)
  obtain ⟨w,hw⟩ := key_surj e (0,finRotate (m+1) i)
  have apart : get T.same u w ≠ true := by
    intro same
    have eq := (same_iff e u w).1 same
    rw [src, hw] at eq
    exact rotate_ne positive i (congrArg Prod.snd eq.symm)
  have hv : get T.arrow v w = true := (arrow_iff ..).2 (by rw [dst,hw]; exact Or.inr rfl)
  have got := first_ok u (fun z => get T.arrow v z && !(get T.same u z))
    ⟨w, by simp [hv, Bool.eq_false_iff.mpr apart]⟩
  have valid := Bool.and_eq_true_iff.mp got
  let t := following T u v
  have hlink : Link (key (e v)) (key (e t)) := (arrow_iff e v t).1 valid.1
  rw [dst] at hlink
  rcases hlink with eq | eq
  · have bad : get T.same u t = true := (same_iff e u t).2 (src.trans eq.symm)
    have no : (!get T.same u t) = true := valid.2
    simp [bad] at no
  · exact eq

def keyPair (e : Fin n ≃ Vertex m) (p : Fin n × Fin n) : Key m × Key m :=
  (key (e p.1), key (e p.2))

def pairs (i : Block m) : Key m × Key m := ((0,i),(1,i))

private theorem walk_keys (e : Fin n ≃ Vertex m) (positive : 0 < m) (count : ℕ)
    (u : Fin n) (i : Block m) (src : key (e u) = (0,i)) :
    (walk (groups (TourSwitchPaired.matrix e)) count u).map (keyPair e) =
      (List.iterate (finRotate (m+1)) i count).map pairs := by
  induction count generalizing u i with
  | zero => rfl
  | succ k ih =>
    let T := groups (TourSwitchPaired.matrix e)
    have vp := partner_key e u i src
    have nx := following_key e positive u (partner T u) i src vp
    simp only [walk, List.map_cons, List.iterate]
    exact congrArg₂ List.cons (Prod.ext src vp) (ih _ _ nx)

/-- No supplied starting vertex or chart is consumed by the search. The
unknown chart occurs only in the proof that all returned pairs have the
desired cyclic order, up to a rotation of the block numbers. -/
theorem recovered (e : Fin n ≃ Vertex m) (positive : 0 < m) :
    ∃ start : Block m, ∃ plan : List (Fin n × Fin n),
      order (groups (TourSwitchPaired.matrix e)) (m+1) = some plan ∧
      plan.map (keyPair e) = (List.iterate (finRotate (m+1)) start (m+1)).map pairs := by
  let T := groups (TourSwitchPaired.matrix e)
  obtain ⟨u,position⟩ := key_surj e (0,0)
  have good := uniform_left e u 0 position
  cases eq : (List.finRange n).find? (uniform T) with
  | none => exact False.elim (List.find?_eq_none.mp eq u (List.mem_finRange u) good)
  | some r =>
    have layer := (uniform_key e positive r).1 (List.find?_some eq)
    refine ⟨(e r).2.2, walk T (m+1) r, ?_, walk_keys e positive _ r _ (Prod.ext layer rfl)⟩
    change ((List.finRange n).find? (uniform T)).map _ = _
    rw [eq]
    rfl

end PhysicalPnp.TourSwitchPairedDiscovery
