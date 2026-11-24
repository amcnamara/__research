import PhysicalPnp.TourSwitchWeightPaired
import PhysicalPnp.TourSwitchPairedRaw

/-! The directory computed from an arbitrary base cover of the paired graph
has the same logical switch groups. Two source vertices lie in the same
group exactly when comparing any legal successor to the base gives the same
answer at both. The base itself specifies the local choice of orientation. -/
namespace PhysicalPnp.TourSwitchWeights.Paired

open TourSwitchParse (Board Directory Represents Cover)
open TourSwitchPaired (Vertex)

def key (e : Fin n ≃ Vertex m) (i : Fin n) : Key m := ((e i).1,(e i).2.2)

def representative (e : Fin n ≃ Vertex m) (k : Key m) : Fin n := e.symm (k.1,0,k.2)

@[simp] theorem key_representative (e : Fin n ≃ Vertex m) (k : Key m) :
    key e (representative e k)=k := by simp [key,representative]

def placed (e : Fin n ≃ Vertex m) (u : Key m→Bool) := TourSwitchPaired.successor e (pattern u)

def setting (e : Fin n ≃ Vertex m) (p : Equiv.Perm (Fin n)) (k : Key m) : Bool :=
  TourSwitchPaired.choice (TourSwitchPaired.flags (e.permCongr p)) k.1 k.2

theorem recovered (e : Fin n ≃ Vertex m) (p : Equiv.Perm (Fin n))
    (h : Cover (TourSwitchPaired.matrix e) p) : placed e (setting e p)=p := by
  have raw := TourSwitchPaired.step_flags (e.permCongr p) ((TourSwitchPaired.transfer e p).mp h)
  apply Equiv.ext
  intro i
  change e.symm (TourSwitchPaired.step (TourSwitchPaired.flags (e.permCongr p)) (e i))=p i
  rw [raw]
  simp [Equiv.permCongr_apply]

private def differs (p q : Equiv.Perm (Fin n)) (i : Fin n) := decide (p i≠q i)

private theorem placed_diff (e : Fin n ≃ Vertex m) (u v : Key m→Bool) (i : Fin n) :
    differs (placed e u) (placed e v) i=(u (key e i) ^^ v (key e i)) := by
  change decide (e.symm (TourSwitchPaired.step (pattern u) (e i))≠
    e.symm (TourSwitchPaired.step (pattern v) (e i)))=_
  rw [TourSwitchPaired.step_site,TourSwitchPaired.step_site,choice_pattern,choice_pattern]
  simp only [ne_eq,e.symm.injective.eq_iff,(TourSwitchPaired.straight m).injective.eq_iff]
  change decide (¬(if u (key e i) then TourSwitchPaired.turn m (e i) else e i)=
      (if v (key e i) then TourSwitchPaired.turn m (e i) else e i))=_
  cases a : u (key e i) <;> cases b : v (key e i) <;>
    simp [TourSwitchPaired.turn_moves,(TourSwitchPaired.turn_moves (e i)).symm]

private theorem base_legal {B : Board n} (e : Fin n ≃ Vertex m) (spec : Represents B (TourSwitchPaired.matrix e)) :
    Cover (TourSwitchPaired.matrix e) B.base := fun i=>(spec i _).mpr (Or.inl rfl)

private theorem selected {B : Board n} (D : Directory B) (u : D.Root→Bool) (i : Fin n) :
    differs (TourSwitchWeights.successor D u) B.base i=u (D.atRoot i) := by
  cases b : u (D.atRoot i) <;> simp [differs,successor_apply,b,B.moves]

private theorem relative_at {B : Board n} (D : Directory B) (e : Fin n ≃ Vertex m)
    (spec : Represents B (TourSwitchPaired.matrix e)) (u : D.Root→Bool) (i : Fin n) :
    u (D.atRoot i)=(setting e (TourSwitchWeights.successor D u) (key e i) ^^ setting e B.base (key e i)) := by
  let q := TourSwitchWeights.successor D u
  have hit : Cover (TourSwitchPaired.matrix e) q := ((D.coverEquiv spec).symm u).property
  calc
    _ = differs q B.base i := (selected D u i).symm
    _ = differs (placed e (setting e q)) (placed e (setting e B.base)) i := by
      rw [recovered e q hit,recovered e B.base (base_legal e spec)]
    _ = _ := placed_diff e _ _ i

theorem same_root_iff {B : Board n} (D : Directory B) (e : Fin n ≃ Vertex m)
    (spec : Represents B (TourSwitchPaired.matrix e)) (i j : Fin n) :
    D.atRoot i=D.atRoot j ↔ key e i=key e j := by
  constructor
  · intro same
    let want (k : Key m) := decide (k=key e i) ^^ setting e B.base k
    let q := placed e want
    let v : {p // Cover (TourSwitchPaired.matrix e) p} := ⟨q,TourSwitchPaired.successor_cover e (pattern want)⟩
    let u := D.coverEquiv spec v
    have back : TourSwitchWeights.successor D u=q :=
      congrArg Subtype.val ((D.coverEquiv spec).symm_apply_apply v)
    have test (z : Fin n) : u (D.atRoot z)=decide (key e z=key e i) := calc
      _ = differs (TourSwitchWeights.successor D u) B.base z := (selected D u z).symm
      _ = differs (placed e want) (placed e (setting e B.base)) z := by
        rw [back,recovered e B.base (base_legal e spec)]
      _ = _ := by rw [placed_diff]; simp [want]
    have found : decide (key e j=key e i)=true := by rw [←test,same.symm,test]; exact decide_eq_true rfl
    exact (of_decide_eq_true found).symm
  · intro same
    let u (r : D.Root) := decide (r=D.atRoot i)
    have left := relative_at D e spec u i
    have right := relative_at D e spec u j
    have found : u (D.atRoot j)=true := by rw [right,←same,←left]; exact decide_eq_true rfl
    exact (of_decide_eq_true found).symm

def naming {B : Board n} (D : Directory B) (e : Fin n ≃ Vertex m)
    (spec : Represents B (TourSwitchPaired.matrix e)) : D.Root ≃ Key m where
  toFun r := key e r.val
  invFun k := D.atRoot (representative e k)
  left_inv r := ((same_root_iff D e spec _ _).mpr (key_representative e _)).trans (D.atRoot_self r)
  right_inv k := ((same_root_iff D e spec _ _).mp (D.atRoot_self _)).trans (key_representative e k)

@[simp] theorem naming_atRoot {B : Board n} (D : Directory B) (e : Fin n ≃ Vertex m)
    (spec : Represents B (TourSwitchPaired.matrix e)) (i : Fin n) :
    naming D e spec (D.atRoot i)=key e i :=
  (same_root_iff D e spec _ _).mp (D.atRoot_self _)

theorem successor_relative {B : Board n} (D : Directory B) (e : Fin n ≃ Vertex m)
    (spec : Represents B (TourSwitchPaired.matrix e)) (u : Key m→Bool) :
    TourSwitchWeights.successor D (u ∘ naming D e spec) =
      placed e (fun k=>u k ^^ setting e B.base k) := by
  let q := TourSwitchWeights.successor D (u ∘ naming D e spec)
  have h : Cover (TourSwitchPaired.matrix e) q := ((D.coverEquiv spec).symm _).property
  have settings : setting e q=(fun k=>u k ^^ setting e B.base k) := by
    funext k
    have eq := relative_at D e spec (u ∘ naming D e spec) (representative e k)
    change u (naming D e spec (D.atRoot (representative e k))) =
      (setting e q (key e (representative e k)) ^^ setting e B.base (key e (representative e k))) at eq
    rw [naming_atRoot,key_representative] at eq
    simp [eq]
  rw [←settings]
  exact (recovered e q h).symm

end PhysicalPnp.TourSwitchWeights.Paired
