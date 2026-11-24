import PhysicalPnp.TourSwitchParse
import PhysicalPnp.TourSwitchThree

/-! Discover a proposed three-lane numbering from two permutations. The
forward and inverse maps are stored in arrays, and both inverse identities are
tested before exposing a coordinate equivalence. -/
namespace PhysicalPnp.TourSwitchChart

open TourSwitchParse (Board Matrix)
open TourSwitchThree (Vertex)

abbrev Size (m : ℕ) := 3*(m+1)
abbrev Raw (m : ℕ) := Fin (Size m)

def address (B : Board (Size m)) (r : Raw m) (v : Vertex m) : Raw m :=
  (B.base ^ v.1.val) ((B.switch ^ v.2.val) r)

/-- Advance using one permutation application per tick. -/
def advance (f : α→α) : ℕ→α→α
  | 0,x => x
  | k+1,x => f (advance f k x)

theorem advance_perm (p : Equiv.Perm α) (k : ℕ) (i : α) : advance p k i=(p^k) i := by
  induction k with
  | zero => simp [advance]
  | succ k ih => simp [advance,ih,pow_succ',Equiv.Perm.mul_apply]

def number (m : ℕ) : Vertex m ≃ Raw m := (Equiv.prodComm _ _).trans finProdFinEquiv

def table (B : Board (Size m)) (r : Raw m) : Vector (Raw m) (Size m) :=
  Vector.ofFn fun j=>
    let v := (number m).symm j
    advance B.base v.1.val (advance B.switch v.2.val r)

@[simp] theorem table_get (B : Board (Size m)) (r j : Raw m) :
    (table B r)[j.val]=address B r ((number m).symm j) := by
  simp [table,address,advance_perm]

def imageAt (v : Vector (Fin n) n) (j : Fin n) := v[j.val]

private def before (v : Vector (Fin n) n) (i : Fin n) :=
  ((List.finRange n).find? (fun j=>imageAt v j==i)).getD i

def inverseTable (v : Vector (Fin n) n) := Vector.ofFn (before v)

def inverseCheck (v w : Vector (Fin n) n) :=
  (List.finRange n).all (fun i=>
    (imageAt w (imageAt v i)==i) && (imageAt v (imageAt w i)==i))

theorem inverseCheck_iff (v w : Vector (Fin n) n) :
    inverseCheck v w=true ↔ Function.LeftInverse (imageAt w) (imageAt v) ∧
      Function.RightInverse (imageAt w) (imageAt v) := by
  simp only [inverseCheck,List.all_eq_true,List.mem_finRange,forall_const,Bool.and_eq_true,beq_iff_eq,
    Function.LeftInverse,Function.RightInverse,forall_and]

private theorem inverse_right (v : Vector (Fin n) n) (surj : Function.Surjective (imageAt v)) (i : Fin n) :
    imageAt v (imageAt (inverseTable v) i)=i := by
  obtain ⟨a,ha⟩ := surj i
  have some_ : ((List.finRange n).find? fun j=>imageAt v j==i).isSome := by
    apply List.find?_isSome.mpr
    exact ⟨a,List.mem_finRange a,by simp [ha]⟩
  obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp some_
  have found := List.find?_some hj
  have at_ : imageAt (inverseTable v) i=before v i := by simp [imageAt,inverseTable]
  rw [at_,before,hj]
  exact beq_iff_eq.mp found

def checked (v : Vector (Fin n) n) : Option (Equiv.Perm (Fin n)) :=
  let w := inverseTable v
  if good : inverseCheck v w=true then
    some ⟨imageAt v,imageAt w,((inverseCheck_iff ..).mp good).1,((inverseCheck_iff ..).mp good).2⟩
  else none

theorem checked_spec (v : Vector (Fin n) n) {p : Equiv.Perm (Fin n)} (hit : checked v=some p) :
    ∀i,p i=imageAt v i := by
  unfold checked at hit
  dsimp only at hit
  split at hit
  next => cases hit; exact fun _=>rfl
  next => contradiction

theorem checked_exists (v : Vector (Fin n) n) (bij : Function.Bijective (imageAt v)) :
    ∃p,checked v=some p := by
  have right := inverse_right v bij.2
  have good := (inverseCheck_iff ..).mpr ⟨fun i=>bij.1 (right (imageAt v i)),right⟩
  simp [checked,good]

def labeling (B : Board (Size m)) (r : Raw m) : Option (Raw m ≃ Vertex m) :=
  (checked (table B r)).map fun p=>p.symm.trans (number m).symm

theorem labeling_spec (B : Board (Size m)) (r : Raw m) {e : Raw m ≃ Vertex m}
    (hit : labeling B r=some e) : ∀v,e.symm v=address B r v := by
  obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hit
  intro v
  simpa [imageAt] using checked_spec _ hp (number m v)

theorem labeling_exists (B : Board (Size m)) (r : Raw m) (bij : Function.Bijective (address B r)) :
    ∃e,labeling B r=some e := by
  have eq : imageAt (table B r)=address B r ∘ (number m).symm := by funext j; exact table_get B r j
  obtain ⟨p,hit⟩ := checked_exists _ (eq ▸ bij.comp (number m).symm.bijective)
  simp [labeling,hit]

end PhysicalPnp.TourSwitchChart
