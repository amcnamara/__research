import PhysicalPnp.ClauseCurrentRings
import Mathlib.Data.List.Nodup

/-! Enumerate only independent ring colours plus one seed. The resulting
board decoder returns actual site bits. The same parameterization counts
the complete set of acceptable site assignments without multiplicities. -/
namespace PhysicalPnp.ClauseCurrent.Rings

abbrev Knobs (n : ℕ) := (Pos n→Fin 3) × Fin 3

private def prepend (x : Fin 3 × (Fin n→Fin 3)) : Fin (n+1)→Fin 3 := Fin.cons x.1 x.2

private theorem prepend_inj (n : ℕ) : Function.Injective (prepend (n:=n)) := by
  rintro ⟨a,t⟩ ⟨b,u⟩ h
  have head : a=b := by simpa [prepend] using congrFun h 0
  have tail : t=u := funext (fun i => by simpa [prepend] using congrFun h i.succ)
  rw [head,tail]

def words : (n : ℕ) → List (Fin n→Fin 3)
  | 0 => [Fin.elim0]
  | n+1 => ((List.finRange 3) ×ˢ words n).map prepend

theorem all_words (x : Fin n→Fin 3) : x∈words n := by
  induction n with
  | zero => simp only [words,List.mem_singleton]; exact funext (fun i=>Fin.elim0 i)
  | succ n ih =>
    exact List.mem_map.mpr ⟨(x 0,Fin.tail x),List.mem_product.mpr ⟨List.mem_finRange _,ih _⟩,
      Fin.cons_self_tail _⟩

theorem words_nodup (n : ℕ) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih => exact ((List.nodup_finRange 3).product ih).map (prepend_inj _)

theorem words_size (n : ℕ) : (words n).length=3^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words,List.length_product,ih,pow_succ,Nat.mul_comm]

def knobs (n : ℕ) : List (Knobs n) := words (n+1) ×ˢ List.finRange 3

theorem all_knobs (u : Knobs n) : u∈knobs n :=
  List.mem_product.mpr ⟨all_words u.1,List.mem_finRange u.2⟩

theorem knob_count (n : ℕ) : (knobs n).length=3^(n+2) := by
  simp [knobs,List.length_product,words_size,pow_succ]

def successful (route : Pos n→Pos n) := (knobs n).filter fun u => trial route u.1 u.2

def placement (r : Pos n→Pos n) (u : Knobs n) := emit (infer r u.1 u.2)

def solve (route : Pos n→Pos n) : Option ((Edge n × Bool)→Bool) :=
  ((knobs n).find? (fun u=>trial route u.1 u.2)).map (placement route)

theorem solve_sound (r : Pos n→Pos n) (x : (Edge n×Bool)→Bool) (hit : solve r=some x) :
    (board (graph r)).check x=true := by
  obtain ⟨u,ok,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [ClauseMatchedPairs.Board.check_iff]
  have tr : (fun s : Knobs n=>trial r s.1 s.2) u=true := List.find?_some (p:=fun s : Knobs n=>trial r s.1 s.2) (a:=u) ok
  exact (board_iff ..).mpr ((trial_iff ..).mp tr)

theorem solve_iff (r : Pos n→Pos n) :
    (solve r).isSome=true ↔ ∃ x,(board (graph r)).check x=true := by
  constructor
  · intro h; obtain ⟨x,found⟩ := Option.isSome_iff_exists.mp h; exact ⟨x,solve_sound _ _ found⟩
  · rintro ⟨x,ok⟩
    let J := read x
    have yes : Conserves (graph r) J := (check_iff ..).mp ok
    let u : Knobs n := (outerColours J,innerSeed J)
    have trialOK := (trial_iff r u.1 u.2).mpr ((reconstruct r J yes).symm ▸ yes)
    have yesKnob : ((knobs n).find? (fun s=>trial r s.1 s.2)).isSome=true :=
      List.find?_isSome.mpr ⟨u,all_knobs u,trialOK⟩
    obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp yesKnob
    simp [solve,found]

def parameterEquiv (r : Pos n→Pos n) : {u : Knobs n // trial r u.1 u.2=true} ≃
    {x // (board (graph r)).Accepts x} where
  toFun s := ⟨placement r s.val,(board_iff ..).mpr ((trial_iff ..).mp s.property)⟩
  invFun x :=
    let J := read x.val
    have hit : Conserves (graph r) J := (board_iff ..).mp (by simpa [J] using x.property)
    ⟨(outerColours J,innerSeed J),(trial_iff ..).mpr ((reconstruct r J hit).symm ▸ hit)⟩
  left_inv u := by
    apply Subtype.ext
    rcases u with ⟨⟨o,t⟩,_⟩
    change (outerColours (read (emit (infer r o t))),innerSeed (read (emit (infer r o t))))=(o,t)
    simp only [read_emit]
    apply Prod.ext
    · funext i; simp [outerColours]
    · simp [innerSeed,inside]
  right_inv x := by
    apply Subtype.ext
    have h := (check_iff ..).mp ((ClauseMatchedPairs.Board.check_iff ..).mpr x.property)
    exact (congrArg emit (reconstruct r (read x.val) h)).trans (emit_read x.val)

theorem model_count (r : Pos n→Pos n) :
    Nat.card {x // (board (graph r)).Accepts x}=(successful r).length := by
  classical
  have eq : ∀u, u∈(successful r).toFinset ↔ trial r u.1 u.2=true := by
    intro u; simp [successful,all_knobs u]
  let cast : {u : Knobs n // trial r u.1 u.2=true} ≃ ↥(successful r).toFinset :=
    Equiv.subtypeEquivRight fun u=>(eq u).symm
  rw [Nat.card_congr ((parameterEquiv r).symm.trans cast),Nat.card_eq_fintype_card,Fintype.card_coe]
  exact List.toFinset_card_of_nodup (((words_nodup _).product (List.nodup_finRange _)).filter _)

end PhysicalPnp.ClauseCurrent.Rings
