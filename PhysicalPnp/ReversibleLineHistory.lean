import PhysicalPnp.ReversibleLine
import PhysicalPnp.Locality

/-!
# Writing radius-one histories with four fixed reversible tables

Three controlled tables write the left input, the center input and the local
rule's output. All other sites keep their values. Adjacent swap is the fourth
table. A history retains each row until the final observation.
-/

namespace PhysicalPnp.ReversibleLine

variable {S : Type}

structure Cell (S : Type) where
  value : S
  left : S
  center : S
  deriving DecidableEq, Fintype

def fresh (z : S) : Cell S := ⟨z,z,z⟩

variable [DecidableEq S]

private def leftTable (z : S) (s : Cell S) : Equiv.Perm (Cell S) where
  toFun t := {t with left := Equiv.swap z s.value t.left}
  invFun t := {t with left := Equiv.swap z s.value t.left}
  left_inv t := by simp
  right_inv t := by simp

private def centerTable (z : S) (s : Cell S) : Equiv.Perm (Cell S) where
  toFun t := {t with center := Equiv.swap z s.value t.center}
  invFun t := {t with center := Equiv.swap z s.value t.center}
  left_inv t := by simp
  right_inv t := by simp

private def valueTable (z : S) (rule : Rule S) (s : Cell S) : Equiv.Perm (Cell S) where
  toFun t := {t with value := Equiv.swap z (rule t.left t.center s.value) t.value}
  invFun t := {t with value := Equiv.swap z (rule t.left t.center s.value) t.value}
  left_inv t := by simp
  right_inv t := by simp

/-- Three messages place one ordinary local update in a fresh history cell. -/
def write (z : S) (rule : Rule S) (l m r target : ℕ) : List (Gate (Cell S)) :=
  remote l target (controlled (leftTable z)) ++
  remote m target (controlled (centerTable z)) ++
  remote r target (controlled (valueTable z rule))

theorem write_eq (z : S) (rule : Rule S) (x : Tape (Cell S)) {l m r target : ℕ}
    (hl : l<target) (hm : m<target) (hr : r<target) (blank : x target=fresh z) :
    run (write z rule l m r target) x = Function.update x target
      ⟨rule (x l).value (x m).value (x r).value,(x l).value,(x m).value⟩ := by
  simp [write,remote_control hl,remote_control hm,remote_control hr,
    Function.update_of_ne (ne_of_lt hm),Function.update_of_ne (ne_of_lt hr),blank,
    leftTable,centerTable,valueTable,fresh]

theorem write_length (z : S) (rule : Rule S) (l m r target N : ℕ) (bound : target<N) :
    (write z rule l m r target).length ≤ 6*N := by
  simp only [write,List.length_append]
  have h₁ := remote_length (i:=l) bound (controlled (leftTable z))
  have h₂ := remote_length (i:=m) bound (controlled (centerTable z))
  have h₃ := remote_length (i:=r) bound (controlled (valueTable z rule))
  omega

theorem write_fits (z : S) (rule : Rule S) {l m r target N : ℕ}
    (hl : l<target) (hm : m<target) (hr : r<target) (bound : target<N) :
    Fits N (write z rule l m r target) := by
  simp [write,remote_fits hl bound,remote_fits hm bound,remote_fits hr bound]

/-- The indices in src designate a previously prepared row; consecutive destinations
start at base. Repeated source indices are allowed, including a shared blank. -/
def sweepRow (z : S) (rule : Rule S) (src : ℕ → ℕ) (base : ℕ) : ℕ → List (Gate (Cell S))
  | 0 => []
  | j+1 => sweepRow z rule src base j ++ write z rule (src j) (src (j+1)) (src (j+2)) (base+j)

theorem sweepRow_eq (z : S) (rule : Rule S) (src : ℕ → ℕ) (base w : ℕ) (x : Tape (Cell S))
    (before : ∀ j, j<w+2 → src j<base) (blank : ∀ j, j<w → x (base+j)=fresh z) :
    let y := run (sweepRow z rule src base w) x
    (∀ j, j<w → (y (base+j)).value =
      rule (x (src j)).value (x (src (j+1))).value (x (src (j+2))).value) ∧
    ∀ k, k<base ∨ base+w≤k → y k=x k := by
  induction w with
  | zero => simp [sweepRow]
  | succ w ih =>
    obtain ⟨ready,unchanged⟩ := ih (fun j h => before j (by omega)) (fun j h => blank j (by omega))
    let y := run (sweepRow z rule src base w) x
    have source (j : ℕ) (h : j<w+3) : y (src j)=x (src j) :=
      unchanged _ (Or.inl (before j (by omega)))
    have freshDest : y (base+w)=fresh z :=
      (unchanged _ (Or.inr (by omega))).trans (blank w (by omega))
    have before' (j : ℕ) (h : j<w+3) : src j<base+w := by
      have := before j (by omega); omega
    simp only [sweepRow,run_append]
    rw [write_eq z rule y (before' w (by omega)) (before' (w+1) (by omega))
      (before' (w+2) (by omega)) freshDest]
    constructor
    · intro j hj
      by_cases e : j=w
      · subst j
        simp [source w (by omega),source (w+1) (by omega),source (w+2) (by omega)]
      · have ne : base+j ≠ base+w := by omega
        simpa [Function.update_of_ne ne] using ready j (by omega)
    · intro k hk
      rw [Function.update_of_ne (by omega : k≠base+w)]
      exact unchanged k (by omega)

theorem sweepRow_resources (z : S) (rule : Rule S) (src : ℕ → ℕ) (base w N : ℕ)
    (before : ∀ j, j<w+2 → src j<base) (bound : base+w≤N) :
    Fits N (sweepRow z rule src base w) ∧ (sweepRow z rule src base w).length ≤ 6*N*w := by
  induction w with
  | zero => simp [sweepRow]
  | succ w ih =>
    have step := ih (fun j h => before j (by omega)) (by omega)
    have below (j : ℕ) (h : j<w+3) : src j<base+w := by have := before j (by omega); omega
    have cap : base+w<N := by omega
    refine ⟨(fits_append ..).mpr ⟨step.1,
      write_fits _ _ (below w (by omega)) (below (w+1) (by omega)) (below (w+2) (by omega)) cap⟩,?_⟩
    simp only [sweepRow,List.length_append,Nat.mul_succ]
    exact Nat.add_le_add step.2 (write_length _ _ _ _ _ _ _ cap)

end PhysicalPnp.ReversibleLine
