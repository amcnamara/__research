import Std

namespace TwoSteps

abbrev F := Fin 3

theorem flux : ∀ a b c d e : F,
    a+b=c+d → a+b+e=c+e+d := by
  decide +kernel

theorem localPair : ∀ t u v w : F,
    (t-u-v=u ∨ t-v-w=w) ↔ (v-w=t ∨ v-u=t) := by
  decide +kernel

theorem nextValue : ∀ t u v w : F,
    t ≠ 0 → (v-w=t ∨ v-u=t) → v-u=(0-t) → w-v=(0-t) := by
  decide +kernel

theorem noWrap : ∀ x y t : F, t ≠ 0 → x+y*t=x → y=0 := by
  decide +kernel

theorem successor : ∀ x y t z : F, z-(x+y*t)=t → z=x+(y+1)*t := by
  decide +kernel

def residue (j : Nat) : F := ⟨j%3,by omega⟩

theorem advance (j : Nat) : residue (j+1)=residue j+1 := by
  apply Fin.ext
  change (j+1)%3=(j%3+1)%3
  omega

theorem divisibility (n : Nat) (b : Nat → F)
    (per : ∀ i, b (i+n)=b i) (i : Nat) (t : F) (ht : t ≠ 0)
    (run : ∀ j, b (i+j+1)-b (i+j)=t) : n%3=0 := by
  have eqn : ∀ j : Nat, b (i+j)=b i + residue j*t := by
    intro j
    induction j with
    | zero => exact (show ∀ x y : F, x=x+0*y by decide +kernel) _ _
    | succ j ih =>
      have h := run j
      rw [ih] at h
      rw [advance]
      exact successor _ _ _ _ h
  have q := eqn n
  rw [per] at q
  have z := noWrap _ _ _ ht q.symm
  exact congrArg Fin.val z

theorem cycle (n : Nat) (b : Nat → F) (t : F) (ht : t ≠ 0)
    (per : ∀ i, b (i+n)=b i)
    (rule : ∀ i, b (i+1)-b i=t ∨ b (i+1)-b (i+2)=t) :
    n%3=0 := by
  by_cases forward : ∀ j, b (j+1)-b j=t
  · exact divisibility n b per 0 t ht (fun j => forward (0+j))
  · have failure : ∃ j, b (j+1)-b j≠t := Classical.byContradiction fun h =>
      forward fun j => Classical.byContradiction fun f => h ⟨j,f⟩
    obtain ⟨j,h⟩ := failure
    have nn : (0-t) ≠ 0 := (show ∀ x : F, x≠0 → (0-x)≠0 by decide +kernel) _ ht
    apply divisibility n b per (j+1) ((0-t)) nn
    intro r
    induction r with
    | zero =>
      exact (show ∀ x y z : F, x-y=z → y-x=(0-z) by decide +kernel) _ _ _
        ((rule j).resolve_left h)
    | succ r ih =>
      exact nextValue _ _ _ _ ht (rule (j+1+r)).symm ih

theorem normalize : ∀ x a b : F,
    let u := a+b
    (a+u)+(b+u)=0 ∧ x+u=x+a+b := by
  decide +kernel

#print axioms flux
#print axioms localPair
#print axioms nextValue
#print axioms divisibility
#print axioms cycle
#print axioms normalize

end TwoSteps
