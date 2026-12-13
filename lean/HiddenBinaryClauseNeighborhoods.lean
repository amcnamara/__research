/- Hidden basis of a span of edge products over the binary field. -/

namespace HiddenBinaryClauseNeighborhoods

variable {I : Type} [DecidableEq I] (E : I → I → Bool) (X : I → I → Bool)

def covers (a i : I) : Prop :=
  ∀ j, E i j = true → j ≠ a → E a j = true

def coefficient (i j a b : I) : Bool :=
  ((if j = b then X a i else false) ^^ (if j = a then X b i else false)) ^^
  ((if i = b then X a j else false) ^^ (if i = a then X b j else false))

def preserves : Prop :=
  ∀ i j a b, E i j = true → a ≠ b → E a b = false → coefficient X i j a b = false

variable (symm : ∀ i j, E i j = true → E j i = true)
variable (simple : ∀ i, E i i = false)

include symm simple in
theorem graphic :
    preserves E X ↔ ∀ a i, X a i = true → covers E a i := by
  constructor
  · intro h a i x j e ne
    cases eq : E a j with
    | true => rfl
    | false =>
      have ij : i ≠ j := by
        intro u
        subst j
        exact Bool.noConfusion (e.symm.trans (simple i))
      have ia : i ≠ a := by
        intro u
        subst a
        exact Bool.noConfusion (e.symm.trans eq)
      have z := h i j a j e (Ne.symm ne) eq
      rw [coefficient, if_pos rfl, if_neg ne, if_neg ij, if_neg ia, x] at z
      contradiction
  · intro h i j a b e ab neg
    have denied : ∀ r s k l, E r s = true → E k l = false → k ≠ l →
        (if s = l then X k r else false) = false := by
      intro r s k l edge non kl
      by_cases sl : s = l
      · subst s
        rw [if_pos rfl]
        cases z : X k r with
        | false => rfl
        | true => exact Bool.noConfusion ((h k r z l edge (Ne.symm kl)).symm.trans non)
      · exact if_neg sl
    have rev : E b a = false := by
      cases q : E b a with
      | false => rfl
      | true => exact Bool.noConfusion ((symm b a q).symm.trans neg)
    rw [coefficient, denied i j a b e neg ab, denied i j b a e rev (Ne.symm ab),
      denied j i a b (symm i j e) neg ab, denied j i b a (symm i j e) rev (Ne.symm ab)]
    rfl

include symm in
theorem covers_trans {a b c : I} (ab : covers E a b) (bc : covers E b c) :
    covers E a c := by
  intro j edge ne
  by_cases jb : j = b
  · subst j
    by_cases ca : c = a
    · exact ca ▸ edge
    have ac := ab c (symm c b edge) ca
    exact symm b a (bc a (symm a c ac) (Ne.symm ne))
  · exact ab j (bc j edge jb) ne

#print axioms graphic
#print axioms covers_trans
end HiddenBinaryClauseNeighborhoods
