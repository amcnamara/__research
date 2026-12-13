import CubicPrismActivation
import PrismSyndromeAnchorFilter

/-! Contractions through arbitrary orders. The only distance input
is for a scalar word. The legal pair tests include all frozen contexts. -/
namespace IteratedPrismActivation
open CubicPrismActivation PrismSyndromeAnchorFilter

variable {n : Nat} {B : Type}
abbrev Form (n : Nat) := Fin n → Bool
abbrev Table (n : Nat) := List (Fin n) → Bool

def adjacent (P : Blocks (Fin n) B) (d : Nat) (T : Table n) :=
  ∀ (pre post : List (Fin n)), pre.length+post.length=d →
    Legal P (fun j k => T (pre ++ j :: k :: post))

def freeze (T : Table n) (post : List (Fin n)) : Cube (Fin n) :=
  fun i j k => T (i :: j :: k :: post)

theorem frozen {P : Blocks (Fin n) B} {T : Table n} {d : Nat}
    (ok : adjacent P (d+1) T) {post : List (Fin n)} (len : post.length=d) :
    LegalCube P (freeze T post) := by
  constructor
  · intro i
    exact ok [i] post (by simp [len, Nat.add_comm])
  · intro i j k
    exact (ok [] (k::post) (by simp [len])).symm i j

variable (xs : List (Fin n)) (E : List (Form n))
def next (e : Form n) (T : Table n) : Table n :=
  fun w => parity xs (fun i => e i && T (i::w))

theorem preserved {P : Blocks (Fin n) B} {d : Nat} {T : Table n}
    (ok : adjacent P (d+1) T) (e : Form n) :
    adjacent P d (next xs e T) := by
  intro pre post len
  let A : Cube (Fin n) := fun i j k => T ((i::pre) ++ j::k::post)
  have h : ∀ i, Legal P (A i) := fun i => ok (i::pre) post (by simp; omega)
  exact legalContraction h xs e

def eval (e v : Form n) : Bool := parity xs (fun i => e i && v i)

def distance (δ : Nat) :=
  ∀ v : Form n, (∃ i, v i = true) →
    δ ≤ total E (fun e => (eval xs e v).toNat)

theorem linear (e a b : Form n) :
    eval xs e (fun i => xor (a i) (b i)) = xor (eval xs e a) (eval xs e b) := by
  unfold eval
  rw [← parityXor]
  apply congrArg (parity xs)
  funext i
  cases e i <;> simp

theorem support (a b : Form n) :
    total E (fun e => (eval xs e a).toNat) +
    total E (fun e => (eval xs e b).toNat) +
    total E (fun e => (eval xs e (fun i => xor (a i) (b i))).toNat) =
    2 * total E (fun e => (eval xs e a || eval xs e b).toNat) := by
  induction E with
  | nil => rfl
  | cons e es ih =>
    simp only [total, List.map_cons, List.sum_cons, linear] at ih ⊢
    cases eval xs e a <;> cases eval xs e b <;> simp <;> omega

theorem branch (f : Form n → Nat) (a b : Form n) (u : Nat)
    (pay : ∀ e, (eval xs e a || eval xs e b) = true → u ≤ f e) :
    u * total E (fun e => (eval xs e a || eval xs e b).toNat) ≤ total E f := by
  induction E with
  | nil => simp [total]
  | cons e es ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at *
    cases h : (eval xs e a || eval xs e b)
    · simp; omega
    · have he := pay e h
      simp; omega

theorem two (M : Matrix (Fin n)) (h : TwoColumns M) (f : Form n → Nat) (u δ g : Nat)
    (dist : distance xs E δ) (span : 2*g ≤ 3*δ)
    (pay : ∀ e, (∃ k, row xs e M k = true) → u ≤ f e) :
    u*g ≤ total E f := by
  obtain ⟨j,k,ha,hb,hc⟩ := h
  let a : Form n := fun i => M i j
  let b : Form n := fun i => M i k
  have d1 := dist a ha
  have d2 := dist b hb
  have d3 := dist (fun i => xor (a i) (b i)) hc
  have cover := support xs E a b
  have count : g ≤ total E (fun e => (eval xs e a || eval xs e b).toNat) := by omega
  refine Nat.le_trans (Nat.mul_le_mul_left u count) (branch xs E f a b u ?_)
  intro e hit
  apply pay e
  rcases Bool.or_eq_true_iff.mp hit with ia|ib
  · exact ⟨j,ia⟩
  · exact ⟨k,ib⟩

def mass : Nat → Table n → Nat :=
  Nat.rec (motive := fun _ => Table n → Nat)
    (fun T => (T []).toNat)
    (fun _ prev T => total E (fun e => prev (next xs e T)))

theorem layer (d : Nat) (T : Table n) :
    mass xs E (d+1) T = total E (fun e => mass xs E d (next xs e T)) := rfl

theorem heavy {P : Blocks (Fin n) B} {i : Fin n} (absent : Absent P i)
    (δ g : Nat) (dist : distance xs E δ) (span : 2*g ≤ 3*δ)
    {d : Nat} (T : Table n) (ok : adjacent P d T)
    (active : ∃ w : List (Fin n), w.length=d+1 ∧ T (i::w) = true) :
    δ*g^(d+1) ≤ mass xs E (d+2) T := by
  induction d generalizing T with
  | zero =>
    let M : Matrix (Fin n) := fun a b => T [a,b]
    have legal : Legal P M := ok [] [] rfl
    obtain ⟨w,len,on⟩ := active
    cases w with
    | nil => exact False.elim (Nat.zero_ne_add_one _ len)
    | cons j tail =>
      have ht : tail = [] := List.length_eq_zero_iff.mp (Nat.succ.inj len)
      subst tail
      have hi : Active M i := ⟨j, (legal.symm j i).trans on⟩
      have cols := (columnsOrSelection legal ⟨i,hi⟩).resolve_right (fun a => absent _ a hi)
      rw [Nat.pow_one, layer]
      apply two xs E M cols _ δ δ g dist span
      intro e live
      exact dist (fun j => next xs e T [j]) live
  | succ d ih =>
    obtain ⟨w,len,on⟩ := active
    cases w with
    | nil => exact False.elim (Nat.zero_ne_add_one _ len)
    | cons j tail =>
      cases tail with
      | nil => exact False.elim (Nat.zero_ne_add_one _ (Nat.succ.inj len))
      | cons k post =>
        have hp : post.length=d := Nat.succ.inj (Nat.succ.inj len)
        have valid := frozen ok hp
        have cols := firstSlice valid i absent ⟨k,j,on⟩
        rw [Nat.pow_succ, ← Nat.mul_assoc, layer]
        apply two xs E (freeze T post i) cols _ _ δ g dist span
        intro e live
        obtain ⟨r, hit⟩ := live
        apply ih (next xs e T) (preserved xs ok e)
        exact ⟨r::post, congrArg Nat.succ hp, (contractedRow valid.swap xs e i r).trans hit⟩

#print axioms frozen
#print axioms preserved
#print axioms support
#print axioms two
#print axioms heavy
end IteratedPrismActivation
