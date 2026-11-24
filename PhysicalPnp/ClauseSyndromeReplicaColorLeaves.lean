import PhysicalPnp.ClauseSyndromeReplicaColor
import Mathlib.Data.Fin.Tuple.Basic

/-! Eliminate fresh degree-one junctions in the experiment modulo three.
A free pair has exactly three ordinary extensions at every
old coloring. A single free site yields one parity sign modulo three. -/
namespace PhysicalPnp.ClauseSyndrome.Replica.Color

abbrev Triple (r : ℕ) := Fin r × Fin r × Fin r

def lift (es : List (Triple r)) : List (Triple (r+1)) := es.map fun (i,j,k)=>(i.succ,j.succ,k.succ)

def leaf (es : List (Triple r)) (i j : Fin r) : List (Triple (r+1)) := (i.succ,j.succ,0)::lift es

def leaves (es : List (Triple r)) (i : Fin r) : List (Triple (r+2)) :=
  (i.succ.succ,(0 : Fin (r+1)).succ,0)::lift (lift es)

private theorem lifted (es : List (Triple r)) (b : Bool) (x : Fin r→Bool) :
    (lift es).all (mixed · (Fin.cons b x))=es.all (mixed · x) := by
  simp [lift,List.all_map,mixed,Function.comp_def]

private theorem split {R : Type*} [AddCommMonoid R] (f : (Fin (r+1)→Bool)→R) :
    (∑x,f x)=∑x : Fin r→Bool,(f (Fin.cons false x)+f (Fin.cons true x)) := by
  rw [←(Fin.consEquiv (fun _ : Fin (r+1)=>Bool)).sum_comp f,Fintype.sum_prod_type,Fintype.sum_bool,
    Finset.sum_add_distrib]
  exact add_comm _ _

def sign (b : Bool) : ZMod 3 := if b then -1 else 1

/-- All dependence on the old sites is permitted in the weight. An unmarked
leaf leaves the sign of the two old sites. A marked leaf imposes equality. -/
theorem remove_leaf (es : List (Triple r)) (i j : Fin r) (mark : Bool)
    (weight : (Fin r→Bool)→ZMod 3) :
    (∑x∈properColors (leaf es i j),weight (Fin.tail x)*(if mark then sign (x 0) else 1))=
      ∑x∈properColors es,weight x*
        (if mark then (if x i=x j then -sign (x i) else 0) else sign (x i)*sign (x j)) := by
  simp only [properColors,Finset.sum_filter]
  rw [split]
  apply Finset.sum_congr rfl
  intro x _
  simp only [leaf,List.all_cons]
  simp only [lifted]
  cases h : es.all (mixed · x) <;> cases hi : x i <;> cases hj : x j <;> cases mark <;>
    simp [mixed,Fin.tail_cons,hi,hj,h,sign] <;> ring_nf
  all_goals rw [show (2:ZMod 3)=-1 by decide,mul_neg_one]

theorem three_extensions (es : List (Triple r)) (i : Fin r) :
    (properColors (leaves es i)).card=3*(properColors es).card := by
  have form {n : ℕ} (f : List (Triple n)) :
      (properColors f).card=∑x : Fin n→Bool,if f.all (mixed · x) then (1:ℕ) else 0 := by
    simp [properColors,Finset.sum_boole]
  rw [form,form,split,split,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [leaves,List.all_cons]
  simp only [lifted]
  cases h : es.all (mixed · x) <;> cases hi : x i <;> simp [mixed,hi,h]

theorem residue_zero (es : List (Triple r)) (i : Fin r) :
    (count (copies (triples (leaves es i)) 2) ∅)%3=0 := by
  have eq:=color_count (leaves es i)
  rw [three_extensions,Nat.cast_mul] at eq
  have zero : ((3:ℕ):ZMod 3)=0 := by decide
  rw [zero,zero_mul] at eq
  have nz : (2:ZMod 3)^(r+2)≠0 := pow_ne_zero _ (by decide)
  have exactZero:=(mul_eq_zero.mp eq).resolve_left nz
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp exactZero)

end PhysicalPnp.ClauseSyndrome.Replica.Color
