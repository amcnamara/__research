import PhysicalPnp.ClauseSyndromeReader
import PhysicalPnp.ClauseWalshCharacters
import Mathlib.SetTheory.Cardinal.Finite

/-! The joint count of legal switch tapes and its exact signed junction-spin
sum. Alternative positions are counted separately even when they have the
same physical effect. -/
namespace PhysicalPnp.ClauseSyndrome.Replica

open ClauseWalsh (character)
open scoped symmDiff BigOperators

def count : List (Cell r)→Signal r→ℕ
  | [],t=>if t=∅ then 1 else 0
  | c::cs,t=>count cs t+count cs (c.left ∆ t)+count cs (c.right ∆ t)

theorem count_bound (cs : List (Cell r)) (t : Signal r) : count cs t≤3^cs.length := by
  induction cs generalizing t with
  | nil=>by_cases h : t=∅ <;> simp [count,h]
  | cons c cs ih=>
    have off:=ih t
    have left:=ih (c.left ∆ t)
    have right:=ih (c.right ∆ t)
    simp only [count,List.length_cons,pow_succ]; omega

private def prepend (k : Choice) (s : Finset (List Choice)) :=
  s.map ⟨List.cons k,fun _ _ e=>(List.cons.inj e).2⟩

private theorem apart (a b : Choice) (ne : a≠b) (s t : Finset (List Choice)) :
    Disjoint (prepend a s) (prepend b t) := by
  apply Finset.disjoint_left.mpr
  intro z x y
  obtain ⟨v,_,rfl⟩:=Finset.mem_map.mp x
  obtain ⟨w,_,e⟩:=Finset.mem_map.mp y
  exact ne (List.cons.inj e).1.symm

private def tapes : List (Cell r)→Signal r→Finset (List Choice)
  | [],t=>if t=∅ then {[]} else ∅
  | c::cs,t=>prepend .off (tapes cs t) ∪
    (prepend .left (tapes cs (c.left ∆ t)) ∪ prepend .right (tapes cs (c.right ∆ t)))

private theorem tape_iff (cs : List (Cell r)) (t : Signal r) (ks : List Choice) :
    ks∈tapes cs t ↔ reading cs ks=some t := by
  induction cs generalizing t ks with
  | nil=>cases ks <;> by_cases h:t=∅ <;> simp [tapes,reading,h,eq_comm]
  | cons c cs ih=>
    cases ks with
    | nil=>simp [tapes,prepend,Finset.mem_map,reading]
    | cons k ks=>
      have eq (x s : Signal r) : x ∆ s=t ↔ s=x ∆ t := by
        constructor
        · intro h; simpa using congrArg (fun z=>x ∆ z) h
        · rintro rfl; simp
      cases k <;> simp [tapes,prepend,Finset.mem_map,reading,ih,Cell.read,Option.map_eq_some_iff,eq]

private theorem how_many (cs : List (Cell r)) (t : Signal r) : (tapes cs t).card=count cs t := by
  induction cs generalizing t with
  | nil=>by_cases h : t=∅ <;> simp [tapes,count,h]
  | cons c cs ih=>
    have ab:=apart .off .left (by decide) (tapes cs t) (tapes cs (c.left ∆ t))
    have ac:=apart .off .right (by decide) (tapes cs t) (tapes cs (c.right ∆ t))
    have bc:=apart .left .right (by decide) (tapes cs (c.left ∆ t)) (tapes cs (c.right ∆ t))
    rw [tapes,Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨ab,ac⟩),Finset.card_union_of_disjoint bc]
    simp only [prepend,Finset.card_map,ih,count,Nat.add_assoc]

theorem card (cs : List (Cell r)) (t : Signal r) :
    Nat.card {ks : List Choice // reading cs ks=some t}=count cs t := by
  have sub : (fun ks=>reading cs ks=some t)=(fun ks=>ks∈tapes cs t) :=
    funext fun ks=>propext (tape_iff cs t ks).symm
  rw [sub,Nat.card_eq_fintype_card,Fintype.card_coe,how_many]

theorem positive (cs : List (Cell r)) (t : Signal r) : 0<count cs t ↔ t∈outputs cs := by
  rw [←how_many,Finset.card_pos,reachable]
  exact exists_congr fun k=>tape_iff cs t k

def factor (c : Cell r) (x : Fin r→Bool) : ℤ := 1+character c.left x+character c.right x

def spin (cs : List (Cell r)) (x : Fin r→Bool) : ℤ := (cs.map (fun c=>factor c x)).prod

theorem spectrum (cs : List (Cell r)) (t : Signal r) :
    (∑ x : Fin r→Bool,character t x*spin cs x)=(2:ℤ)^r*count cs t := by
  induction cs generalizing t with
  | nil=>
    simp only [spin,List.map_nil,List.prod_nil,mul_one,ClauseWalsh.character_trace,count]
    split <;> simp
  | cons c cs ih=>
    have point (x : Fin r→Bool) :
        character t x*spin (c::cs) x=character t x*spin cs x+
          character (c.left ∆ t) x*spin cs x+character (c.right ∆ t) x*spin cs x := by
      change character t x*(factor c x*spin cs x)=_
      simp only [factor,ClauseWalsh.character_symmDiff]
      ring
    simp only [point,Finset.sum_add_distrib,ih,count,Nat.cast_add]
    ring

theorem factor_square (c : Cell r) (x : Fin r→Bool) :
    (factor c x)^2=if ClauseWalsh.parity c.left x=false ∧ ClauseWalsh.parity c.right x=false then 9 else 1 := by
  cases a : ClauseWalsh.parity c.left x <;> cases b : ClauseWalsh.parity c.right x <;>
    norm_num [factor,ClauseWalsh.character,a,b]

theorem spin_square (cs : List (Cell r)) (x : Fin r→Bool) :
    ∃j≤cs.length,(spin cs x)^2=(9:ℤ)^j := by
  induction cs with
  | nil=>exact ⟨0,le_rfl,rfl⟩
  | cons c cs ih=>
    obtain ⟨j,cap,hit⟩:=ih
    change ∃e≤cs.length+1,(factor c x*spin cs x)^2=9^e
    rw [mul_pow,factor_square,hit]
    split
    · exact ⟨j+1,by omega,by rw [pow_succ,mul_comm]⟩
    · exact ⟨j,by omega,one_mul _⟩

def copies (cs : List (Cell r)) (k : ℕ) := (List.replicate k cs).flatten

theorem copies_length (cs : List (Cell r)) (k : ℕ) : (copies cs k).length=k*cs.length := by
  induction k with
  | zero=>simp [copies]
  | succ k ih=>simpa only [copies,List.replicate_succ,List.flatten_cons,List.length_append,Nat.succ_mul,
      Nat.add_comm cs.length] using congrArg (·+cs.length) ih

theorem copies_spin (cs : List (Cell r)) (k : ℕ) (x : Fin r→Bool) : spin (copies cs k) x=(spin cs x)^k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change spin (cs++copies cs k) x=_
    simpa [spin,pow_succ,mul_comm] using congrArg (spin cs x*·) ih

end PhysicalPnp.ClauseSyndrome.Replica
