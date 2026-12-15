import ExtractBus
import Mathlib.Data.Nat.Choose.Basic

/-! The compact public source vector uses lexicographic triples, followed
by the signs in the order 4, 2, 1. Start all names and indices at zero. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}


namespace Print
variable {n i j k a b c : ℕ}

def start (n i : ℕ) := n.choose 3 - (n-i).choose 3
def mid (n i j : ℕ) := start n i + ((n-i-1).choose 2 - (n-j).choose 2)
def rank (n i j k : ℕ) := mid n i j + (k-j-1)

theorem start_mono (h : i ≤ a) : start n i ≤ start n a :=
  Nat.sub_le_sub_left (Nat.choose_le_choose 3 (Nat.sub_le_sub_left h n)) _

theorem mid_mono (h : j ≤ b) : mid n i j ≤ mid n i b :=
  Nat.add_le_add_left (Nat.sub_le_sub_left (Nat.choose_le_choose 2
    (Nat.sub_le_sub_left h n)) _) _

theorem next_start (h : i<n) : start n (i+1) = start n i + (n-i-1).choose 2 := by
  have he : (n-i).choose 3 = (n-i-1).choose 2 + (n-i-1).choose 3 := by
    simpa only [show (n-i-1)+1=n-i by omega] using Nat.choose_succ_succ' (n-i-1) 2
  have hl := Nat.choose_le_choose 3 (Nat.sub_le n i)
  unfold start
  rw [← Nat.sub_sub]
  omega

theorem next_mid (h : i<j) (h' : j<n) :
    mid n i (j+1) = mid n i j + (n-j-1) := by
  have he : (n-j).choose 2 = (n-j-1) + (n-j-1).choose 2 := by
    simpa only [show (n-j-1)+1=n-j by omega,Nat.choose_one_right] using
      Nat.choose_succ_succ' (n-j-1) 1
  have hl := Nat.choose_le_choose 2 (by omega : n-j ≤ n-i-1)
  unfold mid
  rw [← Nat.sub_sub]
  omega

theorem window (h : i<j) (g : j<k) (f : k<n) :
    start n i ≤ rank n i j k ∧ rank n i j k < start n (i+1) ∧
    mid n i j ≤ rank n i j k ∧ rank n i j k < mid n i (j+1) := by
  have hn := next_mid h (g.trans f)
  have hs := next_start (h.trans (g.trans f))
  have ht : mid n i (j+1) ≤ start n (i+1) := by rw [hs]; unfold mid; omega
  have hm : start n i ≤ mid n i j := Nat.le_add_right _ _
  unfold rank
  omega

theorem rank_inj (h : i<j) (g : j<k) (f : k<n) (h' : a<b) (g' : b<c) (f' : c<n)
    (hr : rank n i j k = rank n a b c) : i=a ∧ j=b ∧ k=c := by
  obtain ⟨s,t,u,w⟩ := window h g f
  obtain ⟨s',t',u',w'⟩ := window h' g' f'
  have hia : i=a := by
    rcases lt_trichotomy i a with e|e|e
    · have : start n (i+1) ≤ start n a := start_mono e; omega
    · exact e
    · have : start n (a+1) ≤ start n i := start_mono e; omega
  subst a
  have hjb : j=b := by
    rcases lt_trichotomy j b with e|e|e
    · have : mid n i (j+1) ≤ mid n i b := mid_mono e; omega
    · exact e
    · have : mid n i (b+1) ≤ mid n i j := mid_mono e; omega
  subst b
  unfold rank at hr
  omega

def place (n i j k : ℕ) (u v w : Bit) := 8*rank n i j k + 4*u.val + 2*v.val + w.val

theorem fits (h : i<j) (g : j<k) (f : k<n) (u v w : Bit) :
    place n i j k u v w < 8*n.choose 3 := by
  have hh := (window h g f).2.1
  have := ZMod.val_lt u
  have := ZMod.val_lt v
  have := ZMod.val_lt w
  unfold start at hh
  unfold place
  omega

theorem place_inj (h : i<j) (g : j<k) (f : k<n) (h' : a<b) (g' : b<c) (f' : c<n)
    {u v w u' v' w' : Bit} (he : place n i j k u v w = place n a b c u' v' w') :
    i=a ∧ j=b ∧ k=c ∧ u=u' ∧ v=v' ∧ w=w' := by
  have := ZMod.val_lt u
  have := ZMod.val_lt v
  have := ZMod.val_lt w
  have := ZMod.val_lt u'
  have := ZMod.val_lt v'
  have := ZMod.val_lt w'
  unfold place at he
  obtain ⟨rfl,rfl,rfl⟩ := rank_inj h g f h' g' f' (by omega)
  exact ⟨rfl,rfl,rfl,ZMod.val_injective _ (by omega),ZMod.val_injective _ (by omega),
    ZMod.val_injective _ (by omega)⟩

end Print
#print axioms Print.place_inj

open Print
variable {i j k n : X → ℕ}

theorem Has.two (h : Has r n) : Has r (fun x => (n x).choose 2) :=
  (h.mul (h.minus (Has.const 1)) |>.div (Has.const 2)).congr
    fun _ => (Nat.choose_two_right _).symm

theorem Has.three (h : Has r n) : Has r (fun x => (n x).choose 3) := by
  apply (h.two.mul (h.minus (Has.const 2)) |>.div (Has.const 3)).congr
  intro x
  have he : (n x).choose 3 * 3 = (n x).choose 2 * (n x-2) :=
    Nat.choose_succ_right_eq (n x) 2
  rw [← he,Nat.mul_div_cancel _ (by decide : 0<3)]

theorem Has.rank (hn : Has r n) (hi : Has r i) (hj : Has r j) (hk : Has r k) :
    Has r (fun x => Print.rank (n x) (i x) (j x) (k x)) := by
  have a := hn.minus hi
  have b := hn.minus hj
  have s := hn.three.minus a.three
  have m := s.add (((a.minus (Has.const 1)).two).minus b.two)
  exact m.add ((hk.minus hj).minus (Has.const 1))

theorem Has.place {a b c : X → Bit} (hn : Has r n) (hi : Has r i) (hj : Has r j)
    (hk : Has r k) (ha : Reads r a) (hb : Reads r b) (hc : Reads r c) :
    Has r (fun x => Print.place (n x) (i x) (j x) (k x) (a x) (b x) (c x)) :=
  ((((Has.const 8).mul (hn.rank hi hj hk)).add ((Has.const 4).mul ha.val)).add
    ((Has.const 2).mul hb.val)).add hc.val

def Print.activation {N : ℕ} (F : Form (Fin N)) (addr : ℕ) : Bit :=
  mark (∃ i j k : Fin N, i<j ∧ j<k ∧ ∃ a b c : Bit,
    place N i.val j.val k.val a b c = addr ∧ F i j k a b c)

theorem Print.at_address {N : ℕ} {i j k : Fin N} (F : Form (Fin N))
    (h : i<j) (g : j<k) (u v w : Bit) :
    activation F (place N i.val j.val k.val u v w) = 1 ↔ F i j k u v w := by
  rw [activation,mark_iff]
  constructor
  · rintro ⟨i',j',k',h',g',u',v',w',e,f⟩
    obtain ⟨hi,hj,hk,rfl,rfl,rfl⟩ := place_inj h' g' k'.isLt h g k.isLt e
    simpa [Fin.ext hi,Fin.ext hj,Fin.ext hk] using f
  · exact fun f => ⟨i,j,k,h,g,u,v,w,rfl,f⟩

theorem threeSigns {K pos : X → ℕ}
    {i j k : ∀ x, Fin (count (r x).n (K x))}
    (hK : Has r K) (hp : Has r pos) (hi : Idx r i) (hj : Idx r j) (hk : Idx r k) :
    Knows r fun x => ∃ a b c : Bit,
      place (count (r x).n (K x)) (i x).val (j x).val (k x).val a b c = pos x ∧
      active (r x).matrix (K x) (i x) (j x) (k x) a b c := by
  have hn := (Has.size r).count hK
  apply ExistsBit
  apply ExistsBit
  apply ExistsBit
  exact ((hn.up.up.up.place hi.val.up.up.up hj.val.up.up.up hk.val.up.up.up bitArg.up.up
    bitArg.up bitArg).eq hp.up.up.up).and
    (active_table hK.up.up.up hi.up.up.up hj.up.up.up hk.up.up.up bitArg.up.up bitArg.up bitArg)

set_option maxRecDepth 3000 in
theorem activation_read {K pos : X → ℕ} (hK : Has r K) (hp : Has r pos) :
    Reads r fun x => activation (active (r x).matrix (K x)) (pos x) := by
  have hn := (Has.size r).count hK
  unfold activation
  apply Knows.bit
  apply hn.ex
  apply hn.up.ex
  apply hn.up.up.ex
  refine Knows.and (Idx.arg.up.up.lt Idx.arg.up) (Knows.and (Idx.arg.up.lt Idx.arg) ?_)
  exact threeSigns hK.up.up.up hp.up.up.up Idx.arg.up.up Idx.arg.up Idx.arg

#print axioms Print.at_address
#print axioms activation_read

namespace Print

theorem interval {f : ℕ → ℕ} {a b x : ℕ} (ha : f a ≤ x) (hb : x < f b) (h : a ≤ b) :
    ∃ i, a ≤ i ∧ i < b ∧ f i ≤ x ∧ x < f (i+1) := by
  induction b,h using Nat.le_induction with
  | base => omega
  | succ b h ih =>
    rcases lt_or_ge x (f b) with e|e
    · obtain ⟨i,hi,hb',hx,hx'⟩ := ih e
      exact ⟨i,hi,by omega,hx,hx'⟩
    · exact ⟨b,h,by omega,e,hb⟩

theorem rank_onto {n y : ℕ} (h : y < n.choose 3) :
    ∃ i j k : Fin n, i < j ∧ j < k ∧ rank n i.val j.val k.val = y := by
  obtain ⟨i,_,hi,hl,hr⟩ := interval (f := start n) (x := y) (a := 0) (b := n)
    (by simp [start]) (by simpa [start] using h) (Nat.zero_le n)
  obtain ⟨j,hij,hj,h₁,h₂⟩ := interval (f := mid n i) (x := y) (a := i+1) (b := n)
    (by simpa [mid,← Nat.sub_sub] using hl) (by rw [next_start hi] at hr; simpa [mid] using hr) hi
  rw [next_mid hij hj] at h₂
  exact ⟨⟨i,hi⟩,⟨j,hj⟩,⟨j+1+(y-mid n i j),by omega⟩,hij,
    (show j<j+1+(y-mid n i j) by omega),by dsimp [rank]; omega⟩

theorem place_onto {n y : ℕ} (h : y < 8*n.choose 3) :
    ∃ i j k : Fin n, i < j ∧ j < k ∧ ∃ u v w : Bit, place n i.val j.val k.val u v w = y := by
  obtain ⟨i,j,k,h₁,h₂,h₃⟩ := rank_onto (n := n) (y := y/8) (by omega)
  refine ⟨i,j,k,h₁,h₂,((y/4 : ℕ) : Bit),((y/2 : ℕ) : Bit),(y : Bit),?_⟩
  simp only [place,h₃,ZMod.val_natCast]
  omega

end Print
#print axioms Print.place_onto

end Loop
end
end PublicExtraction
