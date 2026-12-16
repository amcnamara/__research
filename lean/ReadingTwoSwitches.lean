import SafeFindMeasured

/- The upper long reading at offset 810 of one disabled test. -/
namespace ReadingTwoSwitches
open SafeFind SafeFind.Print SafeFind.Strip

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

theorem two : ∀ x b : Bool,
    bit (toWord (visit true false b x x)) 810 = xor x b := by
  decide +kernel

#print axioms two

variable {rs : Matrix} {r : Row} {v : Word} {k i j n : ℕ}

lemma rowBit (f : Bool) (hi : rs[i]?=some r)
    (room : 18*v.length+10 ≤ k) (hj : j < pitch k) (tail : Word) :
    ∃ g, bit (concatenate k v f rs ++ tail) (pitch k*i+j) =
      bit (toWord (bands k v r g)) j := by
  induction rs generalizing f i with
  | nil => simp at hi
  | cons t l ih =>
    have len : (toWord (bands k v t f)).length = pitch k := by
      rw [word_length,bands_len room]; rfl
    rw [concatenate,List.append_assoc]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst t
      refine ⟨f,?_⟩
      rw [Nat.mul_zero,Nat.zero_add,SafeFind.Strip.before (by omega)]
    | succ i =>
      rw [List.getElem?_cons_succ] at hi
      rw [Nat.mul_succ,Nat.add_comm _ (pitch k),Nat.add_assoc,←len,Print.past,len]
      exact ih false hi

lemma focus (l r t : Trail) (a : ℕ) (lt : a < 108*r.length) :
    bit (toWord (l ++ r ++ t)) (108*l.length+a) = bit (toWord r) a := by
  have L : ∀ s u, toWord (s++u) = toWord s ++ toWord u := by
    intros; simp [toWord]
  rw [L,L,List.append_assoc,←word_length,Print.past,SafeFind.Strip.before (by rwa [word_length])]

def atInner (k j : ℕ) := 108*(k+5+18*j)+810

lemma within (ok : 18*v.length+10 ≤ k) (hj : j<v.length) :
    atInner k j < pitch k := by unfold atInner pitch; omega

lemma position (ok : 18*v.length+10 ≤ k) (hj : j<v.length) (f : Bool) :
    bit (toWord (bands k v r f)) (atInner k j) = bit (toWord (gate v r j)) 810 := by
  let pre := bandA k v r f ++ (blankN 4 ++ openTest r.1) ++
    (List.range j).flatMap (gate v r)
  let more := (List.range' (j+1) (v.length-(j+1))).flatMap (gate v r)
  let post := more ++ shut r.1 ++ lock ++ blankN (k-(18*v.length+10)) ++ bandC k v
  have prelen : pre.length = k+5+18*j := by
    have h := chunk_len j 18 (gate v r) (fun _ => visit_len ..)
    simp only [pre,List.length_append,(lengths ok r f).1,h,blankN_len,in_len]
  have split : List.range v.length = List.range j ++ [j] ++
      List.range' (j+1) (v.length-(j+1)) := by
    conv => lhs; rw [← Nat.add_sub_of_le (show j+1≤v.length by omega),
      List.range_eq_range', ←List.range'_append]
    rw [←List.range_succ,List.range_eq_range']
    simp
  have h : bands k v r f = pre ++ gate v r j ++ post := by
    simp only [bands,bandB,split,List.flatMap_append,List.flatMap_singleton,
      pre,post,more,List.append_assoc]
  rw [h,atInner,←prelen]
  exact focus _ _ _ _ (by simp only [Print.gate,visit_len]; decide)
def query (k m i j : ℕ) := pitch k*(m+i) + atInner k j

lemma gates {p : Formula} (len : v.length=2*n)
    (room : 18*v.length+10 ≤ k) (lo : i<j) (hi : j<n) (tail : Word) :
    bit (concatenate k v true (frame n p) ++ tail) (query k p.length i j) =
      xor (bit v i) (bit v j) := by
  have small : j<v.length := by omega
  obtain ⟨g,h⟩ := rowBit true (lookup_dual (lt_trans lo hi) p) room
    (within room small) tail
  rw [query,h,position room small]
  have bits : Print.gate v (dual n i true) j =
      visit true false (bit v j) (bit v i) (bit v i) := by
    simp [Print.gate, dual, enabled, prefixFlag, lo, Nat.ne_of_lt lo, show i<j+1 by omega,
      show ¬ n+i<j by omega,show ¬ n+i<j+1 by omega, show (j == i) = false by simp; omega,
      show (j == n+i) = false by simp; omega]
  rw [bits,two]

def inspect (a l : ℕ) (p : Source) (i j : ℕ) :=
  query (period a l p) (printed a l p).length (startT a i) (startT a j)

theorem supplied {a : ℕ} {x : Word} (ha : 0<a) (len : x.length=sites a)
    (p : Source) (l z : ℕ) (lo : i<j) (hi : j<sites a) (tail : Word) :
    bit (earlier a l p z x ++ tail) (inspect a l p i j) = xor (bit x i) (bit x j) := by
  have size : (emit a l z x).length = 2*names a := by
    rw [emit,rails_len,lift_size ha]
  have bound := room a l p
  rw [←size] at bound
  have atT (r : ℕ) (h : r < sites a) :
      bit (emit a l z x) (startT a r) = bit x r := by
    have lim := target_bound h
    rw [←take_known (show startT a r < names a by omega), ←target_read h]
    exact congrArg (fun w => bit w r) (emit_view ha len l z)
  have ip : startT a i < startT a j := by unfold startT; omega
  have jp := target_bound hi
  rw [earlier,expand,List.append_assoc,inspect,chart,
    gates size bound ip (show startT a j < names a by omega),
    atT _ (lt_trans lo hi),atT _ hi]

#print axioms gates
#print axioms supplied
end ReadingTwoSwitches
