import SafeFindPrint

namespace SafeFind.Print
open Strip

def pitch (k : ℕ) := 108*(3*k)
def address (k m : ℕ) (t : Tap) := pitch k * (m+t.1) + mark k t.2.1 t.2.2

variable {k b n i j z : ℕ} {r : Row} {rs : Matrix} {v p : Word} {t u : Tap} {F : Formula}

theorem mark_lt (sp : 18*b+10 ≤ k) (lt : j<b) (z : ℕ) : mark k j z < pitch k := by
  unfold pitch mark
  omega

theorem past (p q : Word) (i : ℕ) : bit (p++q) (p.length+i) = bit q i := by
  simp only [bit,List.getD_eq_getElem?_getD,
    List.getElem?_append_right (show p.length ≤ p.length+i by omega),Nat.add_sub_cancel_left]

theorem Result.position (ob : Result k b v rs p) (h : rs[i]?=some r) (j : ℕ)
    (hj : j<pitch k) :
    ∃ z l y, Original l y ∧ Block k b v r l z ∧ bit p (pitch k * i + j) = bit y j := by
  induction ob generalizing i with
  | empty => simp at h
  | @pair r' rs' w y l z size raw seen rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst r'
      refine ⟨z,l,w,raw,seen,?_⟩
      rw [Nat.mul_zero,Nat.zero_add,before (by rwa [raw.length,size])]
    | succ i =>
      obtain ⟨a,d,q,f,g,e⟩ := ih h
      refine ⟨a,d,q,f,g,?_⟩
      rw [Nat.mul_succ,Nat.add_comm _ (pitch k),Nat.add_assoc,
        show pitch k=w.length by rw [raw.length,size]; rfl,past]
      rw [show w.length=pitch k by rw [raw.length,size]; rfl,e]

theorem lookup_dual (h : i<n) (p : Formula) :
    (frame n p)[p.length+i]? = some (dual n i true) := by
  rw [frame,List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by simp),List.length_map,Nat.add_sub_cancel_left,
    List.getElem?_map,List.getElem?_range h]
  rfl

theorem middle_mark (sp : 18*(2*n)+10 ≤ k) (ok : Interior n t) :
    mark k t.2.1 t.2.2 < pitch k := by
  obtain ⟨a,_,c,_⟩ := ok
  exact mark_lt sp (by omega) _

theorem Result.read (body : Result k (2*n) v (frame n F) p)
    (sp : 18*(2*n)+10 ≤ k) (len : v.length=2*n) (ok : Interior n t) :
    bit p (address k F.length t)=true ↔ fires v t := by
  obtain ⟨z,l,y,h,block,e⟩ :=
    body.position (lookup_dual ok.1 F) _ (middle_mark sp ok)
  rw [address,e]
  exact read_row ⟨len,body.rows⟩ ok h block

theorem slot_limit (sp : 18*(2*n)+10 ≤ k) (ok : Interior n t) (m : ℕ) :
    address k m t < pitch k * (m+n+n) := by
  have C := Nat.mul_le_mul_left (pitch k) (show m+t.1+1 ≤ m+n+n by have := ok.1; omega)
  rw [Nat.mul_succ] at C
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (middle_mark sp ok) _) C

theorem block_unique (a b i j d : ℕ) (a0 : a<d) (b0 : b<d)
    (e : d*i+a=d*j+b) : i=j ∧ a=b := by
  rcases Nat.lt_trichotomy i j with hi|rfl|hj
  · have := Nat.mul_le_mul_left d hi
    rw [Nat.mul_succ] at this
    omega
  · exact ⟨rfl,Nat.add_left_cancel e⟩
  · have := Nat.mul_le_mul_left d hj
    rw [Nat.mul_succ] at this
    omega

theorem unique (sp : 18*(2*n)+10 ≤ k) (ht : Interior n t) (hu : Interior n u)
    (m : ℕ) (same : address k m t = address k m u) : t=u := by
  obtain ⟨row,offset⟩ := block_unique _ _ _ _ _ (middle_mark sp ht) (middle_mark sp hu) same
  have a := ht.2.2.2
  have b := hu.2.2.2
  rw [mark,mark] at offset
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

#print axioms Result.read
#print axioms unique
end SafeFind.Print
