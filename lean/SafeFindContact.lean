import SafeFindSeams

/-! Recover a specific signed name. The common prefix may contain
arbitrary permitted private choices. -/
namespace SafeFind.Print
open TwoIndependentStripReadings Strip
open ProgrammedMatchingStrip (observed flag left right)

variable {i j k b : ℕ} {s t : PairState} {u v : Bool} {l : Trail} {w : Word}

theorem focus (h : Walk (flag true u) (flag true u) l)
    (e : l.map col = ProgrammedMatchingStrip.test true false v v) :
    ∃ p a q, l=p++[a]++q ∧ p.length=8 ∧
      1-middle a ∈ observed u v := by
  rw [ProgrammedMatchingStrip.test] at e
  obtain ⟨m,r,y,rfl,a,g,x,d⟩ := h.splitAt e
  obtain ⟨n,p,f,rfl,c,b,c',b'⟩ := a.splitAt x
  have len : p.length=8 :=
    (List.length_map ..).symm.trans ((congrArg List.length c').trans rfl)
  cases b with
  | stay => contradiction
  | @hop _ z _ col' l' ok rest =>
    rw [List.map_cons,List.cons.injEq] at b'
    obtain ⟨eq,tail⟩ := b'
    change col'=ProgrammedMatchingStrip.middle v v at eq
    subst col'
    have nil := List.map_eq_nil_iff.mp tail
    subst l'
    cases rest
    refine ⟨p,_,y,rfl,len,List.mem_flatMap.mpr ⟨n,?_,?_⟩⟩
    · exact List.contains_iff_mem.mp (c.reads c')
    · refine List.mem_filterMap.mpr ⟨_,ok,?_⟩
      rw [if_pos (show (paths _ _).contains _ = true from g.reads d)]
      simp [middle,col,next,ProgrammedMatchingStrip.middle]

theorem recover_signal {a : Hop} {p q : Trail} (h : Original (p++[a]++q) w) (z : F) :
    bit w (108*p.length+9+3*z.val)=true ↔ middle a+2=z := by
  obtain ⟨b,d,rfl,x,_⟩ := h.split
  obtain ⟨c,e,rfl,u,v⟩ := x.split
  cases v with
  | add f y =>
    cases y
    rw [List.append_nil,List.append_assoc,bit,List.getD_eq_getElem?_getD,
      List.getElem?_append_right (show c.length ≤ _ by rw [u.length]; omega),
      u.length,show 108*p.length+9+3*z.val-108*p.length=9+3*z.val by omega,
      List.getElem?_append_left (by rw [(valid_column f).2.1]; omega)]
    exact (valid_column f).2.2 _

def mark (k j z : ℕ) := 108*(k+5+18*j+8)+9+3*((3-z)%3)

theorem extract_sum (h : Original l w) (atTest :
    Segment l (k+5+18*j) (flag true u) (flag true u)
      (ProgrammedMatchingStrip.test true false v v)) (z : ℕ) (hz : z<3) :
    ∃ a ∈ observed u v, bit w (mark k j z)=true ↔ a.val=z := by
  obtain ⟨r,g,s,rfl,q,p,m⟩ := atTest
  obtain ⟨t,a,d,rfl,sz,found⟩ := focus p m
  have all : Original (r++t++[a]++(d++s)) w := by simpa only [List.append_assoc] using h
  have result := recover_signal all (0-⟨z,hz⟩)
  rw [List.length_append,q,sz] at result
  have rule : ∀ a c:F, a+2=0-c ↔ 1-a=c := by decide
  rw [rule,Fin.ext_iff] at result
  refine ⟨_,found,?_⟩
  exact result

theorem read_row {v : Word} {n : ℕ} {p : Formula} {t : Tap} {z : ℕ → Bool}
    (ok : Covers n (frame n p) v) (pos : Interior n t)
    (h : Original l w) (seen : Block k (2*n) v (dual n t.1 true) l z) :
    bit w (mark k t.2.1 t.2.2)=true ↔ fires v t := by
  have e := observed_at ok pos seen.policy
  dsimp only at e
  obtain ⟨a,b,c,d⟩ := e
  obtain ⟨lt,_,hi,sz⟩ := pos
  have hit := seen.pieces t.2.1 (by omega)
  simp only [a,b,c] at hit
  obtain ⟨value,hv,iff⟩ := extract_sum h hit t.2.2 sz
  rw [a] at d
  exact iff.trans (d value (List.contains_iff_mem.mpr hv))

#print axioms read_row
end SafeFind.Print
