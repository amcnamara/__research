import SafeFindCuts

/-! Track a possible flag sequence of any horizontal walk. The two
local inputs need not agree before the walk is considered. -/
namespace SafeFind.Print
open TwoIndependentStripReadings
open Strip (Row enabled)
open ProgrammedMatchingStrip (flag rail test physical)
variable {s t : PairState} {l : Trail} {u v : List Column}

theorem Walk.splitAt (ok : Walk s t l) (e : l.map col = u ++ v) :
    ∃ i p q, l=p++q ∧ Walk s i p ∧ Walk i t q ∧ p.map col=u ∧ q.map col=v := by
  obtain ⟨p,q,rfl,a,b⟩ := List.map_eq_append_iff.mp e
  obtain ⟨i,c,d⟩ := ok.cut
  exact ⟨i,p,q,rfl,c,d,a,b⟩

theorem Walk.reads (ok : Walk s t l) (e : l.map col = u) : pass s u t :=
  e ▸ ok.passable

def decode (r : F) := r==2

theorem restored (r : F) (nz : r ≠ 0) : rail (decode r) = r := by
  revert r
  decide

theorem open_block (s e : Bool) {i j : F} {x : Cross} (a : Enters i x)
    (b : Leaves j x) :
    testBlock s e x = test s e (decode i) (decode j) := by
  have rule : ∀ s e r t : Bool, testBlock s e (rail r+1,rail r,rail t,rail t)=test s e r t := by
    decide
  obtain ⟨p,c,d,f⟩ := x
  simp only [Enters] at a
  simp only [Leaves] at b
  obtain ⟨ni,rfl,rfl⟩ := a
  obtain ⟨nj,rfl,rfl⟩ := b
  rw [← rule,restored _ ni,restored _ nj]

def Segment (l : Trail) (i : ℕ) (s t : PairState) (u : List Column) : Prop :=
  ∃ p g q, l=p++g++q ∧ p.length=i ∧ Walk s t g ∧ g.map col=u

theorem Segment.extend {i : ℕ} (h : Segment l i s t u) (right : Trail) :
    Segment (l++right) i s t u := by
  obtain ⟨p,g,q,rfl,a,b,c⟩ := h
  exact ⟨p,g,q++right,List.append_assoc ..,a,b,c⟩

def blockList (b : ℕ) (r : Row) (x : Crossings) :=
  (List.range b).flatMap fun j => testBlock r.1 (enabled r j) (x j)

theorem block_length (b : ℕ) (r : Row) (x : Crossings) :
    (blockList b r x).length = 18*b :=
  chunk_len _ _ _ fun i => by
    simp [testBlock,ProgrammedMatchingStrip.wire]

def Follow (r : Row) (v : Line) (x : ℕ → Bool) (l : Trail) (i : ℕ) :=
  (x (i+1)=true → x i=true ∨ enabled r i=true ∧ decode (v i)=r.1) ∧
  Segment l (18*i) (flag r.1 (x i)) (flag r.1 (x (i+1)))
    (test r.1 (enabled r i) (decode (v i)) (decode (v i)))

theorem consume {n : ℕ} {r : Row} {x : Crossings} {v w : Line}
    (a : ∀ i, i<n → Enters (v i) (x i)) (b : ∀ i, i<n → Leaves (w i) (x i))
    (ok : Walk (flag r.1 false) t l) (shape : l.map col = blockList n r x) :
    ∃ z : ℕ → Bool, z 0=false ∧ t=flag r.1 (z n) ∧
      ∀ i, i<n → v i = w i ∧ Follow r v z l i := by
  induction n generalizing t l with
  | zero =>
    have nil : l=[] := List.map_eq_nil_iff.mp shape
    subst l
    cases ok
    exact ⟨fun _ => false,rfl,rfl,by intro i hi; omega⟩
  | succ n ih =>
    rw [blockList,List.range_succ,List.flatMap_append,List.flatMap_singleton] at shape
    obtain ⟨m,p,q,rfl,h1,h2,e1,e2⟩ := ok.splitAt shape
    obtain ⟨z,z0,rfl,old⟩ :=
      ih (fun i hi => a i (by omega)) (fun i hi => b i (by omega)) h1 e1
    have ha := a n (by omega)
    have hb := b n (by omega)
    rw [open_block _ _ ha hb] at e2
    obtain ⟨agree,step⟩ := (physical ..).mp (h2.reads e2)
    have eq : v n=w n := (restored _ ha.1).symm.trans
      ((congrArg rail agree).trans (restored _ hb.1))
    rw [← eq] at e2
    have choose : ∃ d : Bool, t=flag r.1 d ∧ (d=true → z n=true ∨
        enabled r n=true ∧ decode (v n)=r.1) := by
      rcases step with e|⟨e,g⟩
      · exact ⟨false,e,by simp⟩
      · exact ⟨true,e,fun _ => g⟩
    obtain ⟨d,rfl,rule⟩ := choose
    refine ⟨fun i => if i=n+1 then d else z i,by simp [z0],by simp,?_⟩
    intro i hi
    simp only [Follow,if_neg (show i≠n+1 by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt|rfl
    · obtain ⟨agr,past,f⟩ := old i lt
      rw [if_neg (show i+1≠n+1 by omega)]
      exact ⟨agr,past,f.extend q⟩
    · rw [if_pos rfl]
      have len : p.length=18*i :=
        (List.length_map ..).symm.trans ((congrArg List.length e1).trans (block_length ..))
      exact ⟨eq,rule,p,q,[],(List.append_nil _).symm,len,h2,e2⟩

end SafeFind.Print
