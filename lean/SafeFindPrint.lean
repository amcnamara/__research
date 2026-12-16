import SafeFindContact

/-! Raw clauses evaluated in strip order. A seam carries a pair of
long colours and a list of returned colours. Only positions below b
in each line are used. The last seam meets the first. -/
namespace SafeFind.Print
open TwoIndependentStripReadings Strip

inductive Series (k b : ℕ) :
    Bool → Matrix → Line → Line → PairState → PairState → Word → Prop where
  | done (f : Bool) (v : Line) (t : PairState) : Series k b f [] v v t t []
  | more {f : Bool} {r : Row} {rs : Matrix} {v u w : Line} {s t m : PairState}
      {p q : Word} {l : Trail} {x : Crossings}
      (head : l.map col = pattern k b r f v u x)
      (along : Glued s m l) (bits : Original l p)
      (rest : Series k b false rs u w m t q) :
      Series k b f (r::rs) v w s t (p++q)

def Body (k b : ℕ) (rs : Matrix) (word : Word) :=
  ∃ v s, Series k b true rs v v s s word

inductive Result (k b : ℕ) (v : Word) : Matrix → Word → Prop where
  | empty : Result k b v [] []
  | pair {r : Row} {rs : Matrix} {w y : Word} {l : Trail} {z : ℕ → Bool} :
      l.length=3*k → Original l w → Block k b v r l z → Result k b v rs y →
      Result k b v (r::rs) (w++y)

variable {k b : ℕ} {r : Row} {rs : Matrix} {s t : PairState} {f : Bool}
    {p q v : Word} {u w : Line} {x : Crossings}

theorem pattern_size (sp : 18*b+10 ≤ k) :
    (pattern k b r f u w x).length=3*k := by
  have cLen := chunk_len b 18 (fun i => lastBlock (w i) (x i))
    (fun _ => by simp [lastBlock,pads,G,resetter])
  have bLen := block_length b r x
  unfold blockList at bLen
  simp only [pattern,List.length_append,rowA_size sp,rowB,rowC,bLen,cLen,pads,
    List.length_replicate,List.length_cons,List.length_nil,show resetter.length=4 from rfl]
  omega

theorem same_line (e : ∀ i, i<b → u i=w i ∧ u i≠0) : binary b u = binary b w := by
  apply List.map_congr_left
  intro i hi
  rw [(e i (List.mem_range.mp hi)).1]

theorem Series.decodeRows (ok : Series k b f rs u w s t p)
    (sp : 18*b+10 ≤ k) (start : f=false → s=A) :
    Result k b (binary b u) rs p := by
  induction ok with
  | done => exact .empty
  | more head along bits _ ih =>
    obtain ⟨_,rfl,eq,z,block⟩ := recover_row sp (along.walk bits) head start
    have len := (List.length_map ..).symm.trans
      ((congrArg List.length head).trans (pattern_size sp))
    refine .pair len bits block ?_
    rw [same_line eq]
    exact ih (fun _ => rfl)

theorem Result.rows (ob : Result k b v rs p) : ∀ r ∈ rs, OnRow v r := by
  induction ob with
  | empty => simp
  | pair _ _ block _ ih => exact List.forall_mem_cons.mpr ⟨row_value block.policy,ih⟩

theorem Result.size (ob : Result k b v rs p) : p.length=108*(3*k)*rs.length := by
  induction ob with
  | empty => simp
  | pair len h _ _ ih =>
    rw [List.length_append,h.length,len,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem Body.target {n : ℕ} (ok : Body k (2*n) rs p) (sp : 18*(2*n)+10 ≤ k) :
    ∃ v, Covers n rs v ∧ Result k (2*n) v rs p := by
  obtain ⟨u,s,h⟩ := ok
  have received := h.decodeRows sp (by simp)
  exact ⟨_,⟨bin_size ..,received.rows⟩,received⟩

def concatenate (k : ℕ) (v : Word) : Bool → Matrix → Word
  | _, [] => []
  | f,r::rows => toWord (bands k v r f) ++ concatenate k v false rows

theorem supply (width : Narrow v.length rs) (ok : ∀ r ∈ rs, OnRow v r)
    (f : Bool) (k : ℕ) :
    Series k v.length f rs (railsAt v) (railsAt v) A A (concatenate k v f rs) := by
  induction rs generalizing f with
  | nil => exact .done f _ _
  | cons r rs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
    obtain ⟨c,d⟩ := List.forall_mem_cons.mp width
    have h := horizontal (choose_flags c a) k f
    exact .more (canonical ..) h.glued (original h) (ih d b false)

theorem produce {n : ℕ} (width : Narrow (2*n) rs) (ok : Covers n rs v)
    (sp : 18*(2*n)+10 ≤ k) :
    Body k (2*n) rs (concatenate k v true rs) ∧ Result k (2*n) v rs (concatenate k v true rs) := by
  rw [←ok.1] at sp width ⊢
  have series := supply width ok.2 true k
  refine ⟨⟨_,_,series⟩,?_⟩
  have result := series.decodeRows sp (by simp)
  rwa [bin_rails] at result

#print axioms Body.target
#print axioms produce
end SafeFind.Print
