import SafeFindOriginal

/-! Refusal tests. The two live examples have the same history, bank
and core as the dead example. Reading all the bits and then responding
independently of them can still destroy the only target. -/
namespace SafeFind.Trials

def emptySource : Source := (2,[[]])
def force (a b : Bool) : Source := (2,[[(0,a)],[(1,b)]])
def S : Schedule := fun _ => 1
def D : Schedule := fun _ => 0
def offer (p : Source) : Order := issue S D p []

def complete : Bank := [((0,1),[
  ((false,false),[[false,false]]),((false,true),[[false,true]]),
  ((true,false),[[true,false]]),((true,true),[[true,true]])])]

def ask (p : Source) : Order := (true,(p,[],complete,[(0,1)]),[],[])

set_option maxRecDepth 20000

theorem dead_request : offer emptySource = ask emptySource := by rfl

theorem live_requests (a b : Bool) : offer (force a b) = ask (force a b) := by
  cases a <;> cases b <;> rfl

theorem no_target : ¬∃ w, Good emptySource w := by
  rintro ⟨w,_,_,h⟩
  obtain ⟨_,mem,_⟩ := h [] (by simp [emptySource])
  exact List.not_mem_nil mem

def answer (v : Word) : Machine.Table := [
  ((1,[],[false]),(1,[],[])), ((1,[],[true]),(1,[],[])), ((1,[],[]),(0,[],v))]

theorem scan (v x : Word) (n : ℕ) :
    Machine.run (answer v) x n =
      if n≤x.length then (1,[],x.drop n) else (0,[],v) := by
  induction n with
  | zero => simp [Machine.run,advance,Machine.load]
  | succ n ih =>
    change Machine.tick (answer v) (Machine.run (answer v) x n) = _
    rw [ih]
    by_cases small : n<x.length
    · rw [if_pos small.le,if_pos (show n+1 ≤ x.length from small),← List.tail_drop]
      have ne : x.drop n ≠ [] := by simp; omega
      obtain ⟨b,l,h⟩ := List.exists_cons_of_ne_nil ne
      rw [h]
      cases b <;> rfl
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt small) with gt|eq
    · rw [if_neg (by omega),if_neg (by omega)]
      rfl
    · rw [if_pos eq.ge,if_neg (by omega),← eq,List.drop_length]
      change (0,[],v ++ []) = (0,[],v)
      simp

theorem clocks (v x : Word) :
    Machine.call (answer v) .arg x = [] ∧
    Machine.call (answer v) (.arg+1) x = v := by
  simp [Machine.call,scan,Machine.extract]

def responding (v : Word) : Rule :=
  reader serialize (answer v) (.arg+1)

theorem decode (v : Word) (q : Query) :
    responding v q = parse q.1.1 v := by
  unfold responding reader
  rw [(clocks ..).2]

theorem immediate (c : Machine.Table) (x : Word) :
    Machine.call c 0 x = [] := rfl

def deny (u v : Bool) : Word := serialize (((0,1),(u,v)) : Ban)

theorem proper_replies (a b : Bool) :
    solve S D (responding (deny a b)) emptySource = [] :=
  rejects (show 0 < S emptySource.1 from Nat.zero_lt_one) _ _ no_target

theorem one_call (r : Rule) :
    due S D r emptySource 0 = true ∧
    ∀ t, 0 < t → due S D r emptySource t = false := by
  refine ⟨by change (true && (offer emptySource).1) = true; rw [dead_request]; rfl,?_⟩
  intro t ht
  apply Bool.eq_false_iff.mpr
  intro ask
  have := (request_trace (p:=emptySource) (S:=S) (D:=D) (rule:=r)
    (i:=t) Nat.zero_lt_one ask).1
  change t < 1 at this
  omega

def direct (x : Word) : Rule := fun q => parse q.1.1 x

theorem direct_eq (v : Word) : responding v = direct v := funext (decode v)

theorem honest_and_unsafe (a b : Bool) :
    solve S D (responding (deny a b)) (force a b) = [] ∧
    solve S D (responding (deny (!a) b)) (force a b) = [[a,b]] := by
  rw [direct_eq,direct_eq]
  cases a <;> cases b <;> decide

theorem bad_inputs :
    parse 2 (deny true true ++ [false]) = [] ∧
    parse 2 (serialize (((1,0),(true,false)) : Ban)) = [] ∧
    parse 2 (serialize (((0,2),(true,true)) : Ban)) = [] ∧
    validate [(0,1)] [((0,1),false,false),((0,1),false,true)] = [] := by decide

theorem thin_or_empty :
    (issue (fun _ => 2) D emptySource []).1 = false ∧
    (issue S (fun _ => 1) emptySource []).1 = false ∧
    (issue S D (0,[]) []).1 = false := by decide

#print axioms one_call
#print axioms honest_and_unsafe
#print axioms clocks
end SafeFind.Trials
