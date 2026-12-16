import SafeFindSuffix
import SafeFindSource

/-! A singleton passes its bits to the left stack. An empty answer
raises the rejection bit on the right. Neither output uses the data
stack, so nonempty data at halt detects a trailing suffix. -/
namespace SafeFind.Stacks

def transfer : Cmd := .spin .data (.read .data (.put .left true) (.put .left false))
def finish : Cmd := .read .data (.seq transfer (.read .data .skip .skip)) (.put .right false)

def result (a : Answer) : Bits × Bits := match a with
  | [] => ([],[false])
  | w::_ => (w.reverse,[])

theorem moving (w z l : Bits) :
    Runs transfer (serialize w ++ z,l,[]) (z,w.reverse ++ l,[]) (3*w.length+1) := by
  induction w generalizing l with
  | nil => exact stop .data _ (z,l,[])
  | cons b w ih =>
    have move : Runs (.read .data (.put .left true) (.put .left false))
        (b::(serialize w ++ z),l,[]) (serialize w ++ z,b::l,[]) 2 := by
      cases b
      · exact zero .data _ (record .left false (serialize w++z,l,[]))
      · exact one .data _ (record .left true (serialize w++z,l,[]))
    rw [put_cons,put_bit,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.cons_append,List.singleton_append]
    exact (more move (ih _)).slow (by simp; omega)

theorem last (a : Answer) (h : a.length≤1) (z : Bits) :
    Runs finish (serialize a ++ z,[],[]) (z,result a) (3*wt a+6) := by
  rcases a with _ | ⟨x,_|⟨y,xs⟩⟩
  · exact (zero .data _ (record .right false (z,[],[]))).slow (by decide)
  · rw [put_cons,put_nil,List.cons_append,List.append_assoc,List.singleton_append]
    have shut : Runs (.read .data .skip .skip) (false::z,x.reverse,[]) (z,x.reverse,[]) 2 :=
      zero .data _ (idle (z,x.reverse,[]))
    have cut := moving x (false::z) []
    rw [List.append_nil] at cut
    exact (one .data _ (cut.thenDo shut)).slow (by simp [wt_word]; omega)
  · simp at h

def CleanExit (c : Cmd) (n : Bound) (f : Source → Answer) :=
  ∀ p z, machine c n (serialize p ++ z)=([],z,result (f p))

theorem complete {f : Source → Answer} (h : Has f) (safe : ∀ p, Checked p (f p)) :
    ∃ c : Cmd, ∃ n : Bound, CleanExit c n f := by
  obtain ⟨q,b⟩ := h.bounded
  obtain ⟨p,r,cost⟩ := h
  refine ⟨.seq p finish,r+(3*q+6)+1,?_⟩
  intro a z
  have save := (cost a z [] []).thenDo (last (f a) (safe a).1 z)
  apply Runs.done
  apply save.slow
  have le := (inputBound a).trans (show (serialize a).length ≤ (serialize a++z).length by simp)
  have := (b a).trans (q.mono le)
  have := r.mono le
  simp only [Bound.add_eval,Bound.mul_eval]
  change _ ≤ r.eval _ + (3 * q.eval _ + 6) + 1
  omega

def Consumed (s : State) := s.1=[] ∧ s.2.1=[]
def Signal (s : State) := Consumed s ∧ s.2.2.2=[]

theorem framing {c : Cmd} {n : Bound} {f : Source → Answer} (h : CleanExit c n f)
    (w : Bits) : Consumed (machine c n w) ↔ ∃ p : Source, w=serialize p := by
  have exactRecord (p : Source) : machine c n (serialize p)=([],[],result (f p)) := by
    simpa using h p []
  constructor
  · intro exit
    rcases covers (X:=Source) w with ⟨p,z,rfl⟩|⟨p,z,e⟩
    · rw [Consumed,h] at exit
      obtain ⟨_,rfl⟩ := (show ([] : PC)=[] ∧ z=[] from exit)
      exact ⟨p,List.append_nil _⟩
    · have lift := extra (c:=c) (n:=n) (w:=w) (m:=(machine c n w).2) z
        (by rw [← exit.1])
      rw [← e,exactRecord] at lift
      have l := congrArg (fun s : State => s.2.1) lift
      change []=(machine c n w).2.1++z at l
      rw [exit.2,List.nil_append] at l
      exact ⟨p,by rw [e,← l,List.append_nil]⟩
  · rintro ⟨p,rfl⟩
    rw [exactRecord]
    exact ⟨rfl,rfl⟩

#print axioms framing
end SafeFind.Stacks
