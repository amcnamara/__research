import SafeFindPathRun

namespace SafeFind.Trace
variable {p : Source} {S D : Schedule} {rule : Rule} {i : ℕ}

theorem change (pos : 0<S p.1) (D : Schedule) (rule : Rule) (i : ℕ) :
    Current p (run S D rule p (i+1)) ↔
      Current p (run S D rule p i) ∧ Paid S D rule p i := by
  have legal := (invariant (p:=p) pos D rule i).legal
  rw [run_succ]
  unfold step
  dsimp only
  cases go : (run S D rule p i).1
  · exact ⟨fun ok => ⟨ok,fun _ _ _ ask => (Bool.false_ne_true
       (go.symm.trans ask.active)).elim⟩,And.left⟩
  · rw [if_pos rfl]
    unfold move act
    let h := (run S D rule p i).2.1
    have still : Current p (run S D rule p i) ↔ Live p h := by simp [Current,go,h]
    rw [still]
    cases send : (issue S D p (run S D rule p i).2.1).1
    · rw [if_neg (by decide),local_only pos legal send]
      refine ⟨fun win => ⟨win,?_⟩,And.left⟩
      intro h' r g ask
      have ask' := ask.call
      rw [←ask.past,send] at ask'
      contradiction
    · obtain ⟨r,g,q,ready⟩ := public_call S D pos legal send
      rw [if_pos rfl,q]
      dsimp only
      rw [response]
      refine ⟨?_,fun both => both.2 h r g ⟨go,rfl,send,q⟩ both.1⟩
      intro correct
      obtain ⟨b,out,mem,live⟩ := correct
      refine ⟨before live,?_⟩
      rintro h' r' g' ⟨_,rfl,_,data⟩ _
      obtain ⟨rfl,rfl⟩ : r'=r ∧ g'=g := by simpa using data.symm.trans q
      exact ⟨b,out,mem,live⟩

theorem at_index (pos : 0<S p.1) (D : Schedule) (rule : Rule) (k : ℕ) :
    Current p (run S D rule p k) ↔ Live p [] ∧ ∀ i<k, Paid S D rule p i := by
  induction k with
  | zero => simp [Current]
  | succ k ih =>
    rw [change pos,ih]
    exact ⟨fun ⟨⟨live,all⟩,last⟩ => ⟨live,fun i hi =>
      if eq : i=k then eq.symm ▸ last else all i (by omega)⟩,
      fun ⟨live,all⟩ => ⟨⟨live,fun i hi => all i (by omega)⟩,all k (by omega)⟩⟩

theorem exact_path (pos : 0<S p.1) (D : Schedule) (rule : Rule) :
    solve S D rule p ≠ [] ↔ Live p [] ∧ Along S D rule p := by
  have stop := stopped (p:=p) pos D rule
  have iff := at_index (p:=p) pos D rule (fuel p)
  rw [Current,stop,if_neg (by decide)] at iff
  refine iff.trans ⟨fun ⟨l,all⟩ => ⟨l,?_⟩,fun ⟨l,all⟩ => ⟨l,fun i _ => all i⟩⟩
  intro i h r g ask
  have ci := (ask.shape pos).1
  have small : i<fuel p := by rw [fuel,number_edges]; omega
  exact all i small _ _ _ ask

/-- The only place to look for a failed live answer is on the actual
trajectory, strictly before the number of unordered pairs. -/
theorem failure (pos : 0<S p.1) (hit : Live p []) (miss : solve S D rule p=[]) :
    ∃ i h r g, Asked S D rule p i h r g ∧ i < p.1.choose 2 ∧ Live p h ∧
       (∀ j < i, Paid S D rule p j) ∧ ¬Keeps p h g (rule (p,h,r,g)) := by
  classical
  have bad : ∃ i, ¬Paid S D rule p i := by
    by_contra! all
    exact (exact_path pos D rule).mpr ⟨hit,all⟩ miss
  let i := Nat.find bad
  have prev : ∀ j < i, Paid S D rule p j := fun _ small =>
    not_not.mp (Nat.find_min bad small)
  have q : ¬Paid S D rule p i := Nat.find_spec bad
  unfold Paid at q
  push_neg at q
  obtain ⟨h,r,g,ask,live,waste⟩ := q
  exact ⟨_,_,_,_,ask,(ask.shape pos).1,live,
    prev,waste⟩

#print axioms exact_path
#print axioms failure
end SafeFind.Trace
