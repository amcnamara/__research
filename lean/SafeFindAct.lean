import SafeFindIssue

namespace SafeFind

def act (rule : Rule) (o : Order) : Action :=
  if o.1 then (validate o.2.1.2.2.2 (rule o.2.1),[]) else o.2.2

def move (S D : Schedule) (rule : Rule) (p : Source) (h : History) :=
  act rule (issue S D p h)

variable {p : Source} {h : History} {S D : Schedule} {rule : Rule}

theorem answered {r : Bank} {g : Graph}
    (q : Ready (S p.1) (D p.1) p h r g) :
    Progress p h (SafeAt S D rule p) (validate g (rule (p,h,r,g)),[]) := by
  rcases validate_cases g (rule (p,h,r,g)) with ⟨none,bad⟩|⟨b,out,mem,test⟩
  · refine Or.inl ⟨none,by simp [Checked],?_⟩
    intro safe yes
    obtain ⟨b,hb,he,_⟩ := safe h r g q yes
    exact (bad ⟨b,hb,he⟩).elim
  · refine Or.inr ⟨b,by rw [test],q.full mem,?_⟩
    intro safe yes
    obtain ⟨a,ha,_,ok⟩ := safe h r g q yes
    have e : b = a := by simpa using out.symm.trans ha
    exact e.symm ▸ ok.keep yes

theorem progress (pos : 0<S p.1) (ok : Legal p.1 h) :
    Progress p h (SafeAt S D rule p) (move S D rule p h) := by
  unfold move act
  rcases proper (y:=SafeAt S D rule p) S D pos ok with ⟨ask,r,g,hq,q⟩|⟨halt,hc⟩
  · rw [if_pos ask,hq]
    exact answered q
  · rw [halt,if_neg (by decide)]
    exact hc

/-- A promised call cannot consume a previously used pair. This includes
the last round, when even a dead input can no longer issue a call. -/
theorem Legal.length (ok : Legal p.1 h) : h.length ≤ p.1.choose 2 := by
  have sub : (h.map Prod.fst).toFinset ⊆ (edges p.1).toFinset := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    exact List.mem_toFinset.mpr ((mem_edges ..).mpr (ok.1 a ha))
  have le := Finset.card_le_card sub
  rwa [List.toFinset_card_of_nodup ok.2,List.length_map,
    List.toFinset_card_of_nodup (fresh_edges _),number_edges] at le

theorem call_before_last (pos : 0<S p.1) (ok : Legal p.1 h)
    (sent : (issue S D p h).1 = true) : h.length < p.1.choose 2 := by
  obtain ⟨_,g,_,good⟩ := public_call S D pos ok sent
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil g good.nonempty
  have step := ok.snoc (b:=(e,false,false)) (good.full he)
  simpa using Legal.length (p:=p) step

#print axioms progress
#print axioms call_before_last
end SafeFind
