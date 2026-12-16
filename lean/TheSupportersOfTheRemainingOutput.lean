import CuttingTheFirstEmptyChildOfALiveDisjunction

namespace CompactFusion.ProofTree

variable {I Z : Type*} {D : DAG I Z} {Y H : Z → Prop} {x : Z}
    {P B : I → Prop} {cut : I → I → Prop} {w : I → Prop}

/-- On the retained part, a source or AND must be licensed by the
particular set H. An OR inherits its license from the retained child.
This includes the case in which the OR is replaced by a wire. -/
structure Remaining (D : DAG I Z) (x : Z) (H : Z → Prop)
    (P w : I → Prop) : Prop where
  source : ∀ i, P i → D.node i = .source →
    (w i ↔ D.val i x ∧ somewhere H (D.val i))
  meet : ∀ i a b, P i → D.node i = .meet a b →
    (w i ↔ somewhere H (D.val i) ∧ w a ∧ w b)
  join : ∀ i a b, P i → D.node i = .join a b →
    (w i ↔ (P a ∧ w a) ∨ (P b ∧ w b))

theorem Upper.same_support (up : Upper D Y P B)
    (sub : ∀ z, H z → Y z) (ev : Remaining D x H P w) :
    ∀ i, P i → (w i ↔ Live D H i x) := by
  have aux : ∀ n i, D.depth i < n → P i → (w i ↔ Live D H i x) := by
    intro n
    induction n with
    | zero => intro i d; omega
    | succ n ih =>
      intro i d p
      cases op : D.node i with
      | source =>
        rw [ev.source i p op]
        exact ⟨fun ⟨v,k⟩ => .source op v k,fun c => ⟨c.value,c.kept⟩⟩
      | meet a b =>
        obtain ⟨da,db,_⟩ := D.andGate op
        obtain ⟨pa,pb⟩ := up.meet i a b p op
        rw [ev.meet i a b p op, ih a (by omega) pa, ih b (by omega) pb]
        exact (cert_and (K := fun j => somewhere H (D.val j)) (x := x) op).symm
      | join a b =>
        obtain ⟨da,db,e⟩ := D.orGate op
        obtain ⟨pa,pb⟩ := up.join i a b p op
        have kept : ∀ j, P j ∨ B j → Live D H j x → P j := by
          rintro j (pj|bj) c
          · exact pj
          obtain ⟨y,hy,v⟩ := c.kept
          exact False.elim (up.empty j bj ⟨y,sub y hy,v⟩)
        rw [ev.join i a b p op]
        constructor
        · rintro (⟨q,m⟩|⟨q,m⟩)
          · have c := (ih a (by omega) q).mp m
            obtain ⟨y,hy,v⟩ := c.kept
            exact .fst op ⟨y,hy,(e y).mpr (.inl v)⟩ c
          · have c := (ih b (by omega) q).mp m
            obtain ⟨y,hy,v⟩ := c.kept
            exact .snd op ⟨y,hy,(e y).mpr (.inr v)⟩ c
        intro c
        rcases ((cert_or op).mp c).2 with l|r
        · have q := kept a pa l
          exact .inl ⟨q,(ih a (by omega) q).mpr l⟩
        · have q := kept b pb r
          exact .inr ⟨q,(ih b (by omega) q).mpr r⟩
  exact fun i => aux (D.depth i + 1) i (Nat.lt_succ_self _)

theorem Upper.remainder (up : Upper D Y P B)
    (ev : Bypassed D x cut w)
    (route : ∀ i a b, P i → D.node i = .join a b →
      (¬cut i a ↔ P a) ∧ (¬cut i b ↔ P b)) :
    ∀ i, P i → (w i ↔ Live D Y i x) := by
  apply up.same_support (fun _ h => h)
  constructor
  · intro i p op
    rw [ev.source i op]
    exact ⟨fun v => ⟨v,up.ok i p⟩,And.left⟩
  · intro i a b p op
    rw [ev.meet i a b op]
    exact ⟨fun v => ⟨up.ok i p,v⟩,And.right⟩
  · intro i a b p op
    obtain ⟨l,r⟩ := route i a b p op
    rw [ev.join i a b op,l,r]

#print axioms Upper.same_support
#print axioms Upper.remainder

end CompactFusion.ProofTree
