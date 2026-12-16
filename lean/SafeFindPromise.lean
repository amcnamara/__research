import SafeFindSource

/-!
The rule has exactly the public fields. Its one obligation on a live
query is to avoid a unique common pattern *on the pair it selects*.
The caller does not test this obligation.
-/
namespace SafeFind

abbrev Schedule := ℕ → ℕ
abbrev Query := Source × History × Bank × Graph
abbrev Reply := List Ban
abbrev Rule := Query → Reply

structure Ready (s d : ℕ) (p : Source) (h : History) (r : Bank) (g : Graph) : Prop where
  legal : Legal p.1 h
  lists : Presented p.1 s h r
  edges : ∀ e, e ∈ g ↔ Admissible p.1 d (columns r) e
  distinct : g.Nodup
  nonempty : g ≠ []

def Avoid (p : Source) (h : History) (b : Ban) : Prop :=
  ∀ w, Target p h w → (∀ z, Target p h z → observe z b.1 = observe w b.1) →
    observe w b.1 ≠ b.2

def SafeAt (S D : Schedule) (rule : Rule) (p : Source) : Prop :=
  ∀ h r g, Ready (S p.1) (D p.1) p h r g → Live p h →
    ∃ b, rule (p,h,r,g) = [b] ∧ b.1 ∈ g ∧ Avoid p h b

def Safe (S D : Schedule) (rule : Rule) := ∀ p, SafeAt S D rule p

/-- Length zero is also the output on timeout. Any extra ban,
ineligible address, reversed edge or repeated pair leads to rejection. -/
def validate (g : Graph) (r : Reply) : Reply :=
  if (r.length == 1) && (r.all fun b => g.any fun e => sameEdge e b.1)
  then r else []

variable {s d : ℕ} {p : Source} {h : History} {r : Bank} {g : Graph}

theorem ready (pos : 0<s) (ok : Legal p.1 h)
    (dense : eligible p.1 d (columns (report p.1 s h)) ≠ [])
    (rich : short s (report p.1 s h) = []) :
    Ready s d p h (report p.1 s h) (eligible p.1 d (columns (report p.1 s h))) := by
  exact ⟨ok,report_ready pos ok.1 rich,eligible_iff _ _ _,(columns_fresh ..).filter _,dense⟩

theorem Ready.full (a : Ready s d p h r g) {e : Edge} (he : e ∈ g) : Full p.1 h e :=
  (a.lists.edges e).mp (((a.edges e).mp he).1)

theorem Avoid.keep {b : Ban} (avoid : Avoid p h b) (live : Live p h) :
    Live p (h ++ [b]) := by
  by_contra dead
  have forced (x : Word) (hx : Target p h x) : observe x b.1 = b.2 := by
    by_contra ne
    exact dead ⟨x,hx.1.snoc ne,hx.2⟩
  obtain ⟨w,hw⟩ := live
  exact avoid w hw (fun z hz => (forced z hz).trans (forced w hw).symm) (forced w hw)

theorem valid_reply {b : Ban} (hb : b.1 ∈ g) : validate g [b] = [b] := by
  simp [validate,hb]

theorem validate_cases (g : Graph) (r : Reply) :
    (validate g r = [] ∧ ¬∃ b, r = [b] ∧ b.1 ∈ g) ∨
    (∃ b, r = [b] ∧ b.1 ∈ g ∧ validate g r = [b]) := by
  by_cases h : ∃ b, r = [b] ∧ b.1 ∈ g
  · obtain ⟨b,rfl,hb⟩ := h
    exact Or.inr ⟨b,rfl,hb,valid_reply hb⟩
  refine Or.inl ⟨?_,h⟩
  unfold validate
  split
  · rename_i allow
    obtain ⟨len,good⟩ := Bool.and_eq_true _ _ |>.mp allow
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp len)
    exact (h ⟨b,rfl,by simpa using good⟩).elim
  · rfl

theorem validate.program {X : Type} [Wire X]
    {x1 : X → Graph} {x2 : X → Reply}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => validate (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Graph × Reply => validate p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold validate
  find_prog

#print axioms Avoid.keep

end SafeFind
