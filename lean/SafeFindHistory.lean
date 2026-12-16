import SafeFindEnumerate

/-! Only public pair prohibitions and optional trial pins enter the
enumerator. The original clauses do not occur in any of these functions. -/
namespace SafeFind

abbrev Edge := ℕ × ℕ
abbrev Pattern := Bool × Bool
abbrev Ban := Edge × Pattern
abbrev History := List Ban

def Valid (n : ℕ) (e : Edge) : Prop := e.1 < e.2 ∧ e.2 < n
def InRange (n : ℕ) (h : History) := ∀ a ∈ h, Valid n a.1
def Legal (n : ℕ) (h : History) := InRange n h ∧ (h.map Prod.fst).Nodup

def observe (w : Word) (e : Edge) : Pattern := (bit w e.1,bit w e.2)

def OpenAt (n : ℕ) (h : History) (w : Word) :=
  w.length = n ∧ ∀ a ∈ h, observe w a.1 ≠ a.2

def Trial (n : ℕ) (h : History) (e : Edge) (p : Pattern) (w : Word) :=
  OpenAt n h w ∧ observe w e = p

def Full (n : ℕ) (h : History) (e : Edge) :=
  Valid n e ∧ ∀ p, ∃ w, Trial n h e p w

def sameEdge (x y : Edge) := (x.1 == y.1) && (x.2 == y.2)
def sameInk (x y : Pattern) := (x.1 == y.1) && (x.2 == y.2)

def localCell (h k : History) (e : Edge) (p : Pattern) :=
  (h.all fun a => !(sameEdge a.1 e && sameInk a.2 p)) &&
  (k.all fun a => !(sameEdge a.1 e) || sameInk a.2 p)

def instanceTable (n : ℕ) (h k : History) : Table :=
  tab n fun i j u v => localCell h k (i,j) (u,v)

def words (n c : ℕ) (h k : History) : List Word :=
  enumerate n c (instanceTable n h k)

variable {n c : ℕ} {h k : History} {w : Word} {e : Edge} {p : Pattern}

@[simp] theorem sameEdge_iff (x y : Edge) : sameEdge x y = true ↔ x = y := by
  simp [sameEdge,Prod.ext_iff]

@[simp] theorem sameInk_iff (x y : Pattern) : sameInk x y = true ↔ x = y := by
  simp [sameInk,Prod.ext_iff]

theorem local_iff :
    localCell h k e p = true ↔ (∀ a ∈ h, a.1 = e → p ≠ a.2) ∧
      (∀ a ∈ k, a.1 = e → p = a.2) := by
  simp only [localCell,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',
    Bool.or_eq_true, Bool.eq_false_iff,ne_eq, sameEdge_iff,sameInk_iff]
  constructor
  · rintro ⟨f,g⟩
    exact ⟨fun a ha ea ep => f a ha ⟨ea,ep.symm⟩,
      fun a ha ea => ((g a ha).resolve_left (not_not.mpr ea)).symm⟩
  · rintro ⟨f,g⟩
    exact ⟨fun a ha t => f a ha t.1 t.2.symm, fun a ha => or_iff_not_imp_left.mpr
      (fun e => (g a ha (not_not.mp e)).symm)⟩

theorem instance_iff (hh : InRange n h) (hk : InRange n k) :
    Joint n (instanceTable n h k) w ↔
      OpenAt n h w ∧ ∀ a ∈ k, observe w a.1 = a.2 := by
  have test (i j : ℕ) (hi : i<n) (hj : j<n) :
      entry (instanceTable n h k) i j (bit w i) (bit w j) = true ↔
      (∀ a ∈ h, a.1 = (i,j) → observe w (i,j) ≠ a.2) ∧
      (∀ a ∈ k, a.1 = (i,j) → observe w (i,j) = a.2) := by
    unfold instanceTable
    rw [entry_tab hi hj]
    exact local_iff
  constructor
  · rintro ⟨len,cert⟩
    have chk (a : Ban) (ha : Valid n a.1) :=
      (test a.1.1 a.1.2 (ha.1.trans ha.2) ha.2).mp
        (cert _ (ha.1.trans ha.2) _ ha.2)
    exact ⟨⟨len,fun a ha => (chk a (hh a ha)).1 a ha rfl⟩,
      fun a ha => (chk a (hk a ha)).2 a ha rfl⟩
  · rintro ⟨⟨len,avoid⟩,pins⟩
    refine ⟨len, fun i hi j hj => (test i j hi hj).mpr ⟨?_,?_⟩⟩
    · intro a ha eq
      rw [← eq]
      exact avoid a ha
    · intro a ha eq
      rw [← eq]
      exact pins a ha

theorem base_sample (hh : InRange n h) (c : ℕ) :
    Sample c (OpenAt n h) (words n c h []) := by
  have eq : Joint n (instanceTable n h []) = OpenAt n h := by
    funext x
    exact propext (by simp [instance_iff hh (show InRange n [] by simp [InRange])])
  rw [← eq]
  exact enumerate_sample ..

theorem trial_sample (hh : InRange n h) (he : Valid n e) (p : Pattern) (c : ℕ) :
    Sample c (Trial n h e p) (words n c h [(e,p)]) := by
  have hk : InRange n [(e,p)] := by simp [InRange,he]
  have eq : Joint n (instanceTable n h [(e,p)]) = Trial n h e p := by
    funext x
    exact propext (by simp [instance_iff hh hk,Trial])
  rw [← eq]
  exact enumerate_sample ..

theorem OpenAt.old {b : Ban} (a : OpenAt n (h ++ [b]) w) : OpenAt n h w :=
  ⟨a.1,fun _ h' => a.2 _ (List.mem_append_left _ h')⟩

theorem OpenAt.snoc {b : Ban} (a : OpenAt n h w) (ne : observe w b.1 ≠ b.2) :
    OpenAt n (h ++ [b]) w := by
  exact ⟨a.1, List.forall_mem_append.mpr ⟨a.2,List.forall_mem_singleton.mpr ne⟩⟩

theorem Full.fresh (f : Full n h e) : e ∉ h.map Prod.fst := by
  intro bad
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp bad
  obtain ⟨_,openAt,matchB⟩ := f.2 b.2
  exact openAt.2 b hb matchB

theorem Legal.snoc {b : Ban} (ok : Legal n h) (f : Full n h b.1) :
    Legal n (h ++ [b]) := by
  refine ⟨?_,?_⟩
  · unfold InRange
    exact List.forall_mem_append.mpr ⟨ok.1,List.forall_mem_singleton.mpr f.1⟩
  · rw [List.map_append,List.map_singleton,List.nodup_append]
    exact ⟨ok.2,by simp,by simpa using f.fresh⟩

end SafeFind
