import SafeFindTolls

namespace SafeFind.Strip

def aliasPair (l i : ℕ) : Formula :=
  [[down (2*i),up (2*rem i (2*l))],[up (2*i),down (2*rem i (2*l))]]

def aliases (a l : ℕ) : Formula :=
  (List.range (sites a)).map (fun i => [down (2*i+1)]) ++
  ((List.range (sites a)).filter fun i => decide (2*l≤i)).flatMap (aliasPair l)

def off (w : Word) (i : ℕ) := bit w (2*i)
def tied (w : Word) (a l : ℕ) :=
  (∀ i, i<sites a → bit w (2*i+1) = false) ∧
  (∀ i, i<sites a → off w i = off w (rem i (2*l)))

variable {w : Word} {a l i : ℕ}

theorem ties (w : Word) (l i : ℕ) : Holds w (aliasPair l i) ↔
    off w i = off w (rem i (2*l)) := by
  simp only [aliasPair,Holds,List.forall_mem_cons,List.not_mem_nil,
    IsEmpty.forall_iff,implies_true,and_true,hit_cons,hit_nil,or_false,up_read,down_read,off]
  cases bit w (2*i) <;> cases bit w (2*rem i (2*l)) <;> decide

theorem aliases_exact (w : Word) (a l : ℕ) : Holds w (aliases a l) ↔ tied w a l := by
  have h : Holds w (aliases a l) ↔
      (∀ i, i<sites a → bit w (2*i+1)=false) ∧
      (∀ i, i<sites a ∧ 2*l≤i → off w i = off w (rem i (2*l))) := by
    rw [aliases,holds_append]
    apply and_congr
    · simp only [Holds,List.forall_mem_map,List.mem_range,hit_single,down_read,Bool.not_eq_true']
    · simp only [← ties,Holds,List.forall_mem_flatMap,List.mem_filter,List.mem_range,decide_eq_true_eq]
  rw [h,tied]
  apply and_congr_right
  intro _
  constructor
  · intro e i hi
    rcases lt_or_ge i (2*l) with lt|le
    · rw [rem,Nat.mod_eq_of_lt lt]
    · exact e _ ⟨hi,le⟩
  · exact fun e i hi => e _ hi.1

theorem alias_sizes (a l : ℕ) : Short (aliases a l) ∧ Sized (names a) (aliases a l) := by
  have lim := constant_bound a
  have := name_limit a
  simp only [Short,Sized,aliases,List.forall_mem_append,List.forall_mem_map,List.mem_range,
    List.forall_mem_flatMap,List.mem_filter,decide_eq_true_eq,List.forall_mem_cons,
    List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,down,aliasPair,up,
    List.length_cons,List.length_nil]
  refine ⟨⟨fun _ _ => by decide,fun _ _ => by decide⟩,fun _ _ => by omega,?_⟩
  intro i hi
  have t : rem i (2*l) ≤ i := Nat.mod_le _ _
  omega

theorem awake_iff {j : ℕ} (hi : i<2*l) : awake l j i = true ↔ i = 2*j := by
  rw [awake,rem,Nat.mod_eq_of_lt hi,beq_iff_eq]

theorem awake_back (l j i : ℕ) : awake l j i = awake l j (rem i (2*l)) := by
  simp [awake,rem]

def clear (w : Word) (l : ℕ) := ∀ j, j<l → off w (2*j)=false ∧ off w (2*j+1)=false

theorem all_clear (hl : 0<l) (h : tied w a l) (req : clear w l) (hi : i<sites a) :
    off w i = false := by
  rw [h.2 i hi]
  let t := rem i (2*l)
  have ht : t<2*l := Nat.mod_lt i (by omega)
  have w := req (t/2) (by omega)
  change off _ t = false
  rcases (show t=2*(t/2) ∨ t=2*(t/2)+1 by omega) with e|e <;> rw [e] <;> tauto

theorem aliasPair.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => aliasPair (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => aliasPair p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold aliasPair
  find_prog

theorem aliases.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => aliases (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => aliases p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold aliases
  find_prog

end SafeFind.Strip
