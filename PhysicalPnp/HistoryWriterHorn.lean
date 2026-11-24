import PhysicalPnp.HistoryWriterLogical

/-! The signs in the parsed native history. Only two clauses per witness
slot depart from Horn syntax, all at the initial loading boundary. -/
namespace PhysicalPnp.HistoryWriter.Horn

open Std.Sat Logical LocalCNF

/-- Count clauses containing at least two positive literal occurrences. -/
def exceptions (F : CNF α) : ℕ :=
  F.countP (fun c => 1 < (c.map Prod.snd).count true)

def widthFour (F : CNF α) : Prop := ∀ c ∈ F, c.length ≤ 4

private theorem count_append (F G : CNF α) : exceptions (F++G) = exceptions F + exceptions G :=
  List.countP_append ..

private theorem count_each (f : Fin n → CNF α) (v : ℕ) (h : ∀ i, exceptions (f i) = v) :
    exceptions (each f) = n*v := by
  induction n with
  | zero => simp [each,exceptions]
  | succ n ih =>
    rw [each,List.ofFn_succ,List.flatten_cons,count_append,h 0,Nat.succ_mul]
    change v + exceptions (each fun i => f i.succ) = _
    rw [ih _ (fun i => h i.succ),Nat.add_comm]

private theorem each_zero (f : Fin n → CNF α) (h : ∀ i, exceptions (f i) = 0) :
    exceptions (each f) = 0 := (count_each f 0 h).trans (Nat.mul_zero _)

private theorem width_each (f : Fin n → CNF α) (h : ∀ i, widthFour (f i)) : widthFour (each f) := by
  intro c hc
  obtain ⟨l,mem,inside⟩ := List.mem_flatten.mp hc
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  exact h i c inside

private theorem count_relabel (F : CNF α) (g : α → β) : exceptions (F.relabel g) = exceptions F := by
  simp [exceptions,CNF.relabel,CNF.Clause.relabel,List.countP_map,List.map_map,Function.comp_def,Prod.map_def]

private theorem width_relabel (F : CNF α) (g : α → β) (h : widthFour F) : widthFour (F.relabel g) := by
  simpa [widthFour,CNF.relabel,CNF.Clause.relabel] using h

private theorem transition_count (D : LocalDevice) (e : D.State ≃ Fin k) (d : ℕ) :
    exceptions (Tuple.formula e D.tick d) = 0 := by
  rw [Tuple.formula,count_relabel,transitions]
  repeat' (apply each_zero; intro)
  rfl

private theorem transition_width (D : LocalDevice) (e : D.State ≃ Fin k) (d : ℕ) :
    widthFour (Tuple.formula e D.tick d) := by
  apply width_relabel
  unfold transitions
  repeat' (apply width_each; intro)
  simp [widthFour]

private theorem width_append (F G : CNF α) : widthFour (F++G) ↔ widthFour F ∧ widthFour G := by
  simp only [widthFour,List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (.inl hc),fun c hc => h c (.inr hc)⟩,
    fun ⟨left,right⟩ c hc => hc.elim (left c) (right c)⟩

/-- Equalities refer to the numerical-variable formula returned by the public parser. -/
theorem profile (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d z : ℕ) :
    let F := BinarySATRaw.meaning (raw D e x w d z)
    exceptions F = 2*w ∧ widthFour F ∧ d ≤ F.length := by
  let F : CNF Word := raw D e x w d z
  have meaning : BinarySATRaw.meaning F = F.relabel Tuple.number := rfl
  change exceptions (BinarySATRaw.meaning F) = _ ∧ widthFour (BinarySATRaw.meaning F) ∧ _ ≤ (BinarySATRaw.meaning F).length
  rw [meaning,count_relabel]
  have leftCount : exceptions (left D e d) = 0 := each_zero _ (fun _ => rfl)
  have inputCount : exceptions (inputs D e x d) = 0 := each_zero _ (fun _ => rfl)
  have tailCount : exceptions (right D e x.length w d z) = 0 := each_zero _ (fun _ => rfl)
  have prefixCount : exceptions (boundary w) = 0 := by
    apply each_zero; intro j; dsimp only; split <;> rfl
  have outCount : exceptions (outputs D e d) = 0 := by
    apply each_zero; intro q; dsimp only; split <;> rfl
  have certCount : exceptions (cert D e x.length w d) = w*2 := count_each _ 2 (fun _ => rfl)
  have drows : (left D e d).length = d := by
    simp [left,each,unit,List.map_ofFn,Function.comp_def]
  refine ⟨?_,width_relabel _ _ ?_,?_⟩
  · simp only [F,raw,count_append,leftCount,inputCount,tailCount,prefixCount,outCount,
      certCount,transition_count,show exceptions (delimiter D e x.length d) = 0 from rfl]
    omega
  · simp only [F,raw,width_append]
    have units (p : Word) : widthFour (unit p) := by simp [widthFour,unit]
    have hb : widthFour (boundary w) := by
      apply width_each; intro j; dsimp only; split <;> simp [widthFour]
    have ho : widthFour (outputs D e d) := by
      apply width_each; intro q; dsimp only; split <;> simp [widthFour]
    have hc : widthFour (cert D e x.length w d) := by
      apply width_each; intro j; simp [certRow,widthFour]
    exact ⟨⟨⟨⟨⟨⟨⟨hb,width_each _ (fun _ => units _)⟩,width_each _ (fun _ => units _)⟩,
      units _⟩,hc⟩,width_each _ (fun _ => units _)⟩,transition_width D e d⟩,ho⟩
  · simp only [F,raw,CNF.relabel,List.length_map,List.length_append,drows]
    omega

end PhysicalPnp.HistoryWriter.Horn
