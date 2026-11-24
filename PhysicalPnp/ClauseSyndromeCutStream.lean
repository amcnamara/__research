import PhysicalPnp.ClauseSyndromeCutWork

/-! A reverse pass annotates each cell with its exact unfinished support.
The forward pass consumes these public records in order without reading ahead.
The fresh bank shares predecessor histories by a single list-cons per candidate. -/
namespace PhysicalPnp.ClauseSyndrome.Cut

structure Frame (r : ℕ) where
  cell : Cell r
  future : Signal r

structure Layout (r : ℕ) where
  used : Signal r
  frames : List (Frame r)
  work : ℕ

def prepare (tail : Signal r) : List (Cell r) → Layout r
  | [] => ⟨tail,[],1⟩
  | c::cs =>
    let next := prepare tail cs
    ⟨scope c∪next.used,⟨c,next.used⟩::next.frames,next.work+12*(r+1)^2⟩

theorem prepare_used (cs : List (Cell r)) (tail : Signal r) :
    (prepare tail cs).used=support cs∪tail := by
  induction cs with
  | nil => simp [prepare,support]
  | cons c cs ih => simp [prepare,support,ih,Finset.union_assoc]

theorem prepare_work (cs : List (Cell r)) (tail : Signal r) :
    (prepare tail cs).work=1+cs.length*(12*(r+1)^2) := by
  induction cs with
  | nil => simp [prepare]
  | cons c cs ih => simp [prepare,ih,Nat.add_mul,Nat.add_assoc]

def stream (t : Signal r) : List (Frame r) → List (Entry r) → Bank r
  | [], xs => ⟨xs,1⟩
  | f::fs, xs =>
    let now := advance f.cell f.future t xs
    let rest := stream t fs now.rows
    charge rest (now.work+2)

theorem stream_rows (cs post : List (Cell r)) (t : Signal r) (xs : List (Entry r)) :
    (stream t (prepare (support post) cs).frames xs).rows=(sweep post t cs xs).rows := by
  induction cs generalizing xs with
  | nil => rfl
  | cons c cs ih =>
    rw [prepare,stream,sweep,charge_rows,charge_rows,prepare_used,←support_append]
    exact ih _

def streamReport (cs : List (Cell r)) (t : Signal r) : Result :=
  let layout := prepare ∅ cs
  let initial : List (Entry r) := if t⊆layout.used then [⟨∅,[]⟩] else []
  let done := stream t layout.frames initial
  ⟨done.rows.head?.map (fun e=>e.history.reverse),
    layout.work+done.work+10*(r+1)^2+2*(cs.length+1)⟩

theorem stream_value (cs : List (Cell r)) (t : Signal r) : (streamReport cs t).value=solve cs t := by
  unfold streamReport solve atCut
  simp only [prepare_used,Finset.union_empty]
  rw [←show support ([] : List (Cell r))=∅ from rfl,stream_rows]
  simp [seed,support]

private theorem stream_work (all pre todo : List (Cell r)) (xs : List (Entry r)) (t : Signal r)
    (eq : all=pre++todo) (ok : Correct pre todo t xs) :
    (stream t (prepare ∅ todo).frames xs).work ≤
      1+todo.length*(302*(r+1)^2*2^(width all)) := by
  induction todo generalizing pre xs with
  | nil => simp [prepare,stream]
  | cons c cs ih =>
    have step := advance_correct pre c cs t xs ok
    have tail := ih (pre++[c]) _ (by simpa [List.append_assoc] using eq) step
    have w := width_at pre (c::cs)
    rw [←eq] at w
    have live := (rows_bound _ _ _ _ ok).trans (Nat.pow_le_pow_right (by decide : 0<2) w)
    have one : 1≤2^(width all) := Nat.one_le_pow _ _ (by decide)
    have A : 1≤(r+1)^2 := Nat.one_le_pow _ _ (by omega)
    have two : xs.length+1≤2*2^(width all) := by omega
    have cost : (advance c (support cs) t xs).work+2≤302*(r+1)^2*2^(width all) := by
      have h := (advance_work c (support cs) t xs).trans (Nat.mul_le_mul_left _ two)
      have prod := Nat.mul_le_mul A one
      nlinarith only [h,prod]
    simp only [prepare,stream,charge,prepare_used,Finset.union_empty,List.length_cons,Nat.add_mul,one_mul]
    omega

theorem stream_bound (cs : List (Cell r)) (t : Signal r) :
    (streamReport cs t).work ≤ 330*(r+1)^2*(cs.length+1)*2^(width cs) := by
  have run := stream_work cs [] cs (seed cs t) t rfl (seed_correct cs t)
  have one : 1≤2^(width cs) := Nat.one_le_pow _ _ (by decide)
  have A : 1≤(r+1)^2 := Nat.one_le_pow _ _ (by omega)
  have prep := prepare_work cs (∅ : Signal r)
  unfold streamReport
  simp only [prepare_used,Finset.union_empty]
  change _ + (stream t (prepare ∅ cs).frames (seed cs t)).work + _ + _ ≤ _
  rw [prep]
  have add : 2*(cs.length+1)≤2*(cs.length+1)*(r+1)^2 := Nat.le_mul_of_pos_right _ (by omega)
  calc
    _ ≤ (1+cs.length*(12*(r+1)^2)) +
        (1+cs.length*(302*(r+1)^2*2^(width cs)))+10*(r+1)^2+2*(cs.length+1) := by omega
    _ ≤ (302*cs.length)*((r+1)^2*2^width cs)+(14*cs.length+14)*(r+1)^2 := by
      nlinarith only [add,A]
    _ ≤ (302*cs.length)*((r+1)^2*2^width cs)+(14*cs.length+14)*(r+1)^2*2^width cs :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _
    _ = (316*cs.length+14)*((r+1)^2*2^width cs) := by ring
    _ ≤ (330*(cs.length+1))*((r+1)^2*2^width cs) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

private theorem history_length (cs : List (Cell r)) (ks : List Choice) (p : Signal r)
    (h : reading cs ks=some p) : ks.length=cs.length := by
  induction cs generalizing ks p with
  | nil => cases ks <;> simp_all [reading]
  | cons c cs ih =>
    cases ks with
    | nil => simp [reading] at h
    | cons k ks =>
      obtain ⟨v,ok,_⟩ := Option.map_eq_some_iff.mp h
      simpa using ih ks v ok

/-- A retained state stores only live parity sites and one legal choice per
consumed cell. Shared reversed prefixes can further reduce physical storage. -/
theorem retained (pre post : List (Cell r)) (t : Signal r) (e : Entry r)
    (h : e∈(atCut pre post t).rows) : e.key⊆bag pre post ∧ e.history.length=pre.length := by
  obtain ⟨p,yes,_,key⟩ := (atCut_correct pre post t).witness e h
  have sub := output_subset pre p ((reachable ..).mpr ⟨_,yes⟩)
  exact ⟨key ▸ Finset.inter_subset_inter sub (Finset.Subset.refl _),
    by simpa using history_length pre _ _ yes⟩

theorem stored_records (pre post : List (Cell r)) (t : Signal r) :
    (((atCut pre post t).rows).map (fun e=>e.key.card+e.history.length+1)).sum ≤
      ((bag pre post).card+pre.length+1)*2^(bag pre post).card := by
  let xs := (atCut pre post t).rows
  let per := (bag pre post).card+pre.length+1
  have cap (e : Entry r) (h : e∈xs) : e.key.card+e.history.length+1≤per := by
    have ⟨sub,len⟩ := retained pre post t e h
    exact Nat.add_le_add_right (Nat.add_le_add (Finset.card_le_card sub) len.le) 1
  have sum (ys : List (Entry r)) (h : ys⊆xs) :
      (ys.map (fun e=>e.key.card+e.history.length+1)).sum≤per*ys.length := by
    induction ys with
    | nil => simp
    | cons a as ih =>
      have head := cap a (h (by simp))
      have tail := ih (fun _ m=>h (List.mem_cons_of_mem _ m))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
  exact (sum xs (List.Subset.refl _)).trans (Nat.mul_le_mul_left _ (layer_size pre post t))

end PhysicalPnp.ClauseSyndrome.Cut
