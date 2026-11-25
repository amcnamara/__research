import PhysicalPnp.IncidenceBagColorTwo

/-! A proposed third color class is checked directly on the original graph.
A successful check returns the two remaining disjoint classes on the demand. -/
namespace PhysicalPnp.IncidenceBag.Color.Third

abbrev Sites (n : ℕ) := Finset (Fin n)

def mask (s : Sites n) : Vector Bool n := Vector.ofFn fun i=>decide (i∈s)

@[simp] theorem mask_on (s : Sites n) (i : Fin n) : (mask s).get i=true ↔ i∈s := by
  simp [mask,Vector.get]

def wanted (d : Vector Bool n) : Sites n := Finset.univ.filter fun i=>d.get i

@[simp] theorem mem_wanted (d : Vector Bool n) (i : Fin n) : i∈wanted d ↔ d.get i=true := by simp [wanted]

theorem wanted_bits (d : Vector Bool n) : (mask (wanted d)).get=d.get := by
  funext i; apply Bool.eq_iff_iff.mpr; simp

def Free (E : Edges n) (s : Sites n) := ∀e∈E,e.1∈s → e.2∉s

def free (E : Edges n) (s : Sites n) : Bool := E.all fun e=>!(e.1∈s && e.2∈s)

theorem free_iff (E : Edges n) (s : Sites n) : free E s=true ↔ Free E s := by
  simp [free,Free,List.all_eq_true,or_iff_not_imp_left]

theorem free_independent (E : Edges n) (s : Sites n) : Independent E (mask s).get ↔ Free E s := by
  simp [Independent,Free]

theorem free_subset {E : Edges n} {s t : Sites n} (h : Free E t) (sub : s⊆t) : Free E s :=
  fun e he a b=>h e he (sub a) (sub b)

def Possible (E : Edges n) (s : Sites n) := ∃color : Bits n,∀e∈E,e.1∈s→e.2∈s→color e.1≠color e.2

theorem possible_iff (E : Edges n) (s : Sites n) :
    Possible E s ↔ (Two.solve E (mask s)).isSome=true := by
  rw [Two.complete,colorable_iff,Two.colors_iff]; simp [Possible,Two.Proper]

theorem possible_subset {E : Edges n} {s t : Sites n} (h : Possible E t) (sub : s⊆t) : Possible E s := by
  obtain ⟨c,good⟩:=h
  exact ⟨c,fun e he a b=>good e he (sub a) (sub b)⟩

/-- The chosen class, and the original named color vectors for its complement. -/
structure Packing (n : ℕ) where
  third : Sites n
  rest : Two.Witness n

def Valid (E : Edges n) (D H : Sites n) := H⊆D ∧ Free E H ∧ Possible E (D\H)

/-- Indexed finset membership uses at most n index comparisons. -/
def check (E : Edges n) (D H : Sites n) : ClauseLocalAffineWork.Meter (Option (Packing n)) :=
  let overhead:=16*(n+1)*(n+E.length+1)
  if decide (H⊆D) && free E H then
    let fit:=Two.report E (mask (D\H))
    ⟨fit.value.map (fun w=>⟨H,w⟩),overhead+fit.work⟩
  else ⟨none,overhead⟩

theorem check_iff (E : Edges n) (D H : Sites n) : (check E D H).value.isSome=true ↔ Valid E D H := by
  simp only [check,Valid,possible_iff]
  split
  next h=>
    obtain ⟨inc,ok⟩:=Bool.and_eq_true_iff.mp h
    simp [of_decide_eq_true inc,(free_iff ..).mp ok,Two.solve]
  next h=>
    simp only [Bool.and_eq_true,decide_eq_true_eq,free_iff] at h
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
    tauto

theorem check_sound (E : Edges n) (D H : Sites n) (out : Packing n) (found : (check E D H).value=some out) :
    out.third=H ∧ Valid E D H ∧ Two.solve E (mask (D\H))=some out.rest := by
  have good:=(check_iff E D H).mp (by rw [found];rfl)
  unfold check at found
  dsimp only at found
  split at found
  · obtain ⟨w,hit,rfl⟩:=Option.map_eq_some_iff.mp found
    exact ⟨rfl,good,hit⟩
  · contradiction

theorem check_work (E : Edges n) (D H : Sites n) : (check E D H).work ≤
    16*(n+1)*(n+E.length+1)+Two.budget n E.length := by
  have bound:=Two.work E (mask (D\H))
  unfold check; dsimp only; split <;> dsimp only <;> omega

open private join_mem from PhysicalPnp.IncidenceBagColor in
/-- With every vertex eligible this is the exact three-component join. -/
theorem three_iff (E : Edges n) (D : Sites n) :
    (nilBits,(mask D).get)∈(layers E 3).table ↔ ∃ H,Valid E D H := by
  rw [show layers E 3=(component E).join (layers E 2) from rfl,join_mem]
  constructor
  · rintro ⟨a,b,first,second,joined⟩
    obtain ⟨c,color⟩:=(Two.colors_iff E b).mp ((colorable_iff ..).mp second)
    have independent:=(component_mem E a).mp first
    let H : Sites n:=Finset.univ.filter fun i=>a i
    have mem (i : Fin n) : i∈H ↔ a i=true := by simp [H]
    have eq (i : Fin n) : (mask D).get i=(a i || b i) := congrFun joined i
    have keep {i : Fin n} (h : i∈D\H) : b i=true := by
      obtain ⟨hd,hH⟩:=Finset.mem_sdiff.mp h
      have yes:=(eq i).symm.trans ((mask_on D i).mpr hd)
      exact (Bool.or_eq_true_iff.mp yes).resolve_left (fun ha=>hH ((mem i).mpr ha))
    exact ⟨H,fun i hi=>(mask_on D i).mp ((eq i).trans (Bool.or_eq_true_iff.mpr (.inl ((mem i).mp hi)))),
      fun e he hi hj=>independent e he ((mem _).mp hi) ((mem _).mp hj),
      c,fun e he hi hj=>color e he (keep hi) (keep hj)⟩
  · rintro ⟨H,sub,good,rest⟩
    refine ⟨(mask H).get,(mask (D\H)).get,(component_mem ..).mpr ((free_independent ..).mpr good),
      (Two.complete ..).mp ((possible_iff ..).mp rest),?_⟩
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [mergeBits,Bool.or_eq_true,mask_on,Finset.mem_sdiff]
    by_cases section_:i∈H <;> tauto

end PhysicalPnp.IncidenceBag.Color.Third
