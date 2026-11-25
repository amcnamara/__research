import PhysicalPnp.WiringNinePhaseRaw
import PhysicalPnp.WiringBundledMinor

/-! A six-lane exact-one wiring whose negative binary file admits an
integer solution at every junction. Two rows at each individual cell force
a negative entry in every integral solution. The other selector has a
Boolean model. The two files retain the same square incidence minor. -/

namespace PhysicalPnp.WiringIntegralControl

open SharingCircle (Order Reduced rot)
open WiringCrossingDefect (Lane port lane block lane_rot lane_port port_parts side cells down twist)
open WiringNinePhase (Affine)

private def base : Order 6 where
  toFun := ![4,1,2,5,3,0]
  invFun := ![5,1,2,4,0,3]
  left_inv := by decide
  right_inv := by decide

def table (live crossed : Bool) : Order 6 :=
  (if crossed then Equiv.swap 0 3 else Equiv.refl _).trans
    ((if live then Equiv.swap 1 5 else Equiv.refl _).trans base)

def route (down_ : Order m) (l : Lane) : Order m :=
  if l=1 ∨ l=2 then Equiv.refl _ else down_

/-- The lane permutation is local to each source. Then each resulting
lane chooses its own cell permutation. Their composition is bijective. -/
def wires (down_ : Order m) (mask : Fin m → Bool) (live : Bool) : Order (m*6) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongrRight (fun c => table live (mask c))).trans
    ((Equiv.prodCongrLeft (route down_)).trans finProdFinEquiv))

@[simp] theorem wire_at (down_ : Order m) (mask : Fin m → Bool) (b : Bool) (c : Fin m) (l : Lane) :
    wires down_ mask b (port c l) = let target := table b (mask c) l
      port (route down_ target c) target := by
  simp [wires,port]

theorem lane_wire (down_ : Order m) (mask : Fin m → Bool) (b : Bool) (i : Fin (m*6)) :
    lane (wires down_ mask b i) = table b (mask (block i)) (lane i) := by
  conv_lhs => rw [←port_parts i,wire_at,lane_port]

abbrev selected := WiringNinePhase.selected

def signed : Lane → ℤ := ![0,0,1,-1,1,1]

def value (b : Bool) (l : Lane) : ℤ :=
  if b then (selected l).toNat else signed l

private theorem boolean_rows : ∀ s l,
    (selected l).toNat+(selected (rot 6 l)).toNat+(selected (table true s l)).toNat=1 := by decide

private theorem integral_rows : ∀ b s l, value b l+value b (rot 6 l)+value b (table b s l)=1 := by
  decide

theorem positive (down_ : Order m) (mask : Fin m → Bool) :
    Reduced (rot _) (wires down_ mask true) (selected ∘ lane) := by
  intro i
  simpa only [Function.comp_apply,lane_rot,lane_wire] using boolean_rows (mask (block i)) (lane i)

theorem integral (down_ : Order m) (mask : Fin m → Bool) (b : Bool) :
    Affine ℤ (rot _) (wires down_ mask b) (value b ∘ lane) := by
  intro i
  simpa only [Function.comp_apply,lane_rot,lane_wire] using integral_rows b (mask (block i)) (lane i)

private theorem locked : ∀ s,table false s 1=1 ∧ table false s 2=2 := by decide

/-- The original station equations at lanes one and two of the same cell.
Their third summands return to the respective source, for either twist. -/
theorem locked_rows [Add R] [One R] (down_ : Order m) (mask : Fin m → Bool)
    (x : Fin (m*6) → R) (ok : Affine R (rot _) (wires down_ mask false) x) (c : Fin m) :
    x (port c 1)+x (port c 2)+x (port c 1)=1 ∧
      x (port c 2)+x (port c 3)+x (port c 2)=1 := by
  have rot1 : rot _ (port c 1) = port c 2 := WiringIncidence.east rfl c _ _ rfl
  have rot2 : rot _ (port c 2) = port c 3 := WiringIncidence.east rfl c _ _ rfl
  obtain ⟨fixed1,fixed2⟩ := locked (mask c)
  constructor
  · simpa only [rot1,wire_at,fixed1,show route down_ 1 c=c from rfl] using ok (port c 1)
  · simpa only [rot2,wire_at,fixed2,show route down_ 2 c=c from rfl] using ok (port c 2)

/-- Every cell pays for its integer solution with at least one negative
coordinate among two named data sites. -/
theorem negative_entry (down_ : Order m) (mask : Fin m → Bool) (x : Fin (m*6) → ℤ)
    (ok : Affine ℤ (rot _) (wires down_ mask false) x) (c : Fin m) :
    x (port c 2)<0 ∨ x (port c 3)<0 := by
  obtain ⟨one,two⟩ := locked_rows down_ mask x ok c
  omega

theorem no_natural (down_ : Order m) (mask : Fin m → Bool) (pos : 0<m) :
    ¬ ∃ x, Affine ℕ (rot _) (wires down_ mask false) x := by
  rintro ⟨x,ok⟩
  obtain ⟨one,two⟩ := locked_rows down_ mask x ok ⟨0,pos⟩
  omega

theorem raw (down_ : Order m) (mask : Fin m → Bool) (pos : 0<m) (b : Bool) :
    HistoryCNF.BinarySAT (SharingCircle.word (rot _) (wires down_ mask b)) ↔ b=true := by
  rw [SharingCircle.word_iff]
  cases b with
  | false =>
    refine ⟨?_,by simp⟩
    rintro ⟨x,ok⟩
    exact (no_natural down_ mask pos ⟨fun i => (x i).toNat,ok⟩).elim
  | true => exact ⟨fun _ => rfl,fun _ => ⟨_,positive down_ mask⟩⟩

/-- The displayed integer solution casts into every ring and extends to all
four numerical roles using `(x,x,1−x,0)`. The assignment is on the entire
parsed system after arbitrary injective renaming and row/literal reordering. -/
theorem spelling_feasible (R : Type*) [Ring R] (down_ : Order m) (mask : Fin m → Bool)
    (b : Bool) {name : SharingCircle.Site (m*6) ↪ ℕ} {w : Word}
    (spells : WiringNinePhase.Raw.Spells (rot _) (wires down_ mask b) name w) :
    WiringNinePhase.Raw.Feasible R w := by
  apply (WiringNinePhase.Raw.feasible_iff spells).mpr
  refine ⟨fun i => (value b (lane i) : R),fun i => ?_⟩
  simpa only [Function.comp_apply,Int.cast_add,Int.cast_one] using
    congrArg (fun z : ℤ => (z:R)) (integral down_ mask b i)

open private sums_relabel reorder from PhysicalPnp.WiringNinePhaseRaw

theorem raw_negative_entry (down_ : Order m) (mask : Fin m → Bool)
    {name : SharingCircle.Site (m*6) ↪ ℕ} {w : Word}
    (spells : WiringNinePhase.Raw.Spells (rot _) (wires down_ mask false) name w)
    {F : Std.Sat.CNF ℕ} (parsed : HistoryCNF.parse w=some F) (a : ℕ → ℤ)
    (ok : WiringNinePhase.Raw.Sums F a) (c : Fin m) :
    a (name (SharingCircle.data (port c 2)))<0 ∨ a (name (SharingCircle.data (port c 3)))<0 := by
  obtain ⟨G,H,p,rows,lits⟩ := spells
  obtain rfl := Option.some.inj (p.symm.trans parsed)
  exact negative_entry down_ mask _ (WiringNinePhase.Raw.project_sums _ _ _
    ((sums_relabel ..).mp ((reorder rows lits a).mpr ok))) c

def program (j : ℕ) (b : Bool) : Order (cells j*6) := wires (down j) (fun c => twist c.val) b

def file (j : ℕ) (b : Bool) : Word := SharingCircle.word (rot _) (program j b)

theorem file_iff (j : ℕ) (b : Bool) : HistoryCNF.BinarySAT (file j b) ↔ b=true :=
  raw _ _ (by simp [cells,side]) b

theorem file_feasible (R : Type*) [Ring R] (j : ℕ) (b : Bool) :
    WiringNinePhase.Raw.Feasible R (file j b) :=
  spelling_feasible R _ _ b (WiringNinePhase.Raw.canonical ..)

/-- Nonnegative integer assignments give a different answer on the very
same raw equations, since the two locked rows cannot both sum to one. -/
theorem natural_iff (j : ℕ) (b : Bool) :
    WiringNinePhase.Raw.Feasible ℕ (file j b) ↔ b=true := by
  cases b with
  | true =>
    exact ⟨fun _ => rfl,fun _ => WiringNinePhase.Raw.of_sat ℕ (WiringNinePhase.Raw.canonical ..)
      ((file_iff j true).mpr rfl)⟩
  | false =>
    refine ⟨?_,by simp⟩
    rintro ⟨F,a,parsed,ok⟩
    obtain ⟨G,H,p,rows,lits⟩ := WiringNinePhase.Raw.canonical (rot _) (program j false)
    obtain rfl := Option.some.inj (p.symm.trans parsed)
    have proj := WiringNinePhase.Raw.project_sums _ _ _
      ((sums_relabel ..).mp ((reorder rows lits a).mpr ok))
    exact (no_natural (down j) _ (by simp [cells,side]) ⟨_,proj⟩).elim

/-- The rational vector with every numerical coordinate equal to one third
also lies inside the unit cube and satisfies every selected ternary equation. -/
theorem unit_cube (F : Std.Sat.CNF α) :
    WiringNinePhase.Raw.Sums F (fun _ => (1/3 : ℚ)) ∧ (0:ℚ) ≤ 1/3 ∧ (1/3:ℚ) ≤ 1 := by
  refine ⟨?_,by norm_num⟩
  intro c _ chosen
  rw [WiringNinePhase.Raw.rowSum,List.map_const',chosen.1]
  change (1/3:ℚ)+(1/3+(1/3+0))=1
  norm_num

theorem same_length (j : ℕ) : (file j true).length=(file j false).length := SharingCircle.same_length ..

private theorem zero_lane : ∀ b s,table b s 0=if s then 5 else 4 := by decide

/-- The actual destination of source lane zero records the freely supplied
twist bit, including in the aperiodic canonical program. -/
theorem reveal (down_ : Order m) (mask : Fin m → Bool) (b : Bool) (c : Fin m) :
    decide (lane (wires down_ mask b (port c 0))=5)=mask c := by
  rw [wire_at,lane_port,zero_lane]
  cases mask c <;> decide

theorem square (j : ℕ) (mask : Fin (cells j) → Bool) (b : Bool) :
    Nonempty (WiringIncidence.Rectangle (WiringIncidence.named (rot _) (wires (down j) mask b))
      (side j) (side j)) := by
  constructor
  apply WiringIncidence.groupedRectangle (l:=5) (show side j*side j=cells j from rfl)
  intro r s c near
  let a := WiringIncidence.rowMajor (show side j*side j=cells j from rfl) (r,c)
  refine ⟨table b (mask a) 0,?_⟩
  change wires (down j) mask b (port a 0) = port _ _
  rw [wire_at]
  have travels : route (down j) (table b (mask a) 0)=down j := by
    rw [zero_lane]
    cases mask a <;> rfl
  dsimp only
  rw [travels]
  exact congrArg (fun z => port z _) (WiringIncidence.south rfl r s c near)

theorem raw_square (j : ℕ) (b : Bool) : ∃ F, HistoryCNF.parse (file j b)=some F ∧
    Nonempty (WiringIncidence.Rectangle F (side j) (side j)) :=
  ⟨_,WiringIncidence.parsed ..,square j _ b⟩

end PhysicalPnp.WiringIntegralControl
