import PhysicalPnp.ShellMonotone
import PhysicalPnp.HistoryBoundaryCodeCapacity

/-! A finite positive-rail simulation of an arbitrary shell rule. Missing
ports stay missing. At an occupied port a logical symbol is possible exactly
when its code is included in the physically active rails. Taking unions of
permitted output codes gives an increasing transition even on invalid
rail settings. Any antichain code decodes exactly on encoded trajectories.
The choice of coordinates and truth tables is independent of input length. -/

namespace PhysicalPnp.ShellMonotone

open ShellSerial
open HistoryBoundaryCodeCapacity (Cells Separated below below_mono below_encoded)

def Fits (code : A→Cells b) : Option A→Option (Cells b)→Prop
  | none,none=>True
  | some a,some r=>code a⊆r
  | _,_=>False

instance (code : A→Cells b) (x : Option A) (y : Option (Cells b)) : Decidable (Fits code x y) := by
  cases x <;> cases y <;> unfold Fits <;> infer_instance

private theorem fits_mono (code : A→Cells b) (x : Option A) (y z : Option (Cells b))
    (le : PortLE y z) (allowed : Fits code x y) : Fits code x z := by
  cases x <;> cases y <;> cases z <;> first | exact allowed.trans le | exact trivial | exact False.elim allowed | exact False.elim le

theorem fits_exact (code : A→Cells b) (sep : Separated code) (x y : Option A) :
    Fits code x (y.map code) ↔ x=y := by
  cases x with
  | none => cases y <;> simp [Fits]
  | some x =>
    cases y with
    | none=>simp [Fits]
    | some y=>exact ⟨fun h=>congrArg some (sep x y h),fun h=>by rw [Option.some.inj h]; exact Finset.Subset.rfl⟩

def settings [Fintype A] (code : A→Cells b) (ports : Port k→Option (Cells b)) :
    Finset (Port k→Option A) :=
  Finset.univ.filter (fun choice=>∀z,Fits code (choice z) (ports z))

theorem settings_order [Fintype A] (code : A→Cells b) {x y : Port k→Option (Cells b)}
    (rel : ∀z,PortLE (x z) (y z)) : settings code x⊆settings code y := by
  intro f hf
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun z=>?_⟩
  exact fits_mono code (f z) (x z) (y z) (rel z) ((Finset.mem_filter.mp hf).2 z)

theorem settings_exact [Fintype A] [DecidableEq A] (code : A→Cells b) (sep : Separated code)
    (ports : Port k→Option A) : settings code (fun z=>(ports z).map code)={ports} := by
  ext f
  simp only [settings,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  exact ⟨fun h=>funext (fun z=>(fits_exact code sep _ _).mp (h z)),
    fun h z=>(fits_exact code sep _ _).mpr (congrFun h z)⟩

def positiveTick [Fintype A] (code : A→Cells b) (D : Device k A)
    (tags : Tags k) (center : Cells b) (ports : Port k→Option (Cells b)) : Cells b :=
  ((below code center).product (settings code ports)).biUnion (fun q=>code (D.tick tags q.1 q.2))

theorem tick_order [Fintype A] (code : A→Cells b) (D : Device k A) (tags : Tags k)
    (a a' : Cells b) (x y : Port k→Option (Cells b)) (sub : a⊆a') (rel : ∀z,PortLE (x z) (y z)) :
    positiveTick code D tags a x⊆positiveTick code D tags a' y := by
  intro j hj
  obtain ⟨q,inDomain,emits⟩:=Finset.mem_biUnion.mp hj
  obtain ⟨atCenter,atPorts⟩:=Finset.mem_product.mp inDomain
  exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_product.mpr
    ⟨below_mono code sub atCenter,settings_order code rel atPorts⟩,emits⟩

theorem tick_encoded [Fintype A] [DecidableEq A] (code : A→Cells b) (sep : Separated code)
    (D : Device k A) (tags : Tags k) (a : A) (ports : Port k→Option A) :
    positiveTick code D tags (code a) (fun z=>(ports z).map code)=code (D.tick tags a ports) := by
  simp [positiveTick,below_encoded code sep,settings_exact code sep]

def lift [Fintype A] (code : A→Cells b) (D : Device k A) : Device k (Cells b) where
  load tags symbol:=code (D.load tags symbol)
  tick:=positiveTick code D
  read:=HistoryBoundaryCodeCapacity.read code D.read

theorem ordered_lift [Fintype A] (code : A→Cells b) (D : Device k A) : Ordered (lift code D) where
  tick tags a b x y sub rel:=tick_order code D tags a b x y sub rel
  read:=fun _ _ sub=>Bool.le_iff_imp.mpr (HistoryBoundaryCodeCapacity.upward_read code D.read sub)

/-- Two independent data rails. A raw sign selects its matching rail before
the increasing local transfer. Delimiter and blank remain the usual fixed
framing symbols. -/
def bits (b : Bool) : Finset Bool := {b}

theorem incomparable : ¬bits false⊆bits true ∧ ¬bits true⊆bits false := by decide

def dataLoad (code : A→Cells b) (D : Device k A) (tags : Tags k) (rails : Finset Bool) : Cells b :=
  rails.biUnion (fun s=>code (D.load tags (.bit s)))

def TwoRail [Preorder R] (D : Device k R) : Prop :=
  ∃ access : Tags k→Finset Bool→R, (∀tags,Monotone (access tags)) ∧
    ∀tags bit,access tags (bits bit)=D.load tags (.bit bit)

theorem two_rail [Fintype A] (code : A→Cells b) (D : Device k A) : TwoRail (lift code D) := by
  refine ⟨dataLoad code D,?_,?_⟩
  · intro tags x y sub j yes
    obtain ⟨bit,atInput,on⟩:=Finset.mem_biUnion.mp yes
    exact Finset.mem_biUnion.mpr ⟨bit,sub atInput,on⟩
  · intro tags s; simp [dataLoad,bits,lift]

/-- An alternative treats both framing marks as categorical rails as well.
The four-symbol loader is positive on every setting of these physical wires. -/
def markLoad (code : A→Cells b) (D : Device k A) (tags : Tags k) (rails : Finset Mark) : Cells b :=
  rails.biUnion (fun s=>code (D.load tags s))

theorem mark_load_order (code : A→Cells b) (D : Device k A) (tags : Tags k) : Monotone (markLoad code D tags) := by
  intro x y sub j yes
  obtain ⟨s,m,on⟩:=Finset.mem_biUnion.mp yes
  exact Finset.mem_biUnion.mpr ⟨s,sub m,on⟩

theorem mark_load_exact (code : A→Cells b) (D : Device k A) (tags : Tags k) (m : Mark) :
    markLoad code D tags {m}=code (D.load tags m) := by simp [markLoad]

theorem next_exact [Fintype A] [DecidableEq A] (code : A→Cells b) (sep : Separated code)
    (D : Device k A) (row : Site k m→A) : next (lift code D) (code ∘ row)=code ∘ next D row := by
  funext p
  have wired : (fun z=>(neighbor p z).map (code ∘ row))=
      (fun z=>((neighbor p z).map row).map code) := by
    funext z
    cases neighbor p z <;> rfl
  change positiveTick code D (walls p.val) (code (row p)) _=_
  rw [wired]
  exact tick_encoded code sep D _ _ _

theorem same_time [Fintype A] [DecidableEq A] (code : A→Cells b) (sep : Separated code)
    (D : Device k A) (row : Site k m→A) (t : ℕ) :
    timeline (lift code D) (code ∘ row) t=code ∘ timeline D row t := by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [timeline,ih,next_exact code sep]; rfl

theorem answer_exact [Fintype A] [DecidableEq A] (code : A→Cells b) (sep : Separated code)
    (D : Device (d+1) A) (m t : ℕ) (x w : Word) :
    answer (lift code D) m t x w=answer D m t x w := by
  have loaded : load (lift code D) (m:=m) x w=code ∘ load D x w := rfl
  change HistoryBoundaryCodeCapacity.read code D.read (timeline (lift code D) _ t (origin d m))=_
  rw [loaded,same_time code sep]
  exact HistoryBoundaryCodeCapacity.read_encoded code sep D.read _

/-- Numbered states give an executable one-hot choice requiring one ordinary
binary memory coordinate per local state; a site can store any rail subset. -/
def oneHot (a : Fin q) : Cells q := {a}

theorem oneHot_separated (q : ℕ) : Separated (@oneHot q) := by
  intro a b sub
  exact Finset.mem_singleton.mp (sub (Finset.mem_singleton_self a))

theorem physical_alphabet (b : ℕ) : Fintype.card (Cells b)=2^b := by simp [Cells]

/-- The same shell construction also works with the existing executable
middle-layer code whenever its binomial capacity is sufficient. -/
theorem middle_layer {q b : ℕ} (fits : q≤HistoryBoundaryCodeCapacity.capacity b)
    (D : Device (d+1) (Fin q)) (m t : ℕ) (x w : Word) :
    answer (lift (HistoryBoundaryCodeCapacity.layout fits) D) m t x w=answer D m t x w := by
  exact answer_exact _ ((HistoryBoundaryCodeCapacity.universal_iff _).mp
    (HistoryBoundaryCodeCapacity.layout_universal fits)) D m t x w

end PhysicalPnp.ShellMonotone
