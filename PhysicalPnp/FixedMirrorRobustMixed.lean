import PhysicalPnp.FixedMirrorRobust
import PhysicalPnp.HistoryBoundaryUnknownNoise

/-! A second autonomous reader uses the same dual-rail code and accepts any
4095 total flipped ports per cell. Its finite decoder searches the 4096 logical
labels for one within the Hamming radius. This direction-free decoder uses
both lit and unlit coordinates. -/
namespace PhysicalPnp.FixedMirror.Robust.Mixed

open HistoryBoundaryCodeNoise (directed directed_triangle)

/-- The number of differing port values. -/
def errors (a b : Store) := directed a b + directed b a
def allowed (a b : Store) : Prop := errors a b≤4095
instance (a b : Store) : Decidable (allowed a b) := inferInstanceAs (Decidable (errors a b≤4095))

theorem symmetric (a b : Store) : errors a b=errors b a := Nat.add_comm ..
theorem triangle (a b c : Store) : errors a c≤errors a b+errors b c := by
  unfold errors
  have f := directed_triangle a b c
  have r := directed_triangle c b a
  omega

theorem apart {a b : Cell} (different : a≠b) : errors (code a) (code b)=8192 := by
  rw [errors,directed_eq different,directed_eq different.symm]

theorem unique {a b : Cell} {x : Store} (ha : allowed (code a) x) (hb : allowed (code b) x) : a=b := by
  by_contra ne
  have t := triangle (code a) x (code b)
  rw [apart ne,symmetric x (code b)] at t
  unfold allowed at ha hb
  omega

/-- A public finite list, independent of the input file. Outside every
correctable ball the rule uses label zero. -/
def accepts (x : Store) (j : Fin 4096) := decide (allowed (code (index.symm j)) x)
def decode (x : Store) : Cell :=
  index.symm (((List.finRange 4096).find? (accepts x)).getD 0)

theorem decode_received {c : Cell} {x : Store} (good : allowed (code c) x) : decode x=c := by
  have present : accepts x (index c)=true := by simpa only [accepts,Equiv.symm_apply_apply,decide_eq_true_eq] using good
  cases choice : (List.finRange 4096).find? (accepts x) with
  | none =>
    exact False.elim (List.find?_eq_none.mp choice (index c) (List.mem_finRange _) present)
  | some i =>
    rw [decode,choice,Option.getD_some]
    have selected : accepts x i=true :=
      List.find?_some (p:=accepts x) (l:=List.finRange 4096) (a:=i) choice
    have near : allowed (code (index.symm i)) x := by simpa only [accepts,decide_eq_true_eq] using selected
    exact unique near good

private theorem clean (x : Store) : allowed x x := by simp [allowed,errors,directed]

def tick (l m r : Store) : Store := code (FixedMirror.rule (decode l) (decode m) (decode r))

theorem refreshes (l m r : Cell) (u v w : Store) (hl : allowed (code l) u)
    (hm : allowed (code m) v) (hr : allowed (code r) w) : tick u v w = code (FixedMirror.rule l m r) := by
  simp only [tick,decode_received hl,decode_received hm,decode_received hr]

def device : LocalDevice where
  State := Store
  load o m := code (FixedMirror.device.load o m)
  tick := tick
  read x := FixedMirror.device.read (decode x)
  quiescent := (refreshes _ _ _ _ _ _ (clean _) (clean _) (clean _)).trans
    (congrArg code FixedMirror.device.quiescent)

/-- The reader and its acceptance threshold are fixed even when the
adversary changes the split between additions and losses at every tick. -/
theorem canonical (a b : FixedSearch.Crossing.Files.Payload n) (obs : ℕ→ℤ→Store)
    (run : ConeTrace allowed tick (FixedSearch.Crossing.Files.file a b) (deadline n) obs) :
    device.read (obs (deadline n) 0) = HistoryCNF.binarySATLanguage (FixedSearch.Crossing.Files.file a b) := by
  let x := FixedSearch.Crossing.Files.file a b
  have track := tracks allowed tick refreshes x (deadline n) obs run (deadline n) 0 (by simp [inCone])
  dsimp only [device]
  exact (congrArg FixedMirror.device.read (decode_received track)).trans (FixedMirror.canonical a b)

theorem clean_run (x : Word) (T : ℕ) :
    ConeTrace allowed tick x T (evolve device.tick (device.start x)) :=
  ⟨fun _ _=>clean _,fun _ _ _=>clean _⟩

theorem area_iff {planck face : ℝ} (hp : 0<planck) :
    AreaSimulation.Budget (@Fintype.card device.State device.finiteState) planck face ↔
      planck*(16380*Real.log 2)≤face := by
  dsimp only [device]
  rw [Fintype.card_finset,Fintype.card_fin]
  exact HistoryBoundaryCodeCapacity.port_budget 16380 hp

/-- The intersection of two different codewords is at distance 4096 from
both. The radius 4095 is sharp for recovering the full logical cell. -/
theorem midpoint {a b : Cell} (ne : a≠b) :
    errors (code a) (code a∩code b)=4096 ∧ errors (code b) (code a∩code b)=4096 := by
  have half {u v : Cell} (diff : u≠v) : errors (code u) (code u ∩ code v)=4096 := by
    simpa only [errors,directed,Finset.sdiff_inter_self_left,
      Finset.sdiff_eq_empty_iff_subset.mpr (Finset.inter_subset_left (s₁:=code u) (s₂:=code v)),
      Finset.card_empty,Nat.add_zero] using (directed_eq diff : directed (code u) (code v)=4096)
  exact ⟨half ne,by rw [Finset.inter_comm]; exact half ne.symm⟩

private theorem labels_differ : index.symm 0 ≠ index.symm 1 :=
  fun h=> (by decide : (0:Fin 4096)≠1) (index.symm.injective h)

theorem no_decoder_at_4096 (reader : Store→Cell) :
    ¬ ∀ (c : Cell) (x : Store), errors (code c) x ≤ 4096 → reader x=c := by
  intro all
  obtain ⟨a,b⟩ := midpoint labels_differ
  exact labels_differ ((all _ _ a.le).symm.trans (all _ _ b.le))

/-- If one also requires increasing decoders for every logical readout and
table on this alphabet, the greatest direction-free radius is 2047. -/
theorem increasing_radius (r : ℕ) : HistoryBoundaryUnknownNoise.Universal code r ↔ r≤2047 := by
  rw [HistoryBoundaryUnknownNoise.universal_iff]
  constructor
  · intro every
    have limit := every _ _ labels_differ
    rw [directed_eq labels_differ] at limit
    omega
  · intro limit a b ne
    rw [directed_eq ne]
    omega

end PhysicalPnp.FixedMirror.Robust.Mixed
