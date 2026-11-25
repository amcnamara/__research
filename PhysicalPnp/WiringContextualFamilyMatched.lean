import PhysicalPnp.WiringContextualFamily

/-! A positive mate retains every literal address and clause boundary of a
contextual source. The pair has the same source bit length, the same number
of compiled stations and the same output file length. Repeated copies grow
with exact, public size formulas. -/
namespace PhysicalPnp.WiringContextual.Family

open Std.Sat (CNF)
open WiringSATTriples (source)
open SharingCircle (rot Order)
open WiringProjective (IsProjection)
open WiringProjective.Moments (Witness of_projectors energy energy_level)

def positive (F : CNF α) : CNF α := F.map (fun c=>c.map (fun l=>(l.1,true)))

theorem positive_names (F : CNF ℕ) :
    SpectralRawFormula.occurrences (positive F)=SpectralRawFormula.occurrences F := by
  simp [SpectralRawFormula.occurrences,positive,List.flatMap_map,Function.comp_def,List.map_map]

theorem positive_shapes (F : CNF α) : (positive F).map List.length=F.map List.length := by
  simp [positive,List.map_map,Function.comp_def]

theorem positive_nonempty {F : CNF α} (h : []∉F) : []∉positive F := by
  simpa [positive] using h

theorem positive_sat {F : CNF α} (h : []∉F) : (positive F).eval (fun _=>true)=true := by
  apply List.all_eq_true.mpr
  rintro c hc
  obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hc
  cases d with
  | nil => exact (h hd).elim
  | cons l ls => simp [CNF.Clause.eval]

theorem positive_relabel (F : CNF α) (f : α→β) :
    (positive F).relabel f=positive (F.relabel f) := by
  simp [positive,CNF.relabel,CNF.Clause.relabel,List.map_map,Function.comp_def,Prod.map]

theorem source_bits (F : CNF (Fin n)) :
    (HistoryCNF.serialize (positive F)).length=(HistoryCNF.serialize F).length := by
  simp [SerializedCNFSize.exact_size,SerializedCNFSize.length,SerializedCNFSize.body,
    positive,List.map_map,Function.comp_def]

private theorem packed_rows (G : CNF ℕ) : (SpectralRawFormula.pack G).formula.length=G.length := by
  simp [SpectralRawFormula.pack]

theorem station_census {w : Word} {G : CNF ℕ} (p : HistoryCNF.parse w=some G) (clean : []∉G) :
    SingleRailSAT.stations w=210*(3+(SpectralRawFormula.occurrences G).toFinset.card+
      3*G.length+4*(G.map List.length).sum) := by
  rw [SingleRailSAT.stations,WiringSATTriples.board_length,packed p clean,
    LocalReferenceSpin.literalCount,SpectralRawFormula.clause_shape]
  rw [packed_rows,SpectralRawFormula.exact_size]
  ring

theorem compiled_bits {u v : Word} (same : SingleRailSAT.stations u=SingleRailSAT.stations v) :
    (SingleRailSAT.file u).length=(SingleRailSAT.file v).length := by
  rw [SingleRailSAT.file_eq,SingleRailSAT.file_eq]
  have helper {i j : ℕ} (same_ : i=j) (p : Order i) (q : Order j) :
      (SharingCircle.word (rot i) p).length=(SharingCircle.word (rot j) q).length := by
    subst j;exact SharingCircle.same_length _ _ _
  exact helper same _ _

theorem positive_projection {w : Word} (yes : HistoryCNF.BinarySAT w) : ProjectiveRing w := by
  obtain ⟨v,ok⟩:=(WiringSATTriples.board_iff w).mpr yes
  let P (i : ℕ) : Mat := if v i then 1 else 0
  apply projective_of_board (P:=P)
  refine ⟨fun i=>?_,fun t ht=>?_⟩
  · cases z:v i <;> simp [P,z,WiringProjective.zero,WiringProjective.one]
  · have row:=ok t ht
    cases a:v t.a <;> cases b:v t.b <;> cases c:v t.c <;>
      simp [SharingCircle.Triple.Holds,P,a,b,c] at row ⊢

theorem relaxed {w : Word} (h : ProjectiveRing w) :
    ∃M : Witness (rot _) (SingleRailSAT.program w),3*energy M=(SingleRailSAT.stations w:ℚ) := by
  obtain ⟨P,r,s⟩:=h
  exact ⟨of_projectors _ _ P r s,energy_level _⟩

/-- Every feasible moment table for either mate has this same value. -/
theorem matched_energy {u v : Word} (same : SingleRailSAT.stations u=SingleRailSAT.stations v)
    (X : Witness (rot _) (SingleRailSAT.program u)) (Y : Witness (rot _) (SingleRailSAT.program v)) :
    energy X=energy Y := by
  have h:=energy_level X
  have j:=energy_level Y
  have eq_ : (SingleRailSAT.stations u:ℚ)=SingleRailSAT.stations v := by exact_mod_cast same
  linarith

def repeated (F : List α) : ℕ→List α
  | 0=>[]
  | k+1=>F++repeated F k

@[simp] theorem mem_repeated (F : List α) (k : ℕ) (c : α) : c∈repeated F (k+1) ↔ c∈F := by
  induction k with
  | zero => simp [repeated]
  | succ k ih => change c∈F++repeated F (k+1) ↔ _;simp [ih]

theorem repeated_map (F : List α) (k : ℕ) (f : α→β) : (repeated F k).map f=repeated (F.map f) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repeated,ih]

theorem sum_repeated (F : List ℕ) (k : ℕ) : (repeated F k).sum=k*F.sum := by
  induction k with
  | zero => simp [repeated]
  | succ k ih => simp [repeated,ih,Nat.succ_mul,Nat.add_comm]

theorem length_repeated (F : List α) (k : ℕ) : (repeated F k).length=k*F.length := by
  induction k with
  | zero => simp [repeated]
  | succ k ih => simp [repeated,ih,Nat.succ_mul,Nat.add_comm]

private theorem union_repeated (F : CNF ℕ) (k : ℕ) :
    (SpectralRawFormula.occurrences (repeated F (k+1))).toFinset=(SpectralRawFormula.occurrences F).toFinset := by
  ext i;simp [SpectralRawFormula.occurrences]

def formula (k : ℕ) (b : Bool) : CNF (Fin 40) :=
  repeated (if b then positive Raw.typed else Raw.typed) (k+1)

def input (k : ℕ) (b : Bool) := HistoryCNF.serialize (formula k b)
def file (k : ℕ) (b : Bool) := SingleRailSAT.file (input k b)

private theorem named_eq : Raw.typed.relabel Fin.val=Raw.named :=
  Option.some.inj ((HistoryCNF.parse_serialize Raw.typed).symm.trans Raw.parsed)

private def base (b : Bool) := if b then positive Raw.named else Raw.named

theorem parse (k : ℕ) (b : Bool) : HistoryCNF.parse (input k b)=some (repeated (base b) (k+1)) := by
  rw [input,HistoryCNF.parse_serialize]
  apply congrArg some
  cases b <;> simp only [formula,base,Bool.false_eq_true,if_false,if_true,CNF.relabel,repeated_map]
  · exact congrArg (fun z=>repeated z (k+1)) named_eq
  · exact congrArg (fun z=>repeated z (k+1)) ((positive_relabel ..).trans (congrArg positive named_eq))

private theorem uses (k : ℕ) : Uses (repeated (base false) (k+1)) Raw.named ∧
    Uses Raw.named (repeated (base false) (k+1)) := by
  simp only [Uses,base,Bool.false_eq_true,if_false,mem_repeated]
  exact ⟨uses_refl _,uses_refl _⟩

theorem original (k : ℕ) (b : Bool) : HistoryCNF.BinarySAT (input k b) ↔ b=true := by
  cases b with
  | false => exact iff_of_false (negative (parse k false) (uses k).2) Bool.false_ne_true
  | true =>
    have alltrue:=positive_sat (F:=Raw.named) (nonempty (uses_refl _))
    refine ⟨fun _=>rfl,fun _=>⟨_,parse k true,fun _=>true,?_⟩⟩
    apply List.all_eq_true.mpr
    intro c hc
    exact List.all_eq_true.mp alltrue c ((mem_repeated ..).mp hc)

theorem compiled (k : ℕ) (b : Bool) : HistoryCNF.BinarySAT (file k b) ↔ b=true :=
  (SingleRailSAT.file_iff _).trans (original k b)

theorem models (k : ℕ) (b : Bool) : ProjectiveRing (input k b) := by
  cases b with
  | false => exact projective (parse k false) (uses k).1
  | true => exact positive_projection ((original k true).mpr rfl)

private theorem base_stats (b : Bool) : (SpectralRawFormula.occurrences (base b)).toFinset.card=40 ∧
    (base b).length=120 ∧ ((base b).map List.length).sum=270 := by
  have names:=(Raw.census).2.1
  dsimp only [Raw.source] at names
  rw [Raw.packed,SpectralRawFormula.exact_size] at names
  have rows:=(Raw.census).2.2.1
  dsimp only [Raw.source] at rows
  rw [Raw.packed] at rows
  rw [packed_rows] at rows
  have lits:=(Raw.census).2.2.2.1
  dsimp only [Raw.source] at lits
  rw [Raw.packed,LocalReferenceSpin.literalCount,SpectralRawFormula.clause_shape] at lits
  cases b with
  | false => exact ⟨names,rows,lits⟩
  | true =>
    change (SpectralRawFormula.occurrences (positive Raw.named)).toFinset.card=40 ∧ _ ∧ _
    exact ⟨(congrArg (fun ns : List ℕ=>ns.toFinset.card) (positive_names _)).trans names,
      (List.length_map _).trans rows,(congrArg List.sum (positive_shapes _)).trans lits⟩

theorem input_length (k : ℕ) (b : Bool) : (input k b).length=1+3534*(k+1) := by
  have length_ := Raw.input_length
  rw [Raw.word,SerializedCNFSize.exact_size] at length_
  change 1+(Raw.typed.map (fun c=>2+SerializedCNFSize.body c)).sum=3535 at length_
  have core : (Raw.typed.map (fun c=>2+SerializedCNFSize.body c)).sum=3534 := by omega
  have pos := source_bits Raw.typed
  rw [SerializedCNFSize.exact_size,SerializedCNFSize.exact_size] at pos
  unfold SerializedCNFSize.length at pos
  have pos' : ((positive Raw.typed).map (fun c=>2+SerializedCNFSize.body c)).sum=3534 := by omega
  cases b <;> simp only [input,formula,Bool.false_eq_true,if_false,if_true,SerializedCNFSize.exact_size,
    SerializedCNFSize.length,repeated_map,sum_repeated,core,pos',Nat.mul_comm]

theorem stations (k : ℕ) (b : Bool) : SingleRailSAT.stations (input k b)=311430+302400*k := by
  have clean : []∉base b := by
    have no := nonempty (uses_refl Raw.named)
    cases b <;> simp only [base,Bool.false_eq_true,if_false,if_true]
    · exact no
    · exact positive_nonempty no
  have count_ := station_census (parse k b) (fun hit=>clean ((mem_repeated ..).mp hit))
  obtain ⟨names,rows,lits⟩:=base_stats b
  rw [union_repeated,length_repeated,repeated_map,sum_repeated,names,rows,lits] at count_
  omega

theorem file_length (k : ℕ) : (file k false).length=(file k true).length :=
  compiled_bits ((stations k false).trans (stations k true).symm)

theorem unbounded (limit : ℕ) : ∃ w : Word,limit≤SingleRailSAT.stations w ∧
    ¬HistoryCNF.BinarySAT (SingleRailSAT.file w) ∧ ProjectiveRing w :=
  ⟨input limit false,by rw [stations];omega,fun h=>Bool.false_ne_true ((compiled limit false).mp h),models ..⟩

end PhysicalPnp.WiringContextual.Family
