import PhysicalPnp.AnchoredWordCNF
import PhysicalPnp.RobustWitnessRaw

/-! Length-preserving transfer between signed word rules, the original parsed
CNF, and robust zeros of its real field. Positions default to the ordinary
dense numeric-name parser. A supplied order remaps positions to its names. -/
namespace PhysicalPnp.AnchoredWordCNF

open Std.Sat
open AnchoredWord (Ban Valid)
open SpectralRawFormula (Packed)

def decode (order : Equiv.Perm (Fin n)) (w : Word) (size : w.length=n) : Fin n→Bool :=
  fun i=>w.get ⟨(order.symm i).val,by rw [size];exact (order.symm i).isLt⟩

theorem decode_word (order : Equiv.Perm (Fin n)) (w : Word) (size : w.length=n) :
    word order (decode order w size)=w := by
  apply List.ext_getElem
  · simp [word,size]
  · intro i h g;simp [word,decode]

theorem file_model (h : ℕ) (order : Equiv.Perm (Fin n)) (F : CNF (Fin n)) (rs : List Ban)
    (compiled : compile h order F=some rs) :
    (∃a,F.eval a=true) ↔ ∃w : Word,w.length=n ∧ Valid rs w := by
  constructor
  · rintro ⟨a,yes⟩
    exact ⟨word order a,by simp [word],(compile_exact h order F rs compiled a).mpr yes⟩
  · rintro ⟨w,size,good⟩
    refine ⟨decode order w size,(compile_exact h order F rs compiled _).mp ?_⟩
    rwa [decode_word]

abbrev Loaded := Σ _ : ℕ,List Ban
abbrev Ordering := (p : Packed)→Equiv.Perm (Fin p.names.length)

def loadWith (h : ℕ) (o : Ordering) (w : Word) : Option Loaded := do
  let p←SpectralRawFormula.parse w
  let rs←compile h (o p) p.formula
  return ⟨p.names.length,rs⟩

def load (h : ℕ) (w : Word) := loadWith h (fun _=>1) w

theorem loadWith_of_parse (h : ℕ) (o : Ordering) (w : Word) (p : Packed)
    (parsed : SpectralRawFormula.parse w=some p) (covered : Covered h (o p) p.formula) :
    ∃rs,loadWith h o w=some ⟨p.names.length,rs⟩ := by
  obtain ⟨rs,ok⟩:=Option.isSome_iff_exists.mp ((compile_isSome_iff ..).mpr covered)
  exact ⟨rs,by simp [loadWith,parsed,ok]⟩

theorem load_of_parse (h : ℕ) (w : Word) (p : Packed) (parsed : SpectralRawFormula.parse w=some p)
    (covered : Covered h 1 p.formula) : ∃rs,load h w=some ⟨p.names.length,rs⟩ :=
  loadWith_of_parse h (fun _=>1) w p parsed covered

theorem load_iff (h : ℕ) (w : Word) :
    (load h w).isSome=true ↔ ∃p,SpectralRawFormula.parse w=some p ∧ Covered h 1 p.formula := by
  cases eq:SpectralRawFormula.parse w with
  | none=>simp [load,loadWith,eq]
  | some p=>
    cases comp:compile h 1 p.formula <;> simp [load,loadWith,eq,←compile_isSome_iff,comp]

theorem raw_iffWith (h : ℕ) (o : Ordering) (w : Word) (n : ℕ) (rules : List Ban)
    (loaded : loadWith h o w=some ⟨n,rules⟩) :
    HistoryCNF.BinarySAT w ↔ ∃v : Word,v.length=n ∧ Valid rules v := by
  rw [SpectralRawFormula.parse_sat]
  cases parsed:SpectralRawFormula.parse w with
  | none=>simp [loadWith,parsed] at loaded
  | some p=>
    cases comp:compile h (o p) p.formula with
    | none=>simp [loadWith,parsed,comp] at loaded
    | some rs=>
      have eq : (⟨p.names.length,rs⟩ : Loaded)=⟨n,rules⟩:=by simpa [loadWith,parsed,comp] using loaded
      cases eq
      simpa using file_model _ _ _ _ comp

theorem raw_iff (h : ℕ) (w : Word) (n : ℕ) (rules : List Ban) (loaded : load h w=some ⟨n,rules⟩) :
    HistoryCNF.BinarySAT w ↔ ∃v : Word,v.length=n ∧ Valid rules v :=
  raw_iffWith h (fun _=>1) w n rules loaded

theorem original_witness (h : ℕ) (w : Word) (p : Packed) (parsed : SpectralRawFormula.parse w=some p)
    (order : Equiv.Perm (Fin p.names.length)) (rules : List Ban) (compiled : compile h order p.formula=some rules)
    (v : Word) (size : v.length=p.names.length) (accepted : Valid rules v) :
    ∃F,HistoryCNF.parse w=some F ∧ F.eval (SpectralRawFormula.extend p (decode order v size))=true := by
  obtain ⟨F,got,rfl⟩:=(SpectralRawFormula.parse_eq ..).mp parsed
  have ok:=(compile_exact _ _ _ _ compiled (decode order v size)).mp (by rwa [decode_word])
  exact ⟨F,got,(HotReadout.violations_zero ..).mp
    ((SpectralRawFormula.extend_energy ..).trans ((HotReadout.violations_zero ..).mpr ok))⟩

theorem robust_iff (h : ℕ) (w : Word) (n : ℕ) (rules : List Ban) (loaded : load h w=some ⟨n,rules⟩) :
    (∃u,RobustWitness.Cube u ∧ RobustWitness.field (RobustWitness.load w).source u=0) ↔
      ∃v : Word,v.length=n ∧ Valid rules v :=
  (RobustWitness.raw_zero w).trans (raw_iff h w n rules loaded)

theorem noisy_iff (h : ℕ) (w : Word) (n : ℕ) (rules : List Ban) (loaded : load h w=some ⟨n,rules⟩)
    (g : RobustWitness.Point ℝ (RobustWitness.load w).names→ℝ) (cont : ContinuousOn g {u | RobustWitness.Cube u})
    (close : ∀u,RobustWitness.Cube u→|g u-RobustWitness.field (RobustWitness.load w).source u|<1) :
    (∃u,RobustWitness.Cube u ∧ g u=0) ↔ ∃v : Word,v.length=n ∧ Valid rules v :=
  (RobustWitness.raw_robust w g cont close).trans (raw_iff h w n rules loaded)

end PhysicalPnp.AnchoredWordCNF
