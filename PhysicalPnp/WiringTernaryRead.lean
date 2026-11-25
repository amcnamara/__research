import PhysicalPnp.WiringTernaryGreedy
import PhysicalPnp.SpectralRawFormula

/-! Read the ordinary binary CNF, recover consecutive junction records,
and return a model on the original numeric names. An inconsistent affine
system and a consistent chart that the peeling rule cannot resolve have
separate outcomes. -/
namespace PhysicalPnp.WiringTernary

open Std.Sat
open SharingCircle (Triple)
open WiringResidue (Wiring formula)

inductive Answer (α : Type) where
  | inconsistent | blocked | witness (a : α)
  deriving Repr, DecidableEq

def solve (W : Wiring (Fin n)) : Answer (Vector Bool n) :=
  match eliminate W with
  | none=>.inconsistent
  | some C=>match greedy C with
    | none=>.blocked
    | some t=>.witness (Vector.ofFn (fun i=>lower (realize C t.get i)))

theorem solve_model (W : Wiring (Fin n)) (v : Vector Bool n) (got : solve W=.witness v) :
    (formula W).eval v.get=true := by
  cases hc:eliminate W with
  | none=>simp [solve,hc] at got
  | some C=>
    cases hg:greedy C with
    | none=>simp [solve,hc,hg] at got
    | some t=>
      have eq : Vector.ofFn (fun i=>lower (realize C t.get i))=v:=by simpa [solve,hc,hg] using got
      subst v
      rw [show (Vector.ofFn (fun i=>lower (realize C t.get i))).get=(lower ∘ realize C t.get) from
        funext (fun i=>by simp [Vector.get])]
      exact lower_models W _ ((chart_image W C hc _).mp ⟨t.get,rfl⟩) (greedy_sound C t hg)

theorem solve_inconsistent (W : Wiring (Fin n)) (got : solve W=.inconsistent) :
    ¬∃v,Satisfies W v := by
  cases hc:eliminate W with
  | none=>rintro ⟨v,h⟩;simpa [hc,Represents] using (eliminate_spec W v).mpr h
  | some C=>cases hg:greedy C <;> simp [solve,hc,hg] at got

theorem solve_found (W : Wiring (Fin n)) (C : Chart n n) (hc : eliminate W=some C)
    (order : List (Fin n)) (h : discover n (List.finRange n) (entries C)=some order) :
    ∃v,solve W=.witness v := by
  obtain ⟨t,ok⟩:=greedy_complete C order h
  simp [solve,hc,ok]

def positive : CNF.Clause α → Option (Triple α)
  | [(a,true),(b,true),(c,true)]=>some ⟨a,b,c⟩
  | _=>none

def parseRows [DecidableEq α] : CNF α→Option (Wiring α)
  | []=>some []
  | a::b::c::d::rest=>do
    let t ← positive a
    if t.rows=[a,b,c,d] then return t::(←parseRows rest)
    else none
  | _=>none

@[simp] theorem parse_formula [DecidableEq α] (W : Wiring α) :
    parseRows (formula W)=some W := by
  induction W with
  | nil=>rfl
  | cons t ts ih=>
    change parseRows ((t.rows)++formula ts)=_
    simp [Triple.rows,parseRows,positive,ih]

theorem parseRows_eq [DecidableEq α] (F : CNF α) (W : Wiring α) (hit : parseRows F=some W) :
    formula W=F := by
  induction F using parseRows.induct generalizing W with
  | case1=>simpa [parseRows] using congrArg (Option.map formula) hit.symm
  | case2 a b c d rest ih=>
    cases p:positive a with
    | none=>simp [parseRows,p] at hit
    | some t=>
      by_cases agrees:t.rows=[a,b,c,d]
      · cases q:parseRows rest with
        | none=>simp [parseRows,p,agrees,q] at hit
        | some ws=>
          have eq : t::ws=W:=by simpa [parseRows,p,agrees,q] using hit
          subst W
          change t.rows++formula ws=_
          rw [agrees,ih _ q];rfl
      · simp [parseRows,p,agrees] at hit
  | case3=>simp [parseRows] at hit

/-- `none` also represents a well-formed CNF outside the junction spelling. -/
def read (w : Word) : Option (Answer (ℕ→Bool)) := do
  let p ← SpectralRawFormula.parse w
  let W ← parseRows p.formula
  match solve W with
  | .inconsistent=>return .inconsistent
  | .blocked=>return .blocked
  | .witness s=>return .witness (SpectralRawFormula.extend p s.get)

theorem read_witness (w : Word) (a : ℕ→Bool) (hit : read w=some (.witness a)) :
    ∃F,HistoryCNF.parse w=some F ∧ F.eval a=true := by
  cases fp:SpectralRawFormula.parse w with
  | none=>simp [read,fp] at hit
  | some p=>
    obtain ⟨F,raw,rfl⟩:=(SpectralRawFormula.parse_eq ..).mp fp
    cases wp:parseRows (SpectralRawFormula.pack F).formula with
    | none=>simp [read,fp,wp] at hit
    | some W=>
      cases answer:solve W with
      | inconsistent=>simp [read,fp,wp,answer] at hit
      | blocked=>simp [read,fp,wp,answer] at hit
      | witness v=>
        have ha : SpectralRawFormula.extend (SpectralRawFormula.pack F) v.get=a:=by simpa [read,fp,wp,answer] using hit
        subst a
        refine ⟨F,raw,(HotReadout.violations_zero ..).mp ?_⟩
        rw [SpectralRawFormula.extend_energy]
        have m:=solve_model W v answer
        rw [parseRows_eq _ _ wp] at m
        exact (HotReadout.violations_zero ..).mpr m

theorem read_inconsistent (w : Word) (hit : read w=some .inconsistent) : ¬HistoryCNF.BinarySAT w := by
  rw [SpectralRawFormula.parse_sat]
  rintro ⟨p,hp,x,hx⟩
  cases hw:parseRows p.formula with
  | none=>simp [read,hp,hw] at hit
  | some W=>
    cases eq:solve W with
    | inconsistent=>
      rw [←parseRows_eq _ _ hw] at hx
      exact solve_inconsistent W eq ⟨_,(lift_models W x).mp hx⟩
    | blocked=>simp [read,hp,hw,eq] at hit
    | witness v=>simp [read,hp,hw,eq] at hit

end PhysicalPnp.WiringTernary
