import PhysicalPnp.WiringCurveControls
import PhysicalPnp.ClauseLocalBlocksParse

/-! Discover a candidate on the raw CNF itself. Each group has 36
clauses. The third numerical name in the first row of each twelve-row
cell identifies its outgoing copy port. The final comparison checks the
entire canonical byte string before releasing either verdict. -/
namespace PhysicalPnp.WiringCurve.Discovery

open Std.Sat SharingCircle
open Blocks (Program pos wires)

abbrev Rows := CNF ℕ
private def namedBlock (e σ : Order n) (i : Fin n) := ((block e σ i).relabel finProdFinEquiv).relabel Fin.val

def source (ps : Program r) : Rows := ((coded (rot _) (wires ps)).relabel Fin.val)

private theorem named (ps : Program r) : source ps=(List.finRange (3*r+3)).flatMap (namedBlock (rot _) (wires ps)) := by
  unfold source coded formula namedBlock
  simp only [CNF.relabel,List.map_flatMap,List.map_map,Function.comp_def]

theorem source_length (ps : Program r) : (source ps).length=36*(r+1) := by
  have each (i) : (namedBlock (rot _) (wires ps) i).length=12:=rfl
  rw [named,List.length_flatMap];simp [each];omega

private theorem chunk_head (xs : List α) (f : α→List β) (sizes : ∀i,(f i).length=12) (i : ℕ) (j : α)
    (found : xs[i]?=some j) : (xs.flatMap f)[12*i]?=(f j)[0]? := by
  induction xs generalizing i with
  | nil=>simp at found
  | cons a xs ih=>
    cases i with
    | zero=>simp only [List.getElem?_cons_zero,Option.some.injEq] at found;subst j
            rw [List.flatMap_cons,List.getElem?_append_left (by rw [sizes];decide)]
    | succ i=>simp only [List.getElem?_cons_succ] at found
              rw [List.flatMap_cons,List.getElem?_append_right (by rw [sizes];omega),sizes,
                show 12*(i+1)-12=12*i by omega];exact ih i found

/-- Select the copy-port literal; missing records and missing names are retained as `none`. -/
def readPort (rows : Array (CNF.Clause ℕ)) (j : Fin (r+1)) (l : Fin 3) : Option ℕ := do
  let row ← rows[12*(pos j l).val]?
  let literal ← row[2]?
  return literal.1

def address (j : Fin (r+1)) (l : Fin 3) := 1+4*(straight _ (pos j l)).val

theorem read_source (ps : Program r) (j : Fin (r+1)) (l : Fin 3) :
    readPort (source ps).toArray j l=some (address j (ps j l)) := by
  let i:=pos j l
  have at_ : (List.finRange (3*r+3))[i.val]?=some i:=by
    rw [List.getElem?_eq_getElem (by simp [i.isLt]),List.getElem_finRange];rfl
  simp only [readPort,List.getElem?_toArray,named]
  rw [chunk_head _ _ (fun _=>rfl) _ i at_]
  change some (1+4*(wires ps (pos j l)).val)=_
  rw [Blocks.wire_at];rfl

private theorem address_inj (j : Fin (r+1)) : Function.Injective (address j) := by
  intro l t eq
  change 1+4*(straight _ (pos j l)).val=1+4*(straight _ (pos j t)).val at eq
  have moved : straight _ (pos j l)=straight _ (pos j t):=Fin.ext (by omega)
  have place:=(straight _).injective moved
  have arithmetic:=congrArg Fin.val place
  change 3*j.val+l.val=3*j.val+t.val at arithmetic;exact Fin.ext (by omega)

def permutations : List (Order 3) := [1,Equiv.swap 0 1,Equiv.swap 0 2,Equiv.swap 1 2,rot 3,(rot 3).symm]
private theorem all_perms (p : Order 3) : p∈permutations := by
  have all:=Finset.eq_univ_of_card permutations.toFinset (by
    rw [List.toFinset_card_of_nodup (by decide +kernel),Fintype.card_perm,Fintype.card_fin];decide)
  exact List.mem_toFinset.mp (all ▸ Finset.mem_univ p)

def fits (rows : Array (CNF.Clause ℕ)) (j : Fin (r+1)) (p : Order 3) : Bool :=
  (List.finRange 3).all fun l=>readPort rows j l == some (address j (p l))

private theorem fits_source (ps : Program r) (j : Fin (r+1)) (p : Order 3) :
    fits (source ps).toArray j p=true ↔ p=ps j := by
  simp only [fits,List.all_eq_true,List.mem_finRange,true_implies,beq_iff_eq,read_source,Option.some.injEq]
  constructor
  · intro h;apply Equiv.ext;intro l;exact ((address_inj j) (h l)).symm
  · rintro rfl;intro l;rfl

def pick (rows : Array (CNF.Clause ℕ)) (j : Fin (r+1)) : Order 3 :=
  (permutations.find? (fits rows j)).getD 1

theorem pick_source (ps : Program r) (j : Fin (r+1)) : pick (source ps).toArray j=ps j := by
  unfold pick;cases h:permutations.find? (fits (source ps).toArray j) with
  | none=>exact False.elim (List.find?_eq_none.mp h _ (all_perms _) ((fits_source ..).mpr rfl))
  | some p=>exact (fits_source ..).mp (List.find?_some h)

structure Candidate where
  parameter : ℕ
  table : Vector (Order 3) (parameter+1)

def Candidate.bytes (z : Candidate) := Blocks.file z.table.get

def proposal (F : Rows) : Option Candidate :=
  let rows:=F.toArray
  match rows.size/36 with
  | 0=>none
  | r+1=>some ⟨r,Vector.ofFn (fun j : Fin (r+1)=>pick rows j)⟩

def packed (ps : Program r) : Candidate := ⟨r,Vector.ofFn ps⟩

@[simp] theorem packed_bytes (ps : Program r) : (packed ps).bytes=Blocks.file ps := by
  change Blocks.file (Vector.ofFn ps).get=_;congr;funext j;simp [Vector.get]

@[simp] theorem proposal_source (ps : Program r) : proposal (source ps)=some (packed ps) := by
  simp [proposal,source_length,packed,pick_source]

def validate (x : Word) (F : Rows) : Option Candidate := (proposal F).filter (fun z=>z.bytes==x)

def recognize (x : Word) := (HistoryCNF.parse x).bind (validate x)

theorem complete (ps : Program r) : recognize (Blocks.file ps)=some (packed ps) := by
  have p : HistoryCNF.parse (Blocks.file ps)=some (source ps):=HistoryCNF.parse_serialize _
  simp [recognize,p,validate]

theorem sound (x : Word) (z : Candidate) (hit : recognize x=some z) : z.bytes=x := by
  rw [recognize,Option.bind_eq_some_iff] at hit;obtain ⟨F,_,hit⟩:=hit
  cases hp:proposal F with
  | none=>simp [validate,hp] at hit
  | some c=>simp [validate,hp] at hit;exact hit.2

theorem recognized (x : Word) : (recognize x).isSome=true ↔ ∃(r : ℕ) (ps : Program r),x=Blocks.file ps := by
  constructor
  · intro h;obtain ⟨z,hz⟩:=Option.isSome_iff_exists.mp h;exact ⟨_,z.table.get,(sound x z hz).symm⟩
  · rintro ⟨r,ps,rfl⟩;simp [complete]

/-- `none` reports an input outside the canonical family, `some false`
certifies ordinary unsatisfiability, and `some true` certifies satisfiability. -/
def read (x : Word) : Option Bool := (recognize x).map fun _=>decide (Five.trace (Scan.coefficient x)≠0)

theorem verdict (x : Word) (b : Bool) (out : read x=some b) : b=true ↔ HistoryCNF.BinarySAT x := by
  cases h:recognize x with
  | none=>simp [read,h] at out
  | some z=>
    have v : decide (Five.trace (Scan.coefficient x)≠0)=b:=Option.some.inj (by simpa [read,h] using out)
    rw [←v,decide_eq_true_eq,←sound x z h];exact Blocks.trace_iff _

end PhysicalPnp.WiringCurve.Discovery
