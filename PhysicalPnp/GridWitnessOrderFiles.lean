import PhysicalPnp.GridWitnessOrderRank
import PhysicalPnp.VerifierMaskRigidityUnion
import Mathlib.Logic.Equiv.Fin.Basic

/-! One ordinary negative binary clause per grid edge. A supplied grid
assignment determines a literal-occurrence mask in the original file
spelling. The native mask verifier accepts this mask exactly on independent
sets. The zero assignment supplies a known mask for every grid size. -/
namespace PhysicalPnp.GridWitnessOrder
open Std.Sat

def horizontal (k : ℕ) : List (Site (k+1) × Site (k+1)) :=
  (List.finRange (k+1)).flatMap (fun r=>(List.finRange k).map (fun c=>((r,c.castSucc),(r,c.succ))))

def flipEdge (e : Site k × Site k) : Site k × Site k := (e.1.swap,e.2.swap)

def edges : (k : ℕ)→List (Site k × Site k)
  | 0=>[]
  | k+1=>let h:=horizontal k; h++h.map flipEdge

theorem horizontal_mem (p q : Site (k+1)) : (p,q)∈horizontal k ↔ p.1=q.1 ∧ p.2.val+1=q.2.val := by
  simp only [horizontal,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map]
  constructor
  · rintro ⟨r,c,h⟩
    cases h
    exact ⟨rfl,rfl⟩
  · rintro ⟨row,col⟩
    let c : Fin k:=⟨p.2.val,by have := q.2.isLt; omega⟩
    exact ⟨p.1,c,Prod.ext (Prod.ext rfl (Fin.ext rfl)) (Prod.ext row (Fin.ext col))⟩

private theorem flipped {es : List (Site k × Site k)} (p q : Site k) :
    (p,q)∈es.map flipEdge ↔ (p.swap,q.swap)∈es := by
  constructor
  · rintro h
    obtain ⟨⟨x,y⟩,hxy,eq⟩:=List.mem_map.mp h
    cases eq
    simpa [flipEdge] using hxy
  · intro h
    exact List.mem_map.mpr ⟨_,h,by simp [flipEdge]⟩

theorem adjacent_iff (p q : Site k) : Adj p q ↔ (p,q)∈edges k ∨ (q,p)∈edges k := by
  cases k with
  | zero=>exact Fin.elim0 p.1
  | succ k=>
    simp only [edges,List.mem_append,flipped,horizontal_mem,Prod.fst_swap,Prod.snd_swap,Adj,Next]
    constructor
    · rintro (⟨h,h'|h'⟩|⟨h,h'|h'⟩)
      · exact Or.inl (Or.inl ⟨h,h'⟩)
      · exact Or.inr (Or.inl ⟨h.symm,h'⟩)
      · exact Or.inl (Or.inr ⟨h,h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm,h'⟩)
    · rintro ((⟨h,h'⟩|⟨h,h'⟩)|(⟨h,h'⟩|⟨h,h'⟩))
      · exact Or.inl ⟨h,Or.inl h'⟩
      · exact Or.inr ⟨h,Or.inl h'⟩
      · exact Or.inl ⟨h.symm,Or.inr h'⟩
      · exact Or.inr ⟨h.symm,Or.inr h'⟩

theorem edge_count (k : ℕ) : (edges k).length=2*k*(k-1) := by
  cases k with
  | zero=>rfl
  | succ k=>
    simp [edges,horizontal,List.length_flatMap,List.map_map,Function.comp_def,List.sum_replicate]
    ring

def number (k : ℕ) : Site k ≃ Fin (k*k) := finProdFinEquiv

def row (e : Site k × Site k) : CNF.Clause (Fin (k*k)) :=
  [(number k e.1,false),(number k e.2,false)]

def formula (k : ℕ) : CNF (Fin (k*k)) := (edges k).map row

theorem eval_iff (k : ℕ) (a : Fin (k*k)→Bool) : (formula k).eval a=true ↔
    Independent (fun p=>a (number k p)) := by
  have test (e : Site k × Site k) : (row e).eval a=true ↔
      ¬(a (number k e.1)=true ∧ a (number k e.2)=true) := by
    cases h:a (number k e.1) <;> cases h':a (number k e.2) <;> simp [row,CNF.Clause.eval,h,h']
  simp only [formula,CNF.eval,List.all_eq_true,List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,test]
  constructor
  · intro check p q near
    rcases (adjacent_iff p q).mp near with direct|back
    · exact check _ direct
    · exact fun both=>check _ back both.symm
  · intro ind e he
    exact ind e.1 e.2 ((adjacent_iff ..).2 (Or.inl he))

@[simp] theorem clause_count (k : ℕ) : (formula k).length=2*k*(k-1) := by simp [formula,edge_count]

theorem proper (c : CNF.Clause (Fin (k*k))) (mem : c∈formula k) :
    c.length=2 ∧ (c.map Prod.fst).Nodup ∧ ∀l∈c,l.2=false := by
  obtain ⟨⟨p,q⟩,he,rfl⟩:=List.mem_map.mp mem
  have adj := (adjacent_iff p q).mpr (Or.inl he)
  have ne : p≠q := fun e=>adj_irrefl q (e ▸ adj)
  simp [row,ne]

theorem record_count (k : ℕ) : LocalCNF.records (formula k)=6*k*(k-1) := by
  simp [LocalCNF.records,formula,List.map_map,Function.comp_def,row,List.sum_replicate,edge_count]
  ring

def file (k : ℕ) := HistoryCNF.serialize (formula k)

theorem file_length (k : ℕ) :
    (file k).length≤1+(2*(k*k).size+3)*(6*k*(k-1)) := by
  simpa only [file,record_count] using HistoryCNF.serialize_length (formula k)

/-- The full mask marks exactly the true literal occurrences under a
supplied assignment. Its converse follows from coverage of every clause. -/
theorem fullMask_iff (w : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse w=some F) (a : ℕ→Bool) :
    BinarySATVerifier.accepts w (VerifierMaskRigidity.fullMask w a)=true ↔ F.eval a=true := by
  refine ⟨?_,VerifierMaskRigidity.fullMask_accepts _ _ parsed a⟩
  obtain ⟨R,rfl,rfl⟩:=(BinarySATRaw.parse_iff _ _).mp parsed
  intro accepted
  rw [VerifierMaskRigidity.fullMask_code,VerifierMaskRigidity.accepts_iff_fixed] at accepted
  obtain ⟨b,_,mem⟩:=accepted
  obtain ⟨f,good,eq⟩:=(VerifierMaskRigidity.mem_fixed ..).mp mem
  obtain rfl:=VerifierMaskRigidity.mask_injective R eq
  exact VerifierMaskRigidity.supported_model _ a (VerifierMaskRigidity.full R a) ⟨good.1,fun _ _ h=>h⟩

def valuation (a : Site k→Bool) (i : ℕ) : Bool :=
  if h:i<k*k then a ((number k).symm ⟨i,h⟩) else false

def nativeMask (a : Site k→Bool) := VerifierMaskRigidity.fullMask (file k) (valuation a)

theorem native_iff (a : Site k→Bool) : BinarySATVerifier.accepts (file k) (nativeMask a)=true ↔ Independent a := by
  rw [nativeMask,fullMask_iff (file k) _ (HistoryCNF.parse_serialize _) _,CNF.eval_relabel,eval_iff]
  simp [Function.comp_def,valuation]

@[simp] theorem independent_zero (k : ℕ) : Independent (k:=k) (fun _=>false) := by simp [Independent]

theorem file_yes (k : ℕ) : HistoryCNF.BinarySAT (file k) := by
  apply (HistoryCNF.serialize_sat_iff _).mpr
  exact ⟨fun _=>false,(eval_iff ..).mpr (independent_zero k)⟩

theorem native_witness (k : ℕ) : BinarySATVerifier.accepts (file k) (nativeMask (k:=k) (fun _=>false))=true :=
  (native_iff _).mpr (independent_zero k)

def nativeMatrix (s : Finset (Site k)) : Matrix (Left s) (Right s) (ZMod 2) :=
  fun x y=>if BinarySATVerifier.accepts (file k) (nativeMask (join s x y)) then 1 else 0

theorem native_matrix (s : Finset (Site k)) : nativeMatrix s=cutMatrix s := by
  ext x y
  simp only [nativeMatrix,cutMatrix,native_iff]

theorem native_every_order (order : Fin (k*k) ≃ Site k) :
    2^(k/4)≤(nativeMatrix (midpoint order)).rank := native_matrix _ ▸ every_order order

end PhysicalPnp.GridWitnessOrder
