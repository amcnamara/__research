import PhysicalPnp.TourSwitchSATMaskScan
import PhysicalPnp.TourSwitchSATSuccessor
import PhysicalPnp.VerifierMaskHornEmit
import PhysicalPnp.ClauseLocalBlocksPack

/-! A supplied dense successor array is followed once to materialize the
vertex order. The emitter reads the actual SAT word, packs its numeric
names and fills its private sign slots. Work counts list steps, array
operations, and arithmetic on decoded names (including division/remainder
for the position/vertex pair). It does not charge an ordinary tape clock. -/
namespace PhysicalPnp.TourSwitchSAT

open ClauseEnergyPolynomial (Meter)
open SpectralRawFormula (Packed)
abbrev Table (n : ℕ) := Vector (Fin n) n
def Stores (T : Table n) (p : Equiv.Perm (Fin n)) := ∀i,T.get i=p i

def walk (T : Table n) : ℕ → Fin n → Meter (List (Fin n))
  | 0,_ => ⟨[],1⟩
  | k+1,i =>
    let rest := walk T k (T.get i)
    ⟨i::rest.value,3+rest.work⟩

theorem walk_shape (T : Table n) (k : ℕ) (i : Fin n) :
    (walk T k i).value.length=k ∧ (walk T k i).work=3*k+1 := by
  induction k generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => simp [walk,(ih _).1,(ih _).2]; omega

theorem walk_value (T : Table n) (p : Equiv.Perm (Fin n)) (stored : Stores T p) (k : ℕ) (i : Fin n) :
    (walk T k i).value=List.ofFn (fun j : Fin k => follow p i j.val) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [walk,List.ofFn_succ]
    change i::(walk T k (T.get i)).value=i::List.ofFn _
    rw [ih,stored i,List.cons.injEq]
    refine ⟨rfl,?_⟩
    apply congrArg List.ofFn
    funext j
    simp only [follow_pow,Fin.val_succ,pow_succ,Equiv.Perm.mul_apply]

def makeOrder (T : Table n) (r : Fin n) : Meter (Table n) :=
  let w := walk T n r
  ⟨⟨w.value.toArray,by simp [w,(walk_shape T n r).1]⟩,w.work+n+2⟩

theorem makeOrder_stores (T : Table n) (p : Equiv.Perm (Fin n)) (r : Fin n) (stored : Stores T p)
    (tour : p.IsCycleOn Set.univ) : Stores (makeOrder T r).value (order p r tour) := by
  intro i
  have valid : i.val<(walk T n r).value.toArray.size := by simp [(walk_shape T n r).1]
  change ((walk T n r).value.toArray)[i.val]'valid = follow p r i.val
  simp [walk_value T p stored]

theorem makeOrder_work (T : Table n) (r : Fin n) : (makeOrder T r).work=4*n+3 := by
  change (walk T n r).work+n+2=_
  rw [(walk_shape ..).2]
  omega

def label (T : Table n) (j : ℕ) : Bool :=
  if h : j<n*n then
    let tv := finProdFinEquiv.symm (⟨j,h⟩ : Fin (n*n))
    T.get tv.1 == tv.2
  else false

theorem label_eq (T : Table n) (o : Equiv.Perm (Fin n)) (stored : Stores T o) :
    label T=named o := by
  funext j
  have lookup (i) : T.get i=o i := stored i
  by_cases h : j<n*n <;> simp [label,named,marks,h,lookup,beq_eq_decide]

/-- Make this array in packed-name order by one pass over the stored list. -/
def assign (T : Table n) (p : Packed) : Vector Bool p.names.length :=
  ⟨(p.names.map (label T)).toArray,by simp⟩

theorem assign_get (T : Table n) (p : Packed) (i : Fin p.names.length) :
    (assign T p).get i=label T (p.names.get i) := by
  change (p.names.map (label T)).toArray[i.val] = _
  simp [List.get_eq_getElem]

def emitRaw (x : Word) (T : Table n) : Meter Word :=
  let src := ClauseLocalBlocks.parsePacked x
  match src.value with
  | none => ⟨[],src.work+1⟩
  | some p =>
    let bits := emitMask x p (assign T p)
    ⟨bits.value,src.work+12*p.names.length+bits.work+4⟩

theorem emitRaw_value (x : Word) (T : Table n) (F : Std.Sat.CNF ℕ) (parsed : HistoryCNF.parse x=some F) :
    (emitRaw x T).value=VerifierMaskRigidity.fullMask x (label T) := by
  let p := SpectralRawFormula.pack F
  have src : SpectralRawFormula.parse x=some p := by simp [SpectralRawFormula.parse,parsed,p]
  simp only [emitRaw,ClauseLocalBlocks.parsePacked_value,src,emitMask_value,VerifierMaskHornEmit.emit_eq x p _ src]
  apply (VerifierMaskRigidity.fullMask_eq_iff x F parsed _ _).mpr
  intro i mem
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp (show i∈p.names from mem)
  rw [←hj]
  have agrees := congrFun (SpectralRawFormula.restrict_extend F (assign T p).get) j
  exact agrees.trans (assign_get ..)

theorem emitRaw_work (x : Word) (T : Table n) :
    (emitRaw x T).work≤35*(x.length+1)^3+23*x.length+8 := by
  have parse := ClauseLocalBlocks.parsePacked_work x
  cases src : SpectralRawFormula.parse x with
  | none => simp only [emitRaw,ClauseLocalBlocks.parsePacked_value,src]; omega
  | some p =>
    have names := (SpectralRawFormula.parameter_bounds x p src).1
    have write := VerifierMaskHornEmit.emit_work x p (assign T p) src
    simp only [emitRaw,ClauseLocalBlocks.parsePacked_value,src,emitMask_work]
    omega

/-- The inputs are the public SAT bytes, the public successor table and its root. -/
def write (x : Word) (T : Table n) (r : Fin n) : Meter Word :=
  let layout := makeOrder T r
  let output := emitRaw x layout.value
  ⟨output.value,layout.work+output.work+1⟩

theorem write_mask (A : Board n) (T : Table n) (p : Equiv.Perm (Fin n)) (r : Fin n) (stored : Stores T p)
    (tour : p.IsCycleOn Set.univ) : (write (file A) T r).value=mask A (order p r tour) := by
  change (emitRaw _ _).value=_
  rw [emitRaw_value (file A) _ _ (HistoryCNF.parse_serialize (formula A)),label_eq _ _ (makeOrder_stores T p r stored tour)]
  rfl

theorem write_accepts (A : Board n) (T : Table n) (p : Equiv.Perm (Fin n)) (r : Fin n) (stored : Stores T p)
    (tour : p.IsCycleOn Set.univ) (valid : ∀i,A i (p i)=true) :
    BinarySATVerifier.accepts (file A) (write (file A) T r).value=true := by
  rw [write_mask A T p r stored tour]
  exact successor_mask A p r tour valid

theorem write_work (x : Word) (T : Table n) (r : Fin n) :
    (write x T r).work≤35*(x.length+1)^3+23*x.length+4*n+12 := by
  have work := emitRaw_work x (makeOrder T r).value
  change (makeOrder T r).work+(emitRaw x _).work+1≤_
  rw [makeOrder_work]
  omega

end PhysicalPnp.TourSwitchSAT
