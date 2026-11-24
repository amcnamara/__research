import PhysicalPnp.FixedSearchFingerprint

/-! Local preparation for the one-way comparison. The two participants can
read their payload bits at explicit positions in the raw file. A classical
Horner program supplies the field constants for a sequence of controlled
modular translations. The transmitted register excludes this local table. -/
namespace PhysicalPnp.FixedSearchFingerprint

open FixedSearch.Crossing.Files (Payload file name lanes)
open FixedSearch.Crossing.Parallel (block width)

private theorem lane (w tail : Word) (i : ℕ) (hi : i<w.length) :
    (lanes w++tail)[2*i+1]?=w[i]? := by
  induction w generalizing i with
  | nil => simp at hi
  | cons b w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (true::b::(lanes w++tail))[2*(i+1)+1]?=w[i]?
      rw [show 2*(i+1)+1=(2*i+1)+1+1 by omega]
      exact ih i (by simp at hi; omega)

private theorem block_at (a : Payload n) (s : Bool) (i : Fin n) :
    (block s a)[4+2*i.val]?=some (a i) := by
  have valid : i.val<(name a).length := by simp [name]; omega
  have cell := lane (name a) [false,false] i.val valid
  have first : i.val<(List.ofFn a).length := by simp
  have known : (name a)[i.val]?=some (a i) := by
    simp [name,List.getElem?_append_left first,List.getElem?_ofFn,i.isLt]
  rw [show 4+2*i.val=2*i.val+1+1+1+1 by omega]
  exact cell.trans known

def localName (n start : ℕ) (u : Word) : Payload n := fun i=>(u[start+(4+2*i.val)]?).getD false

/-- Both inputs come from actual named payload bits on the two sides. -/
theorem raw_names (a b : Payload n) : localName n 0 (file a b)=a ∧ localName n (width n) (file a b)=b := by
  have paired (i : Fin n) := FixedSearch.Crossing.Parallel.paired_at a b (4+2*i.val) (by unfold width; omega)
  constructor
  · funext i
    simp only [localName,Nat.zero_add,(paired i).1,block_at,Option.getD_some]
  · funext i
    simp only [localName,(paired i).2,block_at,Option.getD_some]

/-- Each coefficient contributes one field multiplication and one addition.
The counter records the number of such pairs, apart from field representation costs. -/
def horner (z : ZMod q) : Word → ZMod q × ℕ
  | [] => (0,0)
  | b::w => let (v,k) := horner z w; ((if b then 1 else 0)+z*v,k+1)

@[simp] theorem horner_work (z : ZMod q) (w : Word) : (horner z w).2=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [horner] using congrArg Nat.succ ih

theorem horner_correct (z : ZMod q) (a : Payload n) : (horner z (List.ofFn a)).1=evaluations q a z := by
  induction n with
  | zero => simp [horner,evaluations,PinHashSearch.hash]
  | succ n ih =>
    rw [List.ofFn_succ]
    change (if a 0 then 1 else 0)+z*(horner z (List.ofFn (fun i=>a i.succ))).1=_
    rw [ih]
    simp only [evaluations,PinHashSearch.hash,Fin.sum_univ_succ (n:=n),Fin.val_zero,pow_zero,
      Fin.val_succ,pow_succ,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : a i.succ=true <;> simp [h,mul_comm]

/-- All q field constants can be prepared locally with q*n field-operation
pairs. The table is independent of the receiver's name. -/
theorem table_work (q : ℕ) [NeZero q] (a : Payload n) : (∑z : ZMod q,(horner z (List.ofFn a)).2)=q*n := by
  simp [ZMod.card]

variable {q : ℕ} [NeZero q]

/-- A gate adds a public constant iff the first register equals the selected field element. -/
def addAt (j c : ZMod q) := shift (fun z=>if z=j then c else 0)

def loadGates (f : ZMod q→ZMod q) : List (ZMod q) → Index q ≃ Index q
  | [] => Equiv.refl _
  | j::js => (addAt j (f j)).trans (loadGates f js)

omit [NeZero q] in
private theorem load_at (f : ZMod q→ZMod q) (js : List (ZMod q)) (nodup : js.Nodup) (z v : ZMod q) :
    loadGates f js (z,v)=(z,v+(if z∈js then f z else 0)) := by
  induction js generalizing v with
  | nil => simp [loadGates]
  | cons j js ih =>
    obtain ⟨fresh,good⟩ := List.nodup_cons.mp nodup
    change loadGates f js (z,v+(if z=j then f j else 0))=_
    rw [ih good]
    by_cases eq : z=j
    · subst z; simp [fresh]
    · simp [eq]

def alphabet (q : ℕ) [NeZero q] := List.ofFn (fun i : Fin q=>(i.val:ZMod q))

private theorem alphabet_once (q : ℕ) [NeZero q] : (alphabet q).Nodup ∧ ∀ z : ZMod q,z∈alphabet q := by
  have inv (i : Fin q) : ((i.val:ZMod q)).val=i.val := by simp [ZMod.val_natCast,i.isLt,Nat.mod_eq_of_lt]
  constructor
  · apply List.nodup_ofFn.mpr
    intro i j eq
    exact Fin.ext ((inv i).symm.trans ((congrArg ZMod.val eq).trans (inv j)))
  · intro z
    exact List.mem_ofFn.mpr ⟨⟨z.val,z.val_lt⟩,ZMod.natCast_zmod_val z⟩

/-- Composing exactly q controlled field additions implements the complex
unitary used by the physical state preparation. -/
theorem gate_preparation (f : ZMod q→ZMod q) : (alphabet q).length=q ∧
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (loadGates f (alphabet q))=prepare f := by
  have once := alphabet_once q
  have same : loadGates f (alphabet q)=shift f := by
    apply Equiv.ext
    rintro ⟨z,v⟩
    change loadGates f (alphabet q) (z,v)=(z,v+f z)
    rw [load_at f _ once.1,if_pos (once.2 z)]
  exact ⟨List.length_ofFn,same ▸ rfl⟩

end PhysicalPnp.FixedSearchFingerprint
