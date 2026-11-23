import PhysicalPnp.WarmGaugeCyclesSigns

/-! Reconstruct the complete four-cable-per-pair signed patch Hamiltonian from
signs of individual quadratic and cubic warm expansion coefficients. The
reference patch has index zero whenever the layout contains a patch.
Acquisition of the isolated coefficient signs is an input assumption. -/
namespace PhysicalPnp.WarmGaugeReconstruction

open IsingPatchNetwork (Cable Increasing)
open WarmGaugeCycles (spinSign incidence touches flux coefficient)
open IsingPatchLayout (State Bond ends)
open IsingSignedPatch (physicalEnergy bondCost negative edgeCost)
open IsingSpatialWitness (label)
set_option synthInstance.maxSize 2048

private abbrev lo (e : Cable N) := e.1.val.1
private abbrev hi (e : Cable N) := e.1.val.2
private def origin (v : Fin N) : Fin N := ⟨0,lt_of_le_of_lt (Nat.zero_le _) v.isLt⟩

def star (v : Fin N) (positive : 0<v.val) : Cable N := (⟨(origin v,v),positive⟩,0)

private theorem high_pos (e : Cable N) : 0<(hi e).val :=
  lt_of_le_of_lt (Nat.zero_le _) e.1.property

def onStar (e : Cable N) := (lo e).val=0 ∧ e.2=0

instance (e : Cable N) : Decidable (onStar e) := inferInstanceAs (Decidable (_ ∧ _))

abbrev Query (N : ℕ) := {e : Cable N // ¬onStar e}

/-- The star fixes the orientation of each patch. -/
def frame (neg : Cable N→Bool) (v : Fin N) :=
  if h : 0<v.val then neg (star v h) else false

private def twist (q l r : Bool) := q ^^ l ^^ r

def switch (g : Fin N→Bool) (neg : Cable N→Bool) (e : Cable N) :=
  twist (neg e) (g (lo e)) (g (hi e))

/-- The fundamental cycle of a non-tree cable. -/
def cycle (q : Query N) : Finset (Cable N) :=
  if pos : 0<(lo q.1).val then {q.1,star (lo q.1) pos,star (hi q.1) (high_pos _)}
  else {q.1,star (hi q.1) (high_pos _)}

def reports (neg : Cable N→Bool) (q : Query N) := decide (coefficient neg (cycle q)<0)

/-- Input is one isolated coefficient sign per non-tree cable. Each output cable
uses either the fixed zero star sign or one specified input bit. -/
def decode (bits : Query N→Bool) (e : Cable N) :=
  if h : onStar e then false else bits ⟨e,h⟩

/-- Sort the finite encodings of the non-tree cables for use in a plain bit list. -/
def index (N : ℕ) : Query N ≃ Fin (Fintype.card (Query N)) := Encodable.fintypeEquivFin

def record (bits : Query N→Bool) : List Bool := List.ofFn (fun i=>bits ((index N).symm i))

def decodeWord (N : ℕ) (word : List Bool) : Option (Cable N→Bool) :=
  if h : word.length=Fintype.card (Query N) then
    some (decode (fun q=>word[(index N q).val]'(by rw [h]; exact (index N q).isLt)))
  else none

theorem record_length (bits : Query N→Bool) : (record bits).length=Fintype.card (Query N) :=
  List.length_ofFn

theorem decode_record (bits : Query N→Bool) : decodeWord N (record bits)=some (decode bits) := by
  simp [decodeWord,record]

private theorem star_pair (e : Cable N) (h : (lo e).val=0) :
    star (hi e) (high_pos e)=(e.1,0) := by
  exact congrArg (fun p : Increasing N=>(p,(0:Fin 4))) (Subtype.ext (Prod.ext (Fin.ext h.symm) rfl))

private theorem to_star_ne (q : Query N) (v : Fin N) (h : 0<v.val) : q.val≠star v h :=
  fun eq=>q.property (eq ▸ ⟨rfl,rfl⟩)

private theorem two_stars_ne (e : Cable N) (h : 0<(lo e).val) :
    star (lo e) h≠star (hi e) (high_pos _) :=
  fun eq=>e.1.property.ne (congrArg (fun c : Cable N=>hi c) eq)

theorem cycle_size (q : Query N) : (cycle q).card=if (lo q.1).val=0 then 2 else 3 := by
  by_cases h : 0<(lo q.1).val
  · have ne := two_stars_ne q.1 h
    simp [cycle,h,h.ne',to_star_ne,ne]
  · have zero : (lo q.1).val=0 := by omega
    simp [cycle,h,zero,to_star_ne]

private theorem triangle_even (q : Query N) (low : 0<(lo q.1).val) (i : Fin N) :
    Even (incidence i {q.1,star (lo q.1) low,star (hi q.1) (high_pos _)}) := by
  let a := star (lo q.1) low
  let b := star (hi q.1) (high_pos _)
  let o := origin (lo q.1)
  have oa : o≠lo q.1 := fun eq=>low.ne' (congrArg Fin.val eq.symm)
  have ob : o≠hi q.1 := fun eq=>(high_pos q.1).ne' (congrArg Fin.val eq.symm)
  have ab : lo q.1≠hi q.1 := q.1.1.property.ne
  have da : q.val≠a := to_star_ne q _ low
  have db : q.val≠b := to_star_ne q _ (high_pos q.val)
  have ds : a≠b := two_stars_ne q.val low
  have ta : touches i a ↔ o=i ∨ lo q.1=i := Iff.rfl
  have tb : touches i b ↔ o=i ∨ hi q.1=i := Iff.rfl
  have te : touches i q.val ↔ lo q.1=i ∨ hi q.1=i := Iff.rfl
  change Even (incidence i {q.val,a,b})
  by_cases h : o=i <;> by_cases l : lo q.1=i <;> by_cases r : hi q.1=i <;>
    simp_all [incidence,Finset.filter_insert,Finset.filter_singleton]

theorem cycle_even (q : Query N) (i : Fin N) : Even (incidence i (cycle q)) := by
  by_cases h : 0<(lo q.1).val
  · simpa only [cycle,dif_pos h] using triangle_even q h i
  · have z : (lo q.1).val=0 := by omega
    have color : q.val.2≠0 := fun c=>q.property ⟨z,c⟩
    rw [cycle,dif_neg h,star_pair _ z]
    exact WarmGaugeCycles.parallel_even q.val.1 q.val.2 0 color i

private theorem spin_xor (u v : Bool) : spinSign (u ^^ v)=spinSign u*spinSign v := by
  cases u <;> cases v <;> norm_num [spinSign]

private theorem cycle_flux (neg : Cable N→Bool) (q : Query N) :
    flux neg (cycle q)=spinSign (switch (frame neg) neg q.val) := by
  by_cases low : 0<(lo q.1).val
  · simp [flux,cycle,low,to_star_ne,two_stars_ne,frame,switch,twist,spin_xor,high_pos]
  · simp [flux,cycle,low,to_star_ne,frame,switch,twist,spin_xor,high_pos,show spinSign false=1 by rfl]

theorem reported_switch (neg : Cable N→Bool) (q : Query N) :
    reports neg q=switch (frame neg) neg q.val := by
  have pos := WarmGaugeCycles.positive_even (cycle q) (cycle_even q)
  simp only [reports,WarmGaugeCycles.signed_coefficient neg,cycle_flux]
  cases h : switch (frame neg) neg q.val <;> simp [spinSign,pos,pos.le]

theorem decode_reports (neg : Cable N→Bool) : decode (reports neg)=switch (frame neg) neg := by
  funext e
  by_cases h : onStar e
  · have z := h.1
    have c := h.2
    have s : star (hi e) (high_pos e)=e := by rw [star_pair e z,←c]
    simp [decode,h,switch,twist,frame,z,high_pos,s]
  · simpa only [decode,dif_neg h] using reported_switch neg ⟨e,h⟩

theorem reports_decode (bits : Query N→Bool) : reports (decode bits)=bits := by
  funext q
  rw [reported_switch]
  have trivial (v : Fin N) : frame (decode bits) v=false := by
    unfold frame
    split
    · rename_i h
      exact dif_pos (show onStar (star v h) from ⟨rfl,rfl⟩)
    · rfl
  simp [switch,twist,trivial,decode,q.property]

/-- Flip every physical spin by the frame of its patch. Interior wire spins
carry the frame of the patch owning the wire's starting terminal. -/
def physicalFlip (g : Fin N→Bool) : State N ≃ State N where
  toFun x v := g (label v) ^^ x v
  invFun x v := g (label v) ^^ x v
  left_inv x := by funext v; simp
  right_inv x := by funext v; simp

private theorem placed_sign (g : Fin N→Bool) (neg : Cable N→Bool) (b : Bond N) :
    negative (switch g neg) b =
      twist (negative neg b) (g (label (ends b).1)) (g (label (ends b).2)) := by
  rcases b with ⟨i,r,c⟩|⟨i,c,r⟩|⟨e,j⟩
  · change false=twist false (g i) (g i)
    simp [twist]
  · change false=twist false (g i) (g i)
    simp [twist]
  · let f (q : Bool) (i k : Fin N) := (twist q (g i) (g k)).toNat
    have twisted := IsingSignedPatch.last_bond neg f (fun i=>by simp [f,twist]) e j
    have placed := IsingSignedPatch.last_bond (switch g neg) (fun q _ _=>q.toNat) (fun _=>rfl) e j
    have injective : ∀ u v : Bool,u.toNat=v.toNat → u=v := by decide
    exact injective _ _ (placed.trans twisted.symm)

theorem bond_switch (g : Fin N→Bool) (neg : Cable N→Bool) (x : State N) (b : Bond N) :
    bondCost (switch g neg) (physicalFlip g x) b=bondCost neg x b := by
  have cancel : ∀q l r u v : Bool,edgeCost (twist q l r) (l ^^ u) (r ^^ v)=edgeCost q u v := by decide
  unfold bondCost
  rw [placed_sign]
  exact cancel _ _ _ _ _

theorem physical_switch (g : Fin N→Bool) (neg : Cable N→Bool) (x : State N) :
    physicalEnergy (switch g neg) (physicalFlip g x)=physicalEnergy neg x :=
  Finset.sum_congr rfl (fun b _=>bond_switch g neg x b)

theorem reconstructed (neg : Cable N→Bool) (x : State N) :
    physicalEnergy (decode (reports neg)) (physicalFlip (frame neg) x)=physicalEnergy neg x := by
  rw [decode_reports,physical_switch]

private theorem frame_switch (g : Fin N→Bool) (neg : Cable N→Bool) (v : Fin N) :
    frame (switch g neg) v=twist (frame neg v) (g (origin v)) (g v) := by
  by_cases pos : 0<v.val
  · simp [frame,pos,switch,star]
  · have root : origin v=v := Fin.ext (show 0=v.val by omega)
    simp [frame,pos,root,twist]

theorem reports_switch (g : Fin N→Bool) (neg : Cable N→Bool) : reports (switch g neg)=reports neg := by
  funext q
  rw [reported_switch,reported_switch]
  simp only [switch,frame_switch]
  have cancel : ∀p a b o l r : Bool,
      twist (twist p l r) (twist a o l) (twist b o r)=twist p a b := by decide
  exact cancel _ _ _ _ _ _

theorem reports_eq_iff (a b : Cable N→Bool) : reports a=reports b ↔ ∃g,switch g a=b := by
  constructor
  · intro same
    have normal := congrArg decode same
    rw [decode_reports,decode_reports] at normal
    refine ⟨fun i=>frame a i ^^ frame b i,funext (fun e=>?_)⟩
    have solve : ∀p s l r u v : Bool,twist p l r=twist s u v → twist p (l ^^ u) (r ^^ v)=s := by decide
    exact solve _ _ _ _ _ _ (congrFun normal e)
  · rintro ⟨g,rfl⟩
    exact (reports_switch g a).symm

theorem query_bound (N : ℕ) : Fintype.card (Query N)≤4*N^2 :=
  (Fintype.card_subtype_le _).trans (WarmCableScale.count N)

private theorem same_star {u v : Fin N} (su : 0<u.val) (sv : 0<v.val) (eq : u=v) :
    star u su=star v sv := by subst v; rfl

private def starIndex (n : ℕ) : {e : Cable (n+1) // onStar e} ≃ Fin n where
  toFun e := ⟨(hi e.val).val-1,by have := (hi e.val).isLt; have := high_pos e.val; omega⟩
  invFun i := ⟨star i.succ (Nat.zero_lt_succ _),⟨rfl,rfl⟩⟩
  left_inv e := by
    apply Subtype.ext
    have back : star (hi e.val) (high_pos e.val)=e.val := by rw [star_pair _ e.property.1,←e.property.2]
    refine Eq.trans (same_star _ _ ?_) back
    apply Fin.ext
    change (hi e.val).val-1+1=(hi e.val).val
    have := high_pos e.val
    omega
  right_inv _ := rfl

theorem query_count_zero : Fintype.card (Query 0)=0 := Nat.eq_zero_of_le_zero (query_bound 0)

/-- With n+1 patches the star has n cables and exactly n(2n+1) independent
coefficient signs remain. Every bit pattern is realized by reports_decode. -/
theorem query_count_succ (n : ℕ) : Fintype.card (Query (n+1))=n*(2*n+1) := by
  have starCard := Fintype.card_congr (starIndex n)
  simp only [Fintype.card_fin] at starCard
  rw [show Fintype.card (Query (n+1))=_ from Fintype.card_subtype_compl (@onStar (n+1)),starCard,
    IsingPatchNetwork.cable_count,Finset.offDiag_card,Finset.card_univ,Fintype.card_fin,
    show (n+1)*(n+1)=n^2+2*n+1 by ring,show n*(2*n+1)=2*n^2+n by ring]
  omega

end PhysicalPnp.WarmGaugeReconstruction
