import PhysicalPnp.IncidenceBagExamples
import PhysicalPnp.IncidenceBagFormula

/-! A compatible external chart can supply exactly any requested boundary
mask. It puts a tautological pair of literals in each selected open clause.
Consequently every hit pattern in the opposed family has its own continuation
test using real tree constructors and subsequently closing all clauses. -/

namespace PhysicalPnp.IncidenceBag.Examples

def taut (t : Tree 0 c) : Tree 0 (c+1) :=
  .forgetVar (.literal 0 0 false (.literal 0 0 true (.newVar (.newClause t))))

private theorem mark_first (a bit : Bool) (f : Bits c) :
    mark (consBit a f) 0 bit=consBit (a || bit) f := by
  funext i
  cases i using Fin.cases with
  | zero=>simp [mark]
  | succ j=>simp [mark,consBit,Function.update_of_ne (Fin.succ_ne_zero j)]

private theorem taut_eval (t : Tree 0 c) (a : Bits 0) (b : Bool) (w : t.Witness) :
    (taut t).evaluate a (b,w)=((t.evaluate a w).1,consBit true (t.evaluate a w).2) := by
  cases b <;> simp [taut,Tree.evaluate,mark_first]

def cap (t : Tree 0 c) (b : Bool) : Tree 0 (c+1) :=
  if b then taut t else t.newClause

theorem cap_iff (t : Tree 0 c) (b : Bool) (a : Bits 0) (f : Bits (c+1)) :
    (a,f)∈(cap t b).table ↔ ∃g,(a,g)∈t.table ∧ consBit b g=f := by
  rw [row_iff]
  constructor
  · rintro ⟨w,hw⟩
    cases b with
    | false=>
      change ((t.evaluate a w).1,consBit false (t.evaluate a w).2)=(true,f) at hw
      exact ⟨_,(row_iff ..).mpr ⟨w,Prod.ext (congrArg (fun v : Bool×Bits (c+1)=>v.1) hw) rfl⟩,congrArg Prod.snd hw⟩
    | true=>
      obtain ⟨z,w⟩:=w
      change (taut t).evaluate a (z,w)=(true,f) at hw
      rw [taut_eval] at hw
      exact ⟨_,(row_iff ..).mpr ⟨w,Prod.ext (congrArg (fun v : Bool×Bits (c+1)=>v.1) hw) rfl⟩,congrArg Prod.snd hw⟩
  · rintro ⟨g,old,rfl⟩
    obtain ⟨w,hw⟩:=(row_iff ..).mp old
    cases b with
    | false=>exact ⟨w,by change ((t.evaluate a w).1,consBit false (t.evaluate a w).2)=_; rw [hw]⟩
    | true=>exact ⟨(true,w),by change (taut t).evaluate a (true,w)=_; rw [taut_eval,hw]⟩

def external : (c : ℕ)→Bits c→Tree 0 c
  | 0,_=>.leaf
  | c+1,f=>cap (external c (tailBits f)) (f 0)

theorem external_table (c : ℕ) (f : Bits c) : (external c f).table={(nilBits,f)} := by
  induction c with
  | zero=>rw [show f=nilBits from Subsingleton.elim _ _]; rfl
  | succ c ih=>
    ext r
    obtain ⟨a,g⟩:=r
    rw [show a=nilBits from Subsingleton.elim _ _]
    change ((nilBits,g)∈(cap (external c (tailBits f)) (f 0)).table) ↔ _
    rw [cap_iff,ih]
    simp [eq_comm]

/-- Requiring all currently open clauses is the ordinary chain of forget
operations from the displayed boundary to a fully closed chart. -/
def close : (c : ℕ)→Tree 0 c→Tree 0 0
  | 0,t=>t
  | c+1,t=>close c t.forgetClause

theorem close_mem (c : ℕ) (t : Tree 0 c) :
    (nilBits,nilBits)∈(close c t).table ↔ (nilBits,allHit c)∈t.table := by
  induction c with
  | zero=>rw [show allHit 0=nilBits from Subsingleton.elim _ _]; rfl
  | succ c ih=>
    rw [close,ih,Tree.table]
    constructor
    · intro yes
      obtain ⟨⟨a,f⟩,valid,e⟩:=Finset.mem_image.mp yes
      obtain ⟨member,head⟩:=Finset.mem_filter.mp valid
      have tail : tailBits f=allHit c:=congrArg Prod.snd e
      have fixed : f=allHit (c+1) := by
        funext i
        cases i using Fin.cases with
        | zero=>exact head
        | succ j=>exact congrFun tail j
      exact (show (a,f)=(nilBits,allHit (c+1)) from Prod.ext (Subsingleton.elim _ _) fixed) ▸ member
    · intro yes
      exact Finset.mem_image.mpr ⟨(nilBits,allHit (c+1)),Finset.mem_filter.mpr ⟨yes,rfl⟩,rfl⟩

def Covered (f g : Bits c) : Prop := ∀i,f i=true ∨ g i=true

theorem merge_iff (f g : Bits c) : mergeBits f g=allHit c ↔ Covered f g :=
  ⟨fun e i=>Bool.or_eq_true_iff.mp (congrFun e i),fun h=>funext (fun i=>Bool.or_eq_true_iff.mpr (h i))⟩

/-- Test a subtree by supplying a specified set of additional hits. -/
def test (t : Tree 0 c) (g : Bits c) : Tree 0 0 := close c (t.join (external c g))

theorem tested (t : Tree 0 c) (g : Bits c) :
    verdict (test t g)=true ↔ ∃f,(nilBits,f)∈t.table ∧ Covered f g := by
  rw [verdict,decide_eq_true_eq,test,close_mem,Tree.table,external_table]
  constructor
  · intro good
    obtain ⟨⟨⟨a,f⟩,q⟩,ok,eq⟩:=Finset.mem_image.mp good
    obtain ⟨pair,_⟩:=Finset.mem_filter.mp ok
    obtain ⟨inside,right⟩:=Finset.mem_product.mp pair
    have row : q=(nilBits,g):=Finset.mem_singleton.mp right
    subst q
    refine ⟨f,?_,(merge_iff ..).mp (congrArg Prod.snd eq)⟩
    exact (show a=nilBits from Subsingleton.elim _ _) ▸ inside
  · rintro ⟨f,member,cover⟩
    exact Finset.mem_image.mpr ⟨((nilBits,f),(nilBits,g)),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨member,Finset.mem_singleton_self _⟩,rfl⟩,
      Prod.ext rfl ((merge_iff ..).mpr cover)⟩

def complement (f : Bits c) : Bits c := fun i=> !(f i)

theorem separating (k : ℕ) (x y : Bits k) :
    Covered (pattern k y) (complement (pattern k x)) ↔ x=y := by
  constructor
  · intro hits
    apply pattern_rigid
    intro i yes
    rcases hits i with success|other
    · exact success
    · simp [complement,yes] at other
  · rintro rfl i
    cases bit:pattern k x i <;> simp [complement,bit]

/-- An actual continuation responds positively to exactly one member of
the displayed 2^k-element table. -/
theorem isolates (k : ℕ) (u v : Bits k) :
    verdict (test (external (slots k) (pattern k u)) (complement (pattern k v)))=true ↔ v=u := by
  rw [tested,external_table]
  simpa using separating k v u

/-- Any deterministic message representing an individual hit row for all
these legal continuations must use at least one codeword per row. -/
theorem message_lower {Γ : Type} [Fintype Γ] (k : ℕ)
    (send : Bits k→Γ) (read : Γ→Bits k→Bool)
    (exact_ : ∀u v,read (send u) v=verdict (test (external (slots k) (pattern k u)) (complement (pattern k v)))) :
    2^k≤Fintype.card Γ := by
  have inj : Function.Injective send := by
    intro x y eq
    have yes : read (send x) x=true := (exact_ x x).trans ((isolates k x x).mpr rfl)
    rw [eq,exact_] at yes
    exact (isolates k y x).mp yes
  simpa [Bits] using Fintype.card_le_of_injective send inj

theorem accepts_iff_formula (t : Tree 0 c) (g : Bits c) :
    (∃a,(Formula.compile (test t g)).eval a=true) ↔ ∃f,(nilBits,f)∈t.table ∧ Covered f g :=
  (Formula.verdict_sat _).symm.trans (tested t g)

end PhysicalPnp.IncidenceBag.Examples
