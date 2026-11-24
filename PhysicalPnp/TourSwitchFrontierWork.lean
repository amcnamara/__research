import PhysicalPnp.TourSwitchFrontierTables

/-! Indexed construction ledger. A color set contains at most n distinct
numbered names. The region allowance covers membership, equality, union,
intersection, difference, sorting, and writing a subset as bounded list
scans. Directory rows are explicit. The ledger includes both materialized
matrices, including their padded zero rows and columns. -/
namespace PhysicalPnp.TourSwitchFrontier
open TourSwitchBasis (K Layer Meter)

/-- The actual destination search stops on its first equal subset. -/
def locate (u : Region n) : List (Region n) → Meter ℕ
  | [] => ⟨0,1⟩
  | x::xs => if x=u then ⟨0,1⟩ else
      let tail:=locate u xs
      ⟨tail.value+1,tail.work+1⟩

theorem locate_value (u : Region n) (xs : List (Region n)) : (locate u xs).value=xs.idxOf u := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases eq:x=u <;> simp [locate,eq,List.idxOf_cons_ne,ih]

theorem locate_work (u : Region n) (xs : List (Region n)) : (locate u xs).work≤xs.length+1 := by
  induction xs with
  | nil => exact le_refl 1
  | cons x xs ih => by_cases eq:x=u <;> simp [locate,eq,ih]

def inspect (a : Region n) (b : Bool) : List (Row n) → Meter Bool
  | [] => ⟨true,1⟩
  | e::es => if tint a e.1=tint a (if b then e.2.2 else e.2.1) then
      let tail:=inspect a b es
      ⟨tail.value,tail.work+1⟩
    else ⟨false,1⟩

theorem inspect_value (a : Region n) (b : Bool) (rs : List (Row n)) :
    (inspect a b rs).value=(Group.mk rs).keep b a := by
  induction rs with
  | nil => rfl
  | cons e es ih =>
    by_cases eq : tint a e.1=tint a (if b then e.2.2 else e.2.1) <;>
      simp [inspect,Group.keep,eq,ih,beq_iff_eq]

theorem inspect_work (a : Region n) (b : Bool) (rs : List (Row n)) : (inspect a b rs).work≤rs.length+1 := by
  induction rs with
  | nil => exact le_refl 1
  | cons e es ih =>
    by_cases h : tint a e.1=tint a (if b then e.2.2 else e.2.1) <;>
      simp [inspect,h,ih]

/-- Number of source records plus one delimiter per group. -/
def volume : List (Group n) → ℕ
  | [] => 0
  | g::gs => g.rows.length+1+volume gs

def regionAllowance (n : ℕ) := 32*(n+2)^3

/-- Budget for two dense operators, search through an actual destination
dictionary, local row tests, and GF(2) additions. Each cell visits at most
`hidden` subsets. It scans at most `dest` destination entries and `rows`
constraint records per subset, as certified by locate_work and inspect_work. -/
def tableBudget (n d dest hidden rows : ℕ) :=
  2*(d+1)^2 * (2+hidden*(dest+rows+8)) * regionAllowance n

/-- Repeated scans of the suffix compute its name union. The three local
dictionaries enumerate only subsets of the old, new and introduced names. -/
def layoutBudget (n volume old dest hidden : ℕ) :=
  (16*(volume+1)+8*(old+dest+hidden+4))*regionAllowance n

def stageBudget (n d records : ℕ) :=
  layoutBudget n records d d d + tableBudget n d d d records + 4

/-- Force both matrices to be stored in the returned pair before the choice
bit is read. The numerical allowances use the actual local dictionary sizes. -/
def buildLayer (d : ℕ) (past : Region n) (g : Group n) (gs : List (Group n)) : Meter (Layer d) :=
  let old:=(states (live past (g::gs))).toArray
  let carry:=live (past∪g.scope) gs
  let dest:=states carry
  let hidden:=(fresh past g).powerset
  let both:=(operator (d:=d) old dest carry hidden g false,operator (d:=d) old dest carry hidden g true)
  let expense:=layoutBudget n (volume (g::gs)) old.size dest.length hidden.card+
    tableBudget n d dest.length hidden.card g.rows.length+4
  ⟨fun b=>if b then both.2 else both.1,expense⟩

theorem buildLayer_value (d : ℕ) (past : Region n) (g : Group n) (gs : List (Group n)) :
    (buildLayer d past g gs).value=layer d past g gs := rfl

theorem local_sizes (past : Region n) (g : Group n) (gs : List (Group n)) {w : ℕ}
    (room : widthFrom past (g::gs)≤w) :
    (states (live past (g::gs))).length≤2^w ∧
    (states (live (past∪g.scope) gs)).length≤2^w ∧ (fresh past g).powerset.card≤2^w := by
  have old : (live past (g::gs)).card≤w := (live_width ..).trans room
  have dest : (live (past∪g.scope) gs).card≤w := (live_width ..).trans ((Nat.le_max_right ..).trans room)
  have enter : (fresh past g).card≤w :=
    (Finset.card_le_card (Finset.subset_union_right (s₁:=live past (g::gs)))).trans ((Nat.le_max_left ..).trans room)
  simp only [states_length,Finset.card_powerset]
  exact ⟨Nat.pow_le_pow_right (by decide) old,Nat.pow_le_pow_right (by decide) dest,
    Nat.pow_le_pow_right (by decide) enter⟩

theorem buildLayer_work (past : Region n) (g : Group n) (gs : List (Group n)) {w records : ℕ}
    (room : widthFrom past (g::gs)≤w) (size : volume (g::gs)≤records) :
    (buildLayer (2^w) past g gs).work ≤ stageBudget n (2^w) records := by
  obtain ⟨old,dest,hidden⟩:=local_sizes past g gs room
  have rows : g.rows.length≤records := by simp only [volume] at size; omega
  unfold buildLayer stageBudget layoutBudget tableBudget
  dsimp only [List.size_toArray]
  gcongr

def assembleFrom (d : ℕ) (past : Region n) : List (Group n) → Meter (List (Layer d))
  | [] => ⟨[],1⟩
  | g::gs =>
    let current:=buildLayer d past g gs
    let tail:=assembleFrom d (past∪g.scope) gs
    ⟨current.value::tail.value,current.work+tail.work+2⟩

theorem assembleFrom_value (d : ℕ) (past : Region n) (gs : List (Group n)) :
    (assembleFrom d past gs).value=layersFrom d past gs := by
  induction gs generalizing past with
  | nil => rfl
  | cons g gs ih => simp [assembleFrom,layersFrom,ih,buildLayer_value]

theorem assembleFrom_work (past : Region n) (gs : List (Group n)) {w records : ℕ}
    (room : widthFrom past gs≤w) (size : volume gs≤records) :
    (assembleFrom (2^w) past gs).work ≤ gs.length*(stageBudget n (2^w) records+2)+1 := by
  induction gs generalizing past with
  | nil => simp [assembleFrom]
  | cons g gs ih =>
    have layerBound:=buildLayer_work past g gs room size
    have tailSize : volume gs≤records := by simp only [volume] at size; omega
    have tail:=ih (past∪g.scope) ((Nat.le_max_right ..).trans room) tailSize
    change (buildLayer _ _ _ _).work+(assembleFrom _ _ _).work+2≤_
    simp only [List.length_cons,Nat.succ_mul]
    omega

/-- The width scan precedes allocation. Every current/suffix pair of groups
is scanned at most a constant number of times to form its union of names. -/
def widthBudget (n records : ℕ) := 24*(records+1)^2*regionAllowance n

def assemble (gs : List (Group n)) : Meter (List (Layer (dimension gs))) :=
  let body:=assembleFrom (dimension gs) ∅ gs
  ⟨body.value,widthBudget n (volume gs)+body.work+2⟩

@[simp] theorem assemble_value (gs : List (Group n)) : (assemble gs).value=layers gs := assembleFrom_value ..

def assemblyBound (n s records d : ℕ) := widthBudget n records+s*(stageBudget n d records+2)+3

theorem assembly_work (gs : List (Group n)) :
    (assemble gs).work≤assemblyBound n gs.length (volume gs) (dimension gs) := by
  have body:=assembleFrom_work (∅ : Region n) gs (w:=width gs) (le_refl _) (le_refl _)
  change widthBudget _ _+(assembleFrom (2^width gs) ∅ gs).work+2≤_
  unfold assemblyBound dimension
  omega

end PhysicalPnp.TourSwitchFrontier
