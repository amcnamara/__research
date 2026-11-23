import PhysicalPnp.IsingGaugeReadout

/-! Clique-minor certificates for the interaction graph of the field-free compiler.
Signs and parallel copies do not affect adjacency. -/
namespace PhysicalPnp.IsingNonplanar

/-- Adjacency witnesses an actual bond in either orientation. -/
def Adjacent (ends : E → Bool → V) (x y : V) : Prop :=
  ∃ e, (ends e false=x ∧ ends e true=y) ∨ (ends e false=y ∧ ends e true=x)

theorem Adjacent.reverse {ends : E → Bool → V} {x y} (h : Adjacent ends x y) : Adjacent ends y x := by
  obtain ⟨e,h⟩ := h
  exact ⟨e,h.symm⟩

abbrev Within (ends : E → Bool → V) (region : V → Prop) :=
  Relation.ReflTransGen (fun x y => region x ∧ Adjacent ends x y ∧ region y)

/-- Disjoint, nonempty connected branch sets, with a bond between each distinct pair. -/
structure CliqueMinor (J : Type*) (ends : E → Bool → V) where
  branch : J → V → Prop
  center : J → V
  member : ∀ i, branch i (center i)
  connected : ∀ i v, branch i v → Within ends (branch i) (center i) v
  disjoint : ∀ i j v, branch i v → branch j v → i=j
  joined : ∀ i j, i≠j → ∃ x y, branch i x ∧ branch j y ∧ Adjacent ends x y

/-- Three terminals and their local gauge, plus one exterior component. -/
abbrev Five := Option (Option (Fin 3))

theorem five_card : Fintype.card Five=5 := by decide

private def component (ends : E → Bool → V) (safe : V → Prop) (base v : V) :=
  safe v ∧ Within ends safe base v

private theorem component_connected {ends : E → Bool → V} {safe : V → Prop} {base v : V}
    (h : component ends safe base v) :
    Within ends (component ends safe base) base v := by
  obtain ⟨_,walk⟩ := h
  induction walk with
  | refl => exact .refl
  | tail prev last ih =>
    exact (ih last.1).tail ⟨⟨last.1,prev⟩,last.2.1,⟨last.2.2,prev.tail last⟩⟩

private def addBranch {ends : E → Bool → V} {safe : V → Prop} {base : V} {core : I → V}
    (hb : safe base) (absent : ∀ i, ¬safe (core i)) (inj : Function.Injective core)
    (links : ∀ i j, i≠j → Adjacent ends (core i) (core j))
    (attach : ∀ i, ∃ x, component ends safe base x ∧ Adjacent ends (core i) x) :
    CliqueMinor (Option I) ends where
  branch
    | none => component ends safe base
    | some i => fun v => v=core i
  center
    | none => base
    | some i => core i
  member i := by cases i with | none => exact ⟨hb,.refl⟩ | some _ => rfl
  connected i v h := by cases i with
    | none => exact component_connected h
    | some i => change v=core i at h; subst v; exact .refl
  disjoint i j v h k := by
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact False.elim (absent j (k ▸ h.1))
    | some i =>
      cases j with
      | none => exact False.elim (absent i (h ▸ k.1))
      | some j => exact congrArg some (inj (h.symm.trans k))
  joined i j diff := by
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (diff rfl)
      | some j => obtain ⟨v,h,adj⟩ := attach j; exact ⟨v,core j,h,rfl,adj.reverse⟩
    | some i =>
      cases j with
      | none => obtain ⟨v,h,adj⟩ := attach i; exact ⟨core i,v,rfl,h,adj⟩
      | some j => exact ⟨core i,core j,rfl,rfl,links i j (fun h => diff (congrArg some h))⟩

open LocalReferenceSpin
open PlanarVerifierReadout (rows columns problem factorIndex spinIndex slot)
open IsingGaugeGrid (Edge Vertex port)
open IsingGates (Lit Bond)
variable {d : ℕ} {F : Formula d}

def macroEnds (F : Formula d) (e : Edge F) (s : Bool) := (port F e s).1

private abbrev H (i : Fin (rows F)) (c : Fin (columns F+1)) : Vertex F := .inl (.horizontal i c)
private abbrev T (r : Fin (rows F+1)) (j : Fin (columns F)) (k : Fin 3) : Vertex F := .inl (.vertical r j k)
private abbrev G (r : Fin (rows F+1)) (c : Fin (columns F+1)) : Vertex F := .inr (r,c)

private def first (F : Formula d) : Fin (rows F) := ⟨0,Fintype.card_pos_iff.mpr ⟨reference F⟩⟩

private def core (j : Fin (columns F)) : Option (Fin 3) → Vertex F
  | none => G 0 j.succ
  | some k => T 0 j k

private def safe (j : Fin (columns F)) : Vertex F → Prop
  | .inl (.horizontal _ _) => True
  | .inl (.vertical r col _) => r≠0 ∨ col≠j
  | .inr (r,c) => r≠0 ∨ c≠j.succ

private abbrev ext (j : Fin (columns F)) := component (macroEnds F) (safe j) (G (first F).succ 0)

private theorem along {j : Fin (columns F)} {x y : Vertex F}
    (hx : safe j x) (hy : safe j y) (a : Adjacent (macroEnds F) x y) : ext j x ↔ ext j y :=
  ⟨fun h => ⟨hy,h.2.tail ⟨hx,a,hy⟩⟩,fun h => ⟨hx,h.2.tail ⟨hy,a.reverse,hx⟩⟩⟩

private theorem line {m : ℕ} (p : Fin (m+1) → Prop)
    (next : ∀ i : Fin m, p i.castSucc ↔ p i.succ) (v w : Fin (m+1)) : p v ↔ p w := by
  have all (n : Fin (m+1)) : p 0 ↔ p n := by
    induction n using Fin.induction with
    | zero => exact Iff.rfl
    | succ n ih => exact ih.trans (next n)
  exact (all v).symm.trans (all w)

private theorem hstep (i : Fin (rows F)) (c : Fin (columns F)) :
    Adjacent (macroEnds F) (H i c.castSucc) (H i c.succ) :=
  ⟨.inl (.horizontal i c,0),Or.inl ⟨rfl,rfl⟩⟩

private theorem vstep (i : Fin (rows F)) (c : Fin (columns F)) (k : Fin 3) :
    Adjacent (macroEnds F) (T i.castSucc c k) (T i.succ c k) :=
  ⟨.inl (.vertical i c k,0),Or.inl ⟨rfl,rfl⟩⟩

private theorem gside (r : Fin (rows F+1)) (c : Fin (columns F)) :
    Adjacent (macroEnds F) (G r c.castSucc) (G r c.succ) :=
  ⟨.inr (.inl (r,c)),Or.inl ⟨rfl,rfl⟩⟩

private theorem gdown (i : Fin (rows F)) (c : Fin (columns F+1)) :
    Adjacent (macroEnds F) (G i.castSucc c) (G i.succ c) :=
  ⟨.inr (.inr (i,c)),Or.inl ⟨rfl,rfl⟩⟩

private theorem hline (j : Fin (columns F)) (i : Fin (rows F)) (c c' : Fin (columns F+1)) :
    ext j (H i c) ↔ ext j (H i c') :=
  line (fun c => ext j (H i c)) (fun k => along trivial trivial (hstep i k)) c c'

private theorem vline {j a : Fin (columns F)} (ne : a≠j) (k : Fin 3) (r r' : Fin (rows F+1)) :
    ext j (T r a k) ↔ ext j (T r' a k) :=
  line (fun r => ext j (T r a k)) (fun i => along (Or.inr ne) (Or.inr ne) (vstep i a k)) r r'

private theorem bottom (j : Fin (columns F)) (c : Fin (columns F+1)) : ext j (G (first F).succ c) := by
  have safeRow (u : Fin (columns F+1)) : safe j (G (first F).succ u) := Or.inl (Fin.succ_ne_zero _)
  exact (line (fun c => ext j (G (first F).succ c)) (fun k => along (safeRow _) (safeRow _) (gside _ k)) 0 c).mp
    ⟨safeRow 0,.refl⟩

private theorem topGauge {j a : Fin (columns F)} (ne : a≠j) : ext j (G 0 a.succ) :=
  (along (j:=j) (x:=G 0 a.succ) (y:=G (first F).succ a.succ) (Or.inr (fun h => ne (Fin.succ_injective _ h))) (Or.inl (Fin.succ_ne_zero _))
    (gdown (first F) a.succ)).mpr (bottom j _)

private theorem boundPort {a : Fin (columns F)} {k : Fin 3} {i : Fin (rows F)}
    (h : (problem F).port a k=some i) :
    Adjacent (macroEnds F) (T i.succ a k) (H i a.succ) := by
  refine ⟨.inl (.bind a k,0),Or.inl ?_⟩
  simp [macroEnds,port,IsingGrid.endpoint,IsingGrid.bond,IsingGrid.rule,h,IsingGates.Rule.bond,
    Bond.endpoint,IsingGaugeGrid.convert]

private theorem bindLine (j a : Fin (columns F)) (k : Fin 3) (i : Fin (rows F))
    (h : (problem F).port a k=some i) :
    ext j (T i.succ a k) ↔ ext j (H i a.succ) :=
  along (Or.inl (Fin.succ_ne_zero _)) trivial (boundPort h)

private theorem indexedPort (f : Factor F) (k : Fin 3) (x : Spin F) (h : slot F f k=some x) :
    (problem F).port (factorIndex F f) k=some (spinIndex F x) := by simp [problem,h]

private def gateEntry (f : Factor F) (idx : Fin 9) :=
  (IsingGrid.gateRule F f (fun k => Lit.spin (.vertical 0 (factorIndex F f) k : IsingGrid.Bit F) false)).bond idx

private theorem gateWitness (f : Factor F) (idx : Fin 9) :
    Adjacent (macroEnds F)
      (IsingGaugeGrid.convert F (0,(factorIndex F f).succ) (gateEntry f idx).left).1
      (IsingGaugeGrid.convert F (0,(factorIndex F f).succ) (gateEntry f idx).right).1 := by
  refine ⟨.inl (.gate (factorIndex F f),idx),Or.inl ?_⟩
  simp [macroEnds,port,IsingGrid.endpoint,IsingGrid.bond,IsingGrid.rule,gateEntry,Bond.endpoint,
    IsingLayout.terminal,IsingLayout.anchor,DecoratedLayout.anchor]

private theorem seedEdge (c : ClauseId F) :
    let j := factorIndex F (.seed c)
    Adjacent (macroEnds F) (T 0 j 0) (G 0 j.succ) :=
  gateWitness (.seed c) 0

private theorem guardEdge (c : ClauseId F) :
    let j := factorIndex F (.guard c)
    Adjacent (macroEnds F) (T 0 j 1) (G 0 j.succ) :=
  gateWitness (.guard c) 1

private theorem lockEdge (i : Fin d) :
    let j := factorIndex F (.lock i)
    Adjacent (macroEnds F) (G 0 j.succ) (T 0 j 1) :=
  gateWitness (.lock i) 2

private theorem wireEdge (i : Fin d) (u : Fin (uses F i).length) :
    let j := factorIndex F (.wireBond i u)
    Adjacent (macroEnds F) (T 0 j 0) (T 0 j 1) :=
  gateWitness (.wireBond i u) 0

private theorem clique (o : Occ F) (a b : Option (Fin 3)) (h : a≠b) :
    let j := factorIndex F (.gate o)
    Adjacent (macroEnds F) (core j a) (core j b) := by
  let j := factorIndex F (.gate o)
  let adj := fun a b => Adjacent (macroEnds F) (core j a) (core j b)
  have e01 : adj (some 0) (some 1) := by
    have v := gateWitness (.gate o) 0
    cases hp : (literal F o).2 <;> simp only [gateEntry,IsingGrid.gateRule,IsingGrid.agrees,hp,Bool.false_eq_true,if_false,if_true] at v <;> exact v
  have e12 : adj (some 1) (some 2) := by
    have v := gateWitness (.gate o) 1
    cases hp : (literal F o).2 <;> simp only [gateEntry,IsingGrid.gateRule,IsingGrid.agrees,hp,Bool.false_eq_true,if_false,if_true] at v <;> exact v
  have e20 : adj (some 2) (some 0) := by
    have v := gateWitness (.gate o) 2
    cases hp : (literal F o).2 <;> simp only [gateEntry,IsingGrid.gateRule,IsingGrid.agrees,hp,Bool.false_eq_true,if_false,if_true] at v <;> exact v
  have e0g : adj (some 0) none := by
    have v := gateWitness (.gate o) 4
    cases hp : (literal F o).2 <;> simp only [gateEntry,IsingGrid.gateRule,IsingGrid.agrees,hp,Bool.false_eq_true,if_false,if_true] at v <;> exact v
  have eg2 : adj none (some 2) := by
    have v := gateWitness (.gate o) 5
    cases hp : (literal F o).2 <;> simp only [gateEntry,IsingGrid.gateRule,IsingGrid.agrees,hp,Bool.false_eq_true,if_false,if_true] at v <;> exact v
  have e1g : adj (some 1) none := by
    have v := gateWitness (.gate o) 7
    cases hp : (literal F o).2 <;> simp only [gateEntry,IsingGrid.gateRule,IsingGrid.agrees,hp,Bool.false_eq_true,if_false,if_true] at v <;> exact v
  change adj a b
  cases a with
  | none =>
    cases b with
    | none => exact (h rfl).elim
    | some b => fin_cases b <;> first | assumption | exact Adjacent.reverse (by assumption)
  | some a =>
    cases b with
    | none => fin_cases a <;> first | assumption | exact Adjacent.reverse (by assumption)
    | some b =>
      fin_cases a <;> fin_cases b <;> first | exact (h rfl).elim | assumption | exact Adjacent.reverse (by assumption)

private abbrev gateCol (o : Occ F) := factorIndex F (.gate o)
private abbrev rowExt (o : Occ F) (x : Spin F) := ext (gateCol o) (H (spinIndex F x) 0)

private theorem rowAt (o : Occ F) (f : Factor F) (different : f≠.gate o)
    (k : Fin 3) (x : Spin F) (pin : slot F f k=some x) :
    ext (gateCol o) (T 0 (factorIndex F f) k) ↔ rowExt o x :=
  (vline (fun eq => different ((factorIndex F).injective eq)) k 0 (spinIndex F x).succ).trans
    ((bindLine _ _ _ _ (indexedPort f k x pin)).trans (hline _ _ _ 0))

private theorem fromGauge (o : Occ F) (f : Factor F) (different : f≠.gate o)
    (k : Fin 3) (x : Spin F) (pin : slot F f k=some x)
    (bond : Adjacent (macroEnds F) (G 0 (factorIndex F f).succ) (T 0 (factorIndex F f) k)) : rowExt o x := by
  have ne : factorIndex F f≠gateCol o := fun eq => different ((factorIndex F).injective eq)
  have g := topGauge ne
  exact (rowAt o f different k x pin).mp ((along (y:=T 0 (factorIndex F f) k) g.1 (Or.inr ne) bond).mp g)

private theorem wireRows (o : Occ F) (i : Fin d) (k : Fin ((uses F i).length+1)) :
    rowExt o (wire F i k) := by
  induction k using Fin.induction with
  | zero => exact fromGauge o (.lock i) (by simp) 1 _ rfl (lockEdge i)
  | succ u ih =>
    let f : Factor F := .wireBond i u
    have ne : f≠.gate o := by simp [f]
    have col : factorIndex F f≠gateCol o := fun eq => ne ((factorIndex F).injective eq)
    have left := (rowAt o f ne 0 _ rfl).mpr ih
    have right := (along (j:=gateCol o) (x:=T 0 (factorIndex F f) 0) (y:=T 0 (factorIndex F f) 1)
      (Or.inr col) (Or.inr col) (wireEdge i u)).mp left
    exact (rowAt o f ne 1 _ rfl).mp right

private theorem lineTail {n : ℕ} (p : Fin (n+1) → Prop) (hn : 0<n)
    (step : ∀ i : Fin n, i.val≠0 → (p i.castSucc ↔ p i.succ)) (v : Fin n) :
    p v.succ ↔ p (⟨0,hn⟩ : Fin n).succ := by
  cases n with
  | zero => exact Fin.elim0 v
  | succ n =>
    exact line (fun i => p i.succ) (fun k => step k.succ (Nat.succ_ne_zero _)) v 0

private theorem below (o : Occ F) (k : Fin 3) (x : Spin F) (pin : slot F (.gate o) k=some x)
    (h : rowExt o x) : ext (gateCol o) (T (first F).succ (gateCol o) k) := by
  let i := spinIndex F x
  let j := gateCol o
  have atRow := (hline j i 0 j.succ).mp h
  have atTap := (bindLine j j k i (indexedPort _ k x pin)).mpr atRow
  apply (lineTail (fun r => ext j (T r j k)) (first F).isLt _ i).mp atTap
  intro u hn
  exact along (Or.inl (fun eq => hn (congrArg Fin.val eq))) (Or.inl (Fin.succ_ne_zero _)) (vstep u j k)

/-- A singleton clause, of either polarity, already forces a complete five-vertex minor. -/
def unitMinor (F : Formula d) (c : ClauseId F) (unit : F[c].length=1) : CliqueMinor Five (macroEnds F) := by
  let k : Fin F[c].length := ⟨0,by omega⟩
  let o : Occ F := ⟨c,k⟩
  let j := gateCol o
  have seed : rowExt o (acc F c 0) := fromGauge o (.seed c) (by simp) 0 _ rfl (seedEdge c).reverse
  have guard : rowExt o (acc F c (Fin.last _)) := fromGauge o (.guard c) (by simp) 1 _ rfl (guardEdge c).reverse
  have socket' : rowExt o (socket F o) := wireRows o _ _
  have endEq : k.succ=Fin.last F[c].length := Fin.ext (show 1=F[c].length from unit.symm)
  have three (b : Fin 3) : ext j (T (first F).succ j b) := by
    fin_cases b
    · exact below o 0 (acc F c 0) rfl seed
    · exact below o 1 (socket F o) rfl socket'
    · apply below o 2 (acc F c (Fin.last _)) _ guard
      change some (acc F c k.succ)=some (acc F c (Fin.last _))
      rw [endEq]
  apply addBranch (core:=core j) (safe:=safe j) (base:=G (first F).succ 0)
  · exact Or.inl (Fin.succ_ne_zero _)
  · intro b; cases b <;> simp [safe,core]
  · intro a b eq; cases a <;> cases b <;> simp_all [core]
  · exact clique o
  · intro b
    cases b with
    | none => exact ⟨_,bottom j j.succ,gdown (first F) j.succ⟩
    | some k => exact ⟨_,three k,vstep (first F) j k⟩

open private top source pin from PhysicalPnp.HistoryCNF
open private named from PhysicalPnp.ParsimoniousCNF

private theorem memberEach (f : Fin n → Std.Sat.CNF α) (i : Fin n) {c : Std.Sat.CNF.Clause α}
    (h : c∈f i) : c∈LocalCNF.each f := by
  exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,h⟩

/-- Every encoded verifier history has a unary clause fixing its initial leftmost blank. -/
theorem verifier_unit (V : Machine) (x : Word) (w t : ℕ) :
    ∃ c : ClauseId (ParsimoniousCNF.verifierCNF V x w t),
      (ParsimoniousCNF.verifierCNF V x w t)[c].length=1 := by
  let D := V.device
  let e := HistoryCNF.siteIndex V
  let m := t+t+1
  let a : HistoryCNF.Var (HistoryCNF.siteCount V) w m :=
    HistoryCNF.cell (0,0,e (D.load false .blank))
  have pos : 0<m := Nat.zero_lt_succ _
  have inTop : [(a,true)]∈top D e x w m := by
    apply memberEach _ (0 : Fin (2*m+1))
    simp [source,pin,a,pos,pos.ne']
    rfl
  have inHistory : [(a,true)]∈HistoryCNF.named D e x w m := by
    simp only [HistoryCNF.named,List.mem_append]
    exact Or.inl (Or.inl (Or.inr inTop))
  have inNamed : [(a,true)]∈named D e x w m :=
    List.mem_append_left _ (List.mem_append_left _ inHistory)
  have emitted := List.mem_map_of_mem (f := Std.Sat.CNF.Clause.relabel (HistoryCNF.numbering _ _ _)) inNamed
  obtain ⟨c,h⟩ := List.get_of_mem emitted
  exact ⟨c,congrArg List.length h⟩

theorem verifier_macro_minor (V : Machine) (x : Word) (w t : ℕ) :
    Nonempty (CliqueMinor Five (macroEnds (ParsimoniousCNF.verifierCNF V x w t))) := by
  obtain ⟨c,h⟩ := verifier_unit V x w t
  exact ⟨unitMinor _ c h⟩

/-- The endpoint graph of every signed, spatially routed microscopic bond. -/
abbrev MicroEdge (F : Formula d) (n : ℕ) := Edge F × IsingLayout.Link n
abbrev MicroVertex (F : Formula d) (n : ℕ) := IsingGaugeLayout.Spin (rows F) (columns F) n

def microEnds (F : Formula d) (n : ℕ) (e : MicroEdge F n) (s : Bool) :=
  (IsingGaugeLayout.signedPort F n e.1 e.2 s).1

/-- Contract each private chain onto its left endpoint, leaving its final bond across to the right. -/
private def project (F : Formula d) (n : ℕ) : MicroVertex F n → Vertex F
  | .inl v => v
  | .inr (e,_) => macroEnds F e false

private def beforeLast (F : Formula d) (e : Edge F) : (n : ℕ) → MicroVertex F n
  | 0 => .inl (macroEnds F e false)
  | n+1 => .inr (e,Fin.last n)

private theorem project_last (e : Edge F) (n : ℕ) : project F n (beforeLast F e n)=macroEnds F e false := by
  cases n <;> rfl

private theorem lastStep (e : Edge F) (n : ℕ) :
    Adjacent (microEnds F n) (beforeLast F e n) (.inl (macroEnds F e true)) := by
  cases n with
  | zero => exact ⟨(e,()),Or.inl ⟨rfl,rfl⟩⟩
  | succ n => exact ⟨(e,.inr (.inr ())),Or.inl ⟨rfl,rfl⟩⟩

private theorem toFiber (s : Vertex F → Prop) (n : ℕ) (v : MicroVertex F n) (h : s (project F n v)) :
    Within (microEnds F n) (s ∘ project F n) (.inl (project F n v)) v := by
  rcases v with v|⟨e,k⟩
  · exact .refl
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    change s (macroEnds F e false) at h
    induction k using Fin.induction with
    | zero => exact .single ⟨h,⟨(e,.inl ()),Or.inl ⟨rfl,rfl⟩⟩,h⟩
    | succ i ih => exact ih.tail ⟨h,⟨(e,.inr (.inl i)),Or.inl ⟨rfl,rfl⟩⟩,h⟩

private theorem bondWalk (s : Vertex F → Prop) (n : ℕ) (e : Edge F)
    (hl : s (macroEnds F e false)) (hr : s (macroEnds F e true)) :
    Within (microEnds F n) (s ∘ project F n) (.inl (macroEnds F e false)) (.inl (macroEnds F e true)) := by
  have hl' : s (project F n (beforeLast F e n)) := (project_last e n).symm ▸ hl
  have walk := toFiber s n (beforeLast F e n) hl'
  rw [project_last] at walk
  exact walk.tail ⟨hl',lastStep e n,hr⟩

private theorem reverseWalk {ends : E → Bool → V} {s : V → Prop} {x y : V} (h : Within ends s x y) :
    Within ends s y x :=
  Relation.ReflTransGen.symmetric (fun _ _ w => ⟨w.2.2,w.2.1.reverse,w.1⟩) h

private theorem liftWalk (s : Vertex F → Prop) (n : ℕ) {v w : Vertex F} (h : Within (macroEnds F) s v w) :
    Within (microEnds F n) (s ∘ project F n) (.inl v) (.inl w) := by
  induction h with
  | refl => exact .refl
  | tail _ edge ih =>
    apply ih.trans
    rcases edge with ⟨hl,⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩,hr⟩
    · exact bondWalk s n e hl hr
    · exact reverseWalk (bondWalk s n e hr hl)

/-- Subdividing every bond by any chosen common number of hidden spins preserves the minor. -/
def routedMinor (n : ℕ) (M : CliqueMinor J (macroEnds F)) : CliqueMinor J (microEnds F n) where
  branch i := M.branch i ∘ project F n
  center i := .inl (M.center i)
  member := M.member
  connected i v h :=
    (liftWalk (M.branch i) n (M.connected i (project F n v) h)).trans (toFiber _ n v h)
  disjoint i j v := M.disjoint i j (project F n v)
  joined i j different := by
    rcases M.joined i j different with ⟨v,w,hv,hw,⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩⟩
    · exact ⟨beforeLast F e n,.inl (macroEnds F e true),by simpa only [Function.comp_apply,project_last] using hv,hw,lastStep e n⟩
    · exact ⟨.inl (macroEnds F e true),beforeLast F e n,hv,by simpa only [Function.comp_apply,project_last] using hw,(lastStep e n).reverse⟩

/-- Applies to every actual history produced from a raw machine and input, with arbitrary
certificate and time cutoffs, every subdivision length, and no behavioral hypothesis. -/
theorem verifier_routed_minor (V : Machine) (x : Word) (w t n : ℕ) :
    Nonempty (CliqueMinor Five (microEnds (ParsimoniousCNF.verifierCNF V x w t) n)) := by
  obtain ⟨M⟩ := verifier_macro_minor V x w t
  exact ⟨routedMinor n M⟩

/-- A concrete positive unit clause gives the same obstruction in an eight-row, eight-column routing program. -/
abbrev singleLiteral : Formula 1 := [[(0,true)]]

theorem single_dimensions : rows singleLiteral=8 ∧ columns singleLiteral=8 := by decide

def single_routed_minor (n : ℕ) : CliqueMinor Five (microEnds singleLiteral n) :=
  routedMinor n (unitMinor singleLiteral ⟨0,by decide⟩ (by decide))

open private original hidden from PhysicalPnp.IsingGaugeLayout

private theorem hidden_coord (e : IsingGaugeLayout.Edge v m) (k : Fin n) :
    ((hidden (v:=v) (m:=m) e k) : IsingGaugeLayout.Spin v m n × Bool).1=.inr (e,k) := rfl

/-- With at least two private spins per path, no two microscopic terms use the same
unordered pair. Combining parallel couplings cannot remove an edge of this graph. -/
theorem unique_unordered_pair (F : Formula d) (n : ℕ) (a b : MicroEdge F (n+2))
    (same : (microEnds F (n+2) a false=microEnds F (n+2) b false ∧
             microEnds F (n+2) a true=microEnds F (n+2) b true) ∨
            (microEnds F (n+2) a false=microEnds F (n+2) b true ∧
             microEnds F (n+2) a true=microEnds F (n+2) b false)) : a=b := by
  rcases a with ⟨e,⟨⟩|i|⟨⟩⟩ <;> rcases b with ⟨f,⟨⟩|j|⟨⟩⟩ <;>
    simp_all [microEnds,IsingGaugeLayout.signedPort,original,hidden_coord]
  rcases same with ⟨rfl,rfl⟩|⟨⟨_,left⟩,_,right⟩
  · exact ⟨rfl,rfl⟩
  · have a := congrArg Fin.val left
    have b := congrArg Fin.val right
    change i.val=j.val+1 at a
    change i.val+1=j.val at b
    omega

/-- The fixed-bath verifier's actual calibration always satisfies the pair uniqueness bound. -/
theorem calibrated_two (F : Formula d) (w : ℕ) : 2≤IsingGaugeReadout.length F w := by
  have pos : 0<PlanarVerifierReadout.maxEnergy F := by
    have c := PlanarVerifierReadout.columns_pos F
    change 0<4*(rows F+1)*columns F
    positivity
  have count := IsingGaugeGrid.edge_count F
  have enough : 2^1<2*Fintype.card (Edge F) := by omega
  exact ((Nat.pow_lt_iff_lt_clog (by decide : 1<2)).mp enough).trans_le (le_max_right _ _)

end PhysicalPnp.IsingNonplanar
