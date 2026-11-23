import PhysicalPnp.IsingNonplanar

/-! Growing complete bipartite minors in the routed, field-free raw verifier. -/
namespace PhysicalPnp.IsingGenus

open IsingNonplanar (Adjacent macroEnds microEnds MicroVertex)
open LocalReferenceSpin
open PlanarVerifierReadout (rows columns spinIndex factorIndex slot problem)
open IsingGaugeGrid (Vertex)
open private H T G core hstep vstep gside gdown boundPort gateWitness seedEdge wireEdge clique
  project toFiber project_last beforeLast lastStep from PhysicalPnp.IsingNonplanar
open private lockSite guardSite from PhysicalPnp.LocalReferenceSpin

abbrev Walk (adj : V → V → Prop) (inside : V → Prop) :=
  Relation.ReflTransGen (fun x y => inside x ∧ adj x y ∧ inside y)

/-- A branch-set model of the complete bipartite graph with parts of sizes three and |I|. -/
structure BipartiteMinor (I : Type*) (adj : V → V → Prop) where
  branch : Fin 3 ⊕ I → V → Prop
  center : Fin 3 ⊕ I → V
  member : ∀ i, branch i (center i)
  connected : ∀ i v, branch i v → Walk adj (branch i) (center i) v
  disjoint : ∀ i j v, branch i v → branch j v → i=j
  joined : ∀ a i, ∃ v w, branch (.inl a) v ∧ branch (.inr i) w ∧ adj v w

private theorem back {adj : V → V → Prop} {s : V → Prop} {x y : V} (sym : Symmetric adj)
    (h : Walk adj s x y) : Walk adj s y x :=
  Relation.ReflTransGen.symmetric (fun _ _ w => ⟨w.2.2,sym w.2.1,w.1⟩) h

private structure Contraction (large : V → V → Prop) (small : U → U → Prop) where
  map : V → U
  rep : U → V
  section' : ∀ x, map (rep x)=x
  fiber : ∀ s v, s (map v) → Walk large (s ∘ map) (rep (map v)) v
  liftEdge : ∀ a b, small a b → ∃ x y, map x=a ∧ map y=b ∧ large x y

private theorem Contraction.lift {large : V → V → Prop} {small : U → U → Prop}
    (C : Contraction large small) (sym : Symmetric large) (s : U → Prop) {a b : U}
    (h : Walk small s a b) : Walk large (s ∘ C.map) (C.rep a) (C.rep b) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨hx,edge,hy⟩ := e
    obtain ⟨x,y,rfl,rfl,xy⟩ := C.liftEdge _ _ edge
    exact ((ih.trans (C.fiber s x hx)).tail ⟨hx,xy,hy⟩).trans (back sym (C.fiber s y hy))

private def Contraction.pull {large : V → V → Prop} {small : U → U → Prop}
    (C : Contraction large small) (sym : Symmetric large) (M : BipartiteMinor I small) :
    BipartiteMinor I large where
  branch j := M.branch j ∘ C.map
  center j := C.rep (M.center j)
  member j := by simpa only [Function.comp_apply,C.section'] using M.member j
  connected j v h := (C.lift sym _ (M.connected j _ h)).trans (C.fiber _ v h)
  disjoint i j v := M.disjoint i j (C.map v)
  joined a i := by
    obtain ⟨v,w,hv,hw,edge⟩ := M.joined a i
    obtain ⟨x,y,rfl,rfl,h⟩ := C.liftEdge _ _ edge
    exact ⟨x,y,hv,hw,h⟩

private theorem lineWalk {adj : V → V → Prop} (sym : Symmetric adj) (s : V → Prop)
    (points : Fin (n+1) → V) (all : ∀k, s (points k))
    (links : ∀i : Fin n, adj (points i.castSucc) (points i.succ)) (a b : Fin (n+1)) :
    Walk adj s (points a) (points b) := by
  have fromZero (k : Fin (n+1)) : Walk adj s (points 0) (points k) := by
    induction k using Fin.induction with
    | zero => exact .refl
    | succ i ih => exact ih.tail ⟨all _,links i,all _⟩
  exact (back sym (fromZero a)).trans (fromZero b)

variable {d : ℕ} {F : Formula d}

private def decode (F : Formula d) : Vertex F → Option (Spin F)
  | .inr _ => none
  | .inl (.horizontal i _) => some ((spinIndex F).symm i)
  | .inl (.vertical _ j k) => slot F ((factorIndex F).symm j) k

private def representative (F : Formula d) : Option (Spin F) → Vertex F
  | none => G 0 0
  | some x => H (spinIndex F x) 0

private theorem rowFiber (s : Option (Spin F) → Prop) (i : Fin (rows F)) (c : Fin (columns F+1))
    (h : s (some ((spinIndex F).symm i))) :
    Walk (Adjacent (macroEnds F)) (s ∘ decode F) (H i 0) (H i c) :=
  lineWalk (fun _ _ => Adjacent.reverse) _ (H i) (fun _ => h) (hstep i) 0 c

private theorem gaugeFiber (s : Option (Spin F) → Prop) (r : Fin (rows F+1)) (c : Fin (columns F+1))
    (h : s none) : Walk (Adjacent (macroEnds F)) (s ∘ decode F) (G 0 0) (G r c) :=
  (lineWalk (fun _ _ => Adjacent.reverse) _ (fun u => G u 0) (fun _ => h) (fun i => gdown i 0) 0 r).trans
    (lineWalk (fun _ _ => Adjacent.reverse) _ (G r) (fun _ => h) (gside r) 0 c)

private theorem missingPort (j : Fin (columns F)) (k : Fin 3) (h : (problem F).port j k=none) :
    Adjacent (macroEnds F) (T 0 j k) (G 0 j.succ) := by
  refine ⟨.inl (.bind j k,0),Or.inl ?_⟩
  simp [macroEnds,IsingGaugeGrid.port,IsingGrid.endpoint,IsingGrid.bond,IsingGrid.rule,h,
    IsingGates.Rule.bond,IsingGates.Bond.endpoint,IsingGaugeGrid.convert,IsingLayout.terminal,
    IsingLayout.anchor,DecoratedLayout.anchor]

private theorem fibers (s : Option (Spin F) → Prop) (v : Vertex F) (h : s (decode F v)) :
    Walk (Adjacent (macroEnds F)) (s ∘ decode F) (representative F (decode F v)) v := by
  rcases v with v|⟨r,c⟩
  · cases v with
    | horizontal i c => simpa [decode,representative] using rowFiber s i c h
    | vertical r j k =>
      let a := slot F ((factorIndex F).symm j) k
      have all (u : Fin (rows F+1)) : (s ∘ decode F) (T u j k) := h
      have rail (u : Fin (rows F+1)) : Walk (Adjacent (macroEnds F)) (s ∘ decode F) (T u j k) (T r j k) :=
        lineWalk (fun _ _ => Adjacent.reverse) _ (fun t => T t j k) all (fun i => vstep i j k) u r
      change Walk _ _ (representative F a) _
      cases ha : a with
      | none =>
        have pin : (problem F).port j k=none := by change a.map _=none; rw [ha]; rfl
        have g : s none := by change s a at h; rwa [ha] at h
        exact ((gaugeFiber s 0 j.succ g).tail ⟨g,(missingPort j k pin).reverse,all 0⟩).trans (rail 0)
      | some x =>
        let i := spinIndex F x
        have pin : (problem F).port j k=some i := by change a.map _=some i; rw [ha]; rfl
        have row : s (some ((spinIndex F).symm i)) := by
          change s a at h
          simpa only [i,Equiv.symm_apply_apply,ha] using h
        exact ((rowFiber s i j.succ row).tail ⟨row,(boundPort pin).reverse,all i.succ⟩).trans (rail i.succ)
  · exact gaugeFiber s r c h

private def projected (F : Formula d) (a b : Option (Spin F)) : Prop :=
  ∃ x y, decode F x=a ∧ decode F y=b ∧ Adjacent (macroEnds F) x y

private def gridContraction (F : Formula d) : Contraction (Adjacent (macroEnds F)) (projected F) where
  map := decode F
  rep := representative F
  section' := by intro v; cases v <;> simp [decode,representative]
  fiber := fibers
  liftEdge _ _ h := h

private theorem projected_reverse (h : projected F a b) : projected F b a := by
  obtain ⟨x,y,hx,hy,edge⟩ := h
  exact ⟨y,x,hy,hx,edge.reverse⟩

private def pathContraction (F : Formula d) (n : ℕ) :
    Contraction (Adjacent (microEnds F n)) (Adjacent (macroEnds F)) where
  map := project F n
  rep := Sum.inl
  section' _ := rfl
  fiber := fun s v h => toFiber s n v h
  liftEdge a b h := by
    rcases h with ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨beforeLast F e n,.inl _,project_last e n,rfl,lastStep e n⟩
    · exact ⟨.inl _,beforeLast F e n,rfl,project_last e n,(lastStep e n).reverse⟩

private def logicalSlot (f : Factor F) : Option (Fin 3) → Option (Spin F)
  | none => none
  | some k => slot F f k

private theorem gateLink (f : Factor F) (a b : Option (Fin 3))
    (edge : Adjacent (macroEnds F) (core (factorIndex F f) a) (core (factorIndex F f) b)) :
    projected F (logicalSlot f a) (logicalSlot f b) := by
  refine ⟨_,_,?_,?_,edge⟩
  · cases a <;> simp [core,decode,logicalSlot]
  · cases b <;> simp [core,decode,logicalSlot]

private theorem swLink (i : Fin (d+F.length+1)) :
    projected F (some (sw F i.castSucc)) (some (sw F i.succ)) :=
  gateLink (.switchBond i) (some 0) (some 1) (gateWitness (.switchBond i) 0)

private theorem wireLink (i : Fin d) (k : Fin (uses F i).length) :
    projected F (some (wire F i k.castSucc)) (some (wire F i k.succ)) :=
  gateLink (.wireBond i k) (some 0) (some 1) (wireEdge i k)

private theorem lockLink (i : Fin d) :
    projected F (some (sw F (lockSite F i))) (some (wire F i 0)) :=
  gateLink (.lock i) (some 0) (some 1) (gateWitness (.lock i) 0).reverse

private theorem startLink (c : ClauseId F) : projected F none (some (acc F c 0)) :=
  gateLink (.seed c) none (some 0) (seedEdge c).reverse

private theorem endLink (c : ClauseId F) :
    projected F (some (sw F (guardSite F c))) (some (acc F c (Fin.last _))) :=
  gateLink (.guard c) (some 0) (some 1) (gateWitness (.guard c) 0)

private theorem accLink (o : Occ F) :
    projected F (some (acc F o.1 o.2.castSucc)) (some (acc F o.1 o.2.succ)) :=
  gateLink (.gate o) (some 0) (some 2) (clique o _ _ (by decide))

private theorem variableLink (o : Occ F) :
    projected F (some (socket F o)) (some (acc F o.1 o.2.castSucc)) :=
  gateLink (.gate o) (some 1) (some 0) (clique o _ _ (by decide))

private abbrev Label (F : Formula d) := Fin 3 ⊕ ClauseId F

private def color (F : Formula d) : Option (Spin F) → Label F
  | none => .inl 0
  | some (.inl k) => .inl (if k.val≤d then 1 else 2)
  | some (.inr (.inl _)) => .inl 1
  | some (.inr (.inr ⟨c,_⟩)) => .inr c

private def root (F : Formula d) : Label F → Option (Spin F)
  | .inl a => ![none,some (sw F 0),some (sw F (Fin.last _))] a
  | .inr c => some (acc F c 0)

private theorem root_color (F : Formula d) (i : Label F) : color F (root F i)=i := by
  rcases i with a|c
  · fin_cases a <;> simp [root,color,sw]
    omega
  · rfl

private abbrev Zone (F : Formula d) (s : Label F) := fun v => color F v=s

private theorem leftSwitch (k : Fin (d+F.length+2)) (h : k.val≤d) :
    Walk (projected F) (Zone F (.inl 1)) (some (sw F 0)) (some (sw F k)) := by
  have member (i : Fin (d+F.length+2)) (hi : i.val≤d) : Zone F (.inl 1) (some (sw F i)) := by
    simp [Zone,color,sw,hi]
  induction k using Fin.induction with
  | zero => exact .refl
  | succ i ih =>
    have hi : i.castSucc.val≤d := (Nat.le_succ i.val).trans h
    exact (ih hi).tail ⟨member _ hi,swLink i,member _ h⟩

private theorem rightSwitch (k : Fin (d+F.length+2)) (h : d<k.val) :
    Walk (projected F) (Zone F (.inl 2)) (some (sw F (Fin.last _))) (some (sw F k)) := by
  have member (i : Fin (d+F.length+2)) (hi : d < i.val) : Zone F (.inl 2) (some (sw F i)) := by
    simp [Zone,color,sw,not_le_of_gt hi]
  induction k using Fin.reverseInduction with
  | last => exact .refl
  | cast i ih =>
    have hi : d < i.succ.val := h.trans_le (Nat.le_succ i.val)
    exact (ih hi).tail ⟨member _ hi,projected_reverse (swLink i),member _ h⟩

private theorem wireWalk (i : Fin d) (k : Fin ((uses F i).length+1)) :
    Walk (projected F) (Zone F (.inl 1)) (some (sw F 0)) (some (wire F i k)) := by
  induction k using Fin.induction with
  | zero =>
    have cap : (lockSite F i).val≤d := i.isLt
    exact (leftSwitch (lockSite F i) cap).tail ⟨by simp [Zone,color,sw,cap],lockLink i,rfl⟩
  | succ k ih => exact ih.tail ⟨rfl,wireLink i k,rfl⟩

private theorem accWalk (c : ClauseId F) (k : Fin (F[c].length+1)) :
    Walk (projected F) (Zone F (.inr c)) (some (acc F c 0)) (some (acc F c k)) := by
  induction k using Fin.induction with
  | zero => exact .refl
  | succ k ih => exact ih.tail ⟨rfl,accLink ⟨c,k⟩,rfl⟩

private theorem colorWalk (v : Option (Spin F)) :
    Walk (projected F) (Zone F (color F v)) (root F (color F v)) v := by
  rcases v with _|v
  · exact .refl
  rcases v with k|⟨i,k⟩|⟨c,k⟩
  · by_cases h : k.val≤d
    · simpa only [color,if_pos h] using leftSwitch (F:=F) k h
    · simpa only [color,if_neg h] using rightSwitch (F:=F) k (lt_of_not_ge h)
  · exact wireWalk i k
  · exact accWalk c k

private def selectLabel (select : I ↪ ClauseId F) : Fin 3 ⊕ I → Label F :=
  Sum.map id select

private def clauseModel (F : Formula d) (select : I ↪ ClauseId F)
    (nonempty : ∀ i, 0<F[select i].length) : BipartiteMinor I (projected F) where
  branch j := Zone F (selectLabel select j)
  center j := root F (selectLabel select j)
  member j := root_color F _
  connected j v h := by
    change color F v=selectLabel select j at h
    exact h ▸ colorWalk v
  disjoint i j v h k := by
    have eq := h.symm.trans k
    exact (Sum.map_injective.mpr ⟨fun _ _ e => e,select.injective⟩) eq
  joined a i := by
    let c := select i
    let k : Fin F[c].length := ⟨0,nonempty i⟩
    fin_cases a
    · exact ⟨_,_,rfl,rfl,startLink c⟩
    · exact ⟨_,_,rfl,rfl,variableLink ⟨c,k⟩⟩
    · have gt : d<(guardSite F c).val := by simp [guardSite]; omega
      exact ⟨_,_,by simp [Zone,color,sw,selectLabel,not_le_of_gt gt],rfl,endLink c⟩

/-- Selecting m distinct nonempty clauses supplies a K_(3,m) minor in any routing. -/
def clause_minor (F : Formula d) (select : I ↪ ClauseId F) (nonempty : ∀ i, 0<F[select i].length)
    (n : ℕ) : BipartiteMinor I (Adjacent (microEnds F n)) :=
  (pathContraction F n).pull (fun _ _ => Adjacent.reverse)
    ((gridContraction F).pull (fun _ _ => Adjacent.reverse) (clauseModel F select nonempty))

open private memberEach from PhysicalPnp.IsingNonplanar
open private top source pin from PhysicalPnp.HistoryCNF
open private named from PhysicalPnp.ParsimoniousCNF

private abbrev radius (t : ℕ) := t+t+1

private def blankCol (t : ℕ) (j : Fin (2*t+1)) : Fin (2*radius t+1) :=
  ⟨j.val,by have := j.isLt; dsimp [radius]; omega⟩

private def blankVar (V : Machine) (w t : ℕ) (j : Fin (2*t+1)) :
    HistoryCNF.Var (HistoryCNF.siteCount V) w (radius t) :=
  HistoryCNF.cell (0,blankCol t j,HistoryCNF.siteIndex V (V.device.load false .blank))

private def blankTag (V : Machine) (w t : ℕ) (j : Fin (2*t+1)) :=
  HistoryCNF.numbering _ _ _ (blankVar V w t j)

private theorem blank_injective (V : Machine) (w t : ℕ) : Function.Injective (blankTag V w t) := by
  intro i j h
  have pair := (HistoryCNF.numbering _ _ _).injective h
  have coords := Sum.inr.inj (Sum.inr.inj pair)
  exact Fin.ext (congrArg (fun p => (p.2.1 : Fin (2*radius t+1)).val) coords)

private theorem blank_member (V : Machine) (x : Word) (w t : ℕ) (j : Fin (2*t+1)) :
    [(blankTag V w t j,true)]∈ParsimoniousCNF.verifierCNF V x w t := by
  let D := V.device
  let e := HistoryCNF.siteIndex V
  let a := blankVar V w t j
  let m := radius t
  let col := blankCol t j
  have neg : (col.val : ℤ)-m<0 := by
    have cap := j.isLt
    dsimp [col,blankCol,m,radius]
    omega
  have inTop : [(a,true)]∈top D e x w m := by
    apply memberEach _ col
    change [(a,true)]∈pin e (D.load (decide ((col.val : ℤ)-m=0))) col (source x w ((col.val : ℤ)-m))
    simp only [source,if_pos neg,decide_eq_false (ne_of_lt neg),pin,List.mem_cons,List.not_mem_nil,or_false]
    rfl
  have inHistory : [(a,true)]∈HistoryCNF.named D e x w m := by
    simp only [HistoryCNF.named,List.mem_append]
    exact Or.inl (Or.inl (Or.inr inTop))
  have inNamed : [(a,true)]∈named D e x w m :=
    List.mem_append_left _ (List.mem_append_left _ inHistory)
  exact List.mem_map_of_mem (f := Std.Sat.CNF.Clause.relabel (HistoryCNF.numbering _ _ _)) inNamed

private def blankId (V : Machine) (x : Word) (w t : ℕ) (j : Fin (2*t+1)) :
    ClauseId (ParsimoniousCNF.verifierCNF V x w t) :=
  ⟨_,List.idxOf_lt_length_iff.mpr (blank_member V x w t j)⟩

private theorem emitted (V : Machine) (x : Word) (w t : ℕ) (j : Fin (2*t+1)) :
    (ParsimoniousCNF.verifierCNF V x w t)[blankId V x w t j]=[(blankTag V w t j,true)] :=
  List.getElem_idxOf _

/-- Each negative initial position selects a distinct literal and a distinct emitted clause. -/
def blankClauses (V : Machine) (x : Word) (w t : ℕ) :
    Fin (2*t+1) ↪ ClauseId (ParsimoniousCNF.verifierCNF V x w t) where
  toFun := blankId V x w t
  inj' := by
    intro i j eq
    have eq' := congrArg (ParsimoniousCNF.verifierCNF V x w t).get eq
    have rows := (emitted V x w t i).symm.trans (eq'.trans (emitted V x w t j))
    exact blank_injective V w t (congrArg Prod.fst (List.cons.inj rows).1)

/-- No behavioral assumption on the raw machine or the input. This is a minor of the
actual signed-pair interaction graph for every subdivision length. -/
def verifier_minor (V : Machine) (x : Word) (w t n : ℕ) :
    BipartiteMinor (Fin (2*t+1)) (Adjacent (microEnds (ParsimoniousCNF.verifierCNF V x w t) n)) :=
  clause_minor _ (blankClauses V x w t) (fun j => by
    change 0<(ParsimoniousCNF.verifierCNF V x w t)[blankId V x w t j].length
    rw [emitted]
    exact Nat.zero_lt_one) n

/-- For an orientable cellular embedding of K_(3,m), Euler's relation and at least
four sides per face imply the genus bound. The two combinatorial hypotheses are explicit. -/
theorem euler_bound (m g faces : ℕ) (euler : (3+m)+faces+2*g=3*m+2)
    (face_sides : 4*faces≤2*(3*m)) : m≤4*g+2 := by omega

theorem verifier_genus_arithmetic (t g faces : ℕ)
    (euler : (3+(2*t+1))+faces+2*g=3*(2*t+1)+2)
    (face_sides : 4*faces≤2*(3*(2*t+1))) : (t+1)/2≤g := by
  have bound := euler_bound (2*t+1) g faces euler face_sides
  omega

/-- Padding the cutoff of a one-transition accepting machine produces the same growing minor. -/
theorem padded_one_step (x : Word) (w t n : ℕ) :
    (∀ cert, (ParsimoniousCNF.alwaysYes.run (ParsimoniousCNF.alwaysYes.initial x cert) 1).control=.halt true) ∧
    Nonempty (BipartiteMinor (Fin (2*(t+1)+1))
      (Adjacent (microEnds (ParsimoniousCNF.verifierCNF ParsimoniousCNF.alwaysYes x w (t+1)) n))) :=
  ⟨fun _ => rfl,⟨verifier_minor _ _ _ _ _⟩⟩

end PhysicalPnp.IsingGenus
