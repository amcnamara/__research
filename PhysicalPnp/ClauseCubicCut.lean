import PhysicalPnp.ClauseQuadratic

/-! A regular cubic Boolean energy can be minimized by an ordinary cut.
Each cubic has one independent auxiliary bit. Positive cubics also add
their coefficient to each of three visible pairs before the pair sign
test. See Kolmogorov and Zabih, *What Energy Functions Can Be Minimized
via Graph Cuts?* (2004), https://doi.org/10.1109/TPAMI.2004.1262177. -/
namespace PhysicalPnp.ClauseCubicCut

open ClauseEnergyPolynomial (Terms Term bit mono evaluate collect coeff)
open ClauseQuadraticFlow (Item term value)
open private eval_append from_coeff mono_insert from PhysicalPnp.ClauseEnergyPolynomial
open private lower_value from PhysicalPnp.ClauseQuadratic

structure Triple (n : ℕ) where
  i : Fin n
  j : Fin n
  k : Fin n
  c : ℤ
  deriving DecidableEq, Repr

structure Model (n : ℕ) where
  base : Terms n
  triples : List (Triple n)
  deriving DecidableEq

def Triple.energy (t : Triple n) (x : Fin n→Bool) := t.c*bit (x t.i)*bit (x t.j)*bit (x t.k)

def energy (g : Model n) (x : Fin n→Bool) := evaluate x g.base+(g.triples.map (fun t=>t.energy x)).sum

def Triple.pairs (t : Triple n) : Terms n :=
  if 0<t.c then [({t.i,t.j},t.c),({t.i,t.k},t.c),({t.j,t.k},t.c)] else []

def adjusted (g : Model n) := collect (g.base++g.triples.flatMap Triple.pairs)

def recognize (g : Model n) := (adjusted g).all (fun t=>decide (ClauseQuadratic.good t))

/-- The auxiliary pays at thresholds one and two respectively for a positive
and a negative cubic. Tied minima may keep the auxiliary false. -/
def threshold (c : ℤ) : ℤ := if 0<c then 1 else 2

def pick (c : ℤ) (x y z : Bool) := decide (threshold c < bit x+bit y+bit z)

def transformed (c : ℤ) (x y z a : Bool) : ℤ :=
  (if 0<c then c*(bit x*bit y+bit x*bit z+bit y*bit z) else 0)+
    (c.natAbs : ℤ)*bit a*(threshold c-bit x-bit y-bit z)

theorem gadget_le (c : ℤ) (x y z a : Bool) : c*bit x*bit y*bit z≤transformed c x y z a := by
  by_cases pos : 0<c
  · have mag := Int.natCast_natAbs c
    rw [abs_of_pos pos] at mag
    cases x <;> cases y <;> cases z <;> cases a <;> simp [transformed,threshold,bit,pos,mag] <;> omega
  · have mag := Int.natCast_natAbs c
    rw [abs_of_nonpos (le_of_not_gt pos)] at mag
    cases x <;> cases y <;> cases z <;> cases a <;> simp [transformed,threshold,bit,pos,mag] <;> omega

theorem gadget_exact (c : ℤ) (x y z : Bool) :
    transformed c x y z (pick c x y z)=c*bit x*bit y*bit z := by
  by_cases pos : 0<c
  · have mag := Int.natCast_natAbs c
    rw [abs_of_pos pos] at mag
    cases x <;> cases y <;> cases z <;> norm_num [transformed,pick,threshold,bit,pos,mag]
    ring
  · have mag := Int.natCast_natAbs c
    rw [abs_of_nonpos (le_of_not_gt pos)] at mag
    cases x <;> cases y <;> cases z <;> norm_num [transformed,pick,threshold,bit,pos,mag]

def raiseItem (m : ℕ) : Item n→Item (n+m)
  | .constant c=>.constant c
  | .unary i c=>.unary (i.castAdd m) c
  | .pair i j w=>.pair (i.castAdd m) (j.castAdd m) w

def original (m : ℕ) (y : Fin (n+m)→Bool) (i : Fin n) := y (i.castAdd m)

def Triple.items (t : Triple n) (a : Fin m) : List (Item (n+m)) :=
  let z:=Fin.natAdd n a
  let w:=t.c.natAbs
  [.unary z ((w:ℤ)*threshold t.c),.pair z (t.i.castAdd m) w,.pair z (t.j.castAdd m) w,.pair z (t.k.castAdd m) w]

def array (g : Model n) : Vector (Triple n) g.triples.length := ⟨g.triples.toArray,by simp⟩

def items (g : Model n) : List (Item (n+g.triples.length)) :=
  let ts:=array g
  (adjusted g).map (fun t=>raiseItem g.triples.length (ClauseQuadratic.lower t.1 t.2)) ++
    (List.finRange g.triples.length).flatMap (fun i=>(ts.get i).items i)

def source (g : Model n) (y : Fin (n+g.triples.length)→Bool) := original g.triples.length y

def extend (g : Model n) (x : Fin n→Bool) : Fin (n+g.triples.length)→Bool :=
  let ts:=array g
  Fin.addCases x (fun i=>let t:=ts.get i; pick t.c (x t.i) (x t.j) (x t.k))

theorem projection (g : Model n) (x : Fin n→Bool) : source g (extend g x)=x := by
  funext i
  simp [source,original,extend]

private theorem pair_value (i j : Fin n) (x : Fin n→Bool) : mono {i,j} x=bit (x i)*bit (x j) := by
  cases h : x i <;> cases q : x j <;> simp [mono,bit,h,q]

private theorem local_value (t : Triple n) (a : Fin m) (y : Fin (n+m)→Bool) :
    evaluate (original m y) t.pairs+value (t.items a) y=
      transformed t.c (original m y t.i) (original m y t.j) (original m y t.k) (y (Fin.natAdd n a)) := by
  by_cases pos : 0<t.c <;>
    simp [Triple.pairs,Triple.items,transformed,pos,evaluate,pair_value,value,term,original] <;> ring

private theorem lower_exact (r : Term n) (valid : ClauseQuadratic.good r) (y : Fin (n+m)→Bool) :
    term y (raiseItem m (ClauseQuadratic.lower r.1 r.2))=r.2*mono r.1 (original m y) := by
  have preserve (q : Item n) : term y (raiseItem m q)=term (original m y) q := by cases q <;> rfl
  rw [preserve]
  exact lower_value _ _ valid _

private theorem residual (g : Model n) (ok : recognize g=true) (y : Fin (n+g.triples.length)→Bool) :
    value ((adjusted g).map (fun t=>raiseItem g.triples.length (ClauseQuadratic.lower t.1 t.2))) y=
    evaluate (source g y) g.base+evaluate (source g y) (g.triples.flatMap Triple.pairs) := by
  have each (l : Terms n) (good : ∀t∈l,ClauseQuadratic.good t) :
      value (l.map (fun t=>raiseItem g.triples.length (ClauseQuadratic.lower t.1 t.2))) y=evaluate (source g y) l := by
    induction l with
    | nil=>rfl
    | cons t l ih=>
      change _+_= _+_
      exact congrArg₂ (·+·) (lower_exact t (good t (.head _)) y) (ih (fun r hr=>good r (.tail _ hr)))
  rw [each _ (fun t ht=>of_decide_eq_true (List.all_eq_true.mp ok t ht))]
  exact (from_coeff _ _ (ClauseEnergyPolynomial.collect_coeff _) _).trans (eval_append ..)

private theorem array_read (g : Model n) (i : Fin g.triples.length) : (array g).get i=g.triples.get i := by
  simp [array,Vector.get,List.get_eq_getElem]

private theorem map_index (l : List α) (f : α→β) : (List.finRange l.length).map (fun i=>f (l.get i))=l.map f := by
  rw [←List.ofFn_eq_map]
  change List.ofFn (f ∘ l.get)=_
  rw [←List.map_ofFn,List.ofFn_get]

private theorem assembled (g : Model n) (ok : recognize g=true) (y : Fin (n+g.triples.length)→Bool) :
    value (items g) y=evaluate (source g y) g.base+
      ∑i : Fin g.triples.length, let t:=(array g).get i
        transformed t.c (source g y t.i) (source g y t.j) (source g y t.k) (y (Fin.natAdd n i)) := by
  let x:=source g y
  have pieces (l : List (Triple n)) : evaluate x (l.flatMap Triple.pairs)=(l.map fun t=>evaluate x t.pairs).sum := by
    induction l with
    | nil=>rfl
    | cons t l ih=>simp [eval_append,ih]
  have evalPieces : evaluate x (g.triples.flatMap Triple.pairs)=∑i : Fin g.triples.length,evaluate x ((array g).get i).pairs := by
    rw [pieces,←List.sum_ofFn,List.ofFn_eq_map]
    simp only [array_read]
    rw [map_index g.triples (fun t=>evaluate x t.pairs)]
  have gates (ls : List (Fin g.triples.length)) :
      value (ls.flatMap (fun i=>((array g).get i).items i)) y=(ls.map (fun i=>value (((array g).get i).items i) y)).sum := by
    induction ls with
    | nil=>rfl
    | cons i ls ih=>simp [value] at ih ⊢; exact ih
  have allGates := gates (List.finRange g.triples.length)
  rw [←List.ofFn_eq_map,List.sum_ofFn] at allGates
  have appendValue (l r : List (Item (n+g.triples.length))) : value (l++r) y=value l y+value r y := by simp [value]
  rw [items,appendValue,residual g ok,allGates,add_assoc]
  change _+ (evaluate x _+_)=_
  rw [evalPieces,←Finset.sum_add_distrib]
  exact congrArg (_+·) (Finset.sum_congr rfl (fun i _=>local_value ((array g).get i) i y))

private theorem summed_energy (g : Model n) (x : Fin n→Bool) :
    energy g x=evaluate x g.base+∑i : Fin g.triples.length,((array g).get i).energy x := by
  rw [energy,←List.sum_ofFn,List.ofFn_eq_map]
  simp only [array_read]
  rw [map_index g.triples (fun t=>t.energy x)]

theorem projection_le (g : Model n) (ok : recognize g=true) (y : Fin (n+g.triples.length)→Bool) :
    energy g (source g y)≤value (items g) y := by
  rw [assembled g ok,summed_energy]
  exact add_le_add_left (Finset.sum_le_sum (fun i _=>gadget_le ((array g).get i).c _ _ _ _)) _

theorem extension_exact (g : Model n) (ok : recognize g=true) (x : Fin n→Bool) :
    value (items g) (extend g x)=energy g x := by
  rw [assembled g ok,projection,summed_energy]
  exact congrArg (_+·) (Finset.sum_congr rfl (fun i _=>by simp [extend,Fin.addCases_right,gadget_exact,Triple.energy]))

def minimum (g : Model n) := source g (ClauseQuadraticFlow.minimum (items g))

theorem optimal (g : Model n) (ok : recognize g=true) (x : Fin n→Bool) : energy g (minimum g)≤energy g x :=
  (projection_le g ok _).trans ((ClauseQuadraticFlow.optimal _ (extend g x)).trans_eq (extension_exact g ok x))

end PhysicalPnp.ClauseCubicCut
