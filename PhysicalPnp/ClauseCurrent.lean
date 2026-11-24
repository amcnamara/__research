import PhysicalPnp.ClauseMatchedPairs
import Mathlib.Data.Fin.VecNotation

/-! A two-component current over the Klein four group on each edge of a
cubic graph. Kirchhoff conservation is independent of orientation in
characteristic two. Nonzero currents are precisely three edge colours.
The physical sites carry complemented components, so the prohibited zero
current is a single `true,true` pair. Holyer's decision complexity comparison
is <https://doi.org/10.1137/0210055> (1981). -/
namespace PhysicalPnp.ClauseCurrent

open ClauseMatchedPairs (Board parity obey safe)

abbrev Current := Bool × Bool
def off : Current := (false,false)
def add (a b : Current) : Current := (a.1 ^^ b.1,a.2 ^^ b.2)

theorem cancel (a b : Current) : add a (add a b)=b := by revert a b; decide +kernel
theorem add_comm (a b : Current) : add a b=add b a := by revert a b; decide +kernel

def colour (i : Fin 3) : Current := ![(false,true),(true,false),(true,true)] i
def index (a : Current) : Fin 3 := if a.1 then (if a.2 then 2 else 1) else 0

@[simp] theorem colour_nz (i : Fin 3) : colour i≠off := by revert i; decide +kernel
@[simp] theorem index_colour (i : Fin 3) : index (colour i)=i := by revert i; decide +kernel
theorem colour_index (a : Current) (nz : a≠off) : colour (index a)=a := by revert a; decide +kernel

/-- At every trivalent junction, the three nonzero currents add to zero
exactly when all three colours occur. -/
theorem local_iff (a b c : Fin 3) :
    add (colour a) (colour b)=colour c ↔ a≠b ∧ b≠c ∧ c≠a := by
  revert a b c; decide +kernel

abbrev Corners (E : Type*) := E × E × E

/-- `vertices` lists the three incident edge labels at each vertex.
For an ordinary cubic graph each edge label occurs twice. The algebraic
correspondence also covers arbitrary lists of trivalent junctions. -/
structure Incidence (E : Type*) where
  edges : List E
  allEdges : ∀e,e∈edges
  vertices : List (Corners E)

def Conserves (I : Incidence E) (J : E→Current) : Prop :=
  (∀e,J e≠off) ∧ ∀v∈I.vertices,add (J v.1) (J v.2.1)=J v.2.2

def Tait (I : Incidence E) (f : E→Fin 3) : Prop :=
  ∀v∈I.vertices,f v.1≠f v.2.1 ∧ f v.2.1≠f v.2.2 ∧ f v.2.2≠f v.1

theorem colouring_iff (I : Incidence E) (f : E→Fin 3) :
    Conserves I (colour ∘ f) ↔ Tait I f := by
  exact ⟨fun h v mem=>(local_iff ..).mp (h.2 v mem),
    fun h=>⟨fun e=>colour_nz _,fun v mem=>(local_iff ..).mpr (h v mem)⟩⟩

def component (a : Current) (b : Bool) := if b then a.2 else a.1

def emit (J : E→Current) (site : E×Bool) := !component (J site.1) site.2
def read (x : (E×Bool)→Bool) (e : E) : Current := (!(x (e,false)),!(x (e,true)))

@[simp] theorem read_emit (J : E→Current) : read (emit J)=J := by
  funext e
  simp [read,emit,component]

@[simp] theorem emit_read (x : E×Bool→Bool) : emit (read x)=x := by
  funext ⟨e,b⟩
  cases b <;> simp [read,emit,component]

def row (v : Corners E) (b : Bool) : ClauseMatchedPairs.Equation (E×Bool) :=
  ([(v.1,b),(v.2.1,b),(v.2.2,b)],true)

def board (I : Incidence E) : Board (E×Bool) where
  equations := I.vertices.flatMap fun v=>[row v false,row v true]
  sensors := I.edges.map fun e=>((e,false),(e,true))

private theorem row_law (a b c : Current) :
    (((!a.1) ^^ ((!b.1) ^^ (!c.1)))=true ∧ ((!a.2) ^^ ((!b.2) ^^ (!c.2)))=true) ↔ add a b=c := by
  revert a b c; decide +kernel

private theorem sensor_law (a : Current) : safe (!a.1) (!a.2) ↔ a≠off := by
  unfold safe; revert a; decide +kernel

theorem board_iff (I : Incidence E) (J : E→Current) :
    (board I).Accepts (emit J) ↔ Conserves I J := by
  simp only [Board.Accepts,board,List.forall_mem_flatMap,List.forall_mem_cons,List.not_mem_nil,
    false_implies,forall_const,and_true,true_and,List.forall_mem_map,row,obey,parity,
    List.foldr_cons,List.foldr_nil,Bool.xor_false,emit,component,Bool.false_eq_true,if_false,
    if_true,row_law,sensor_law,I.allEdges,true_implies,Conserves,and_comm]

theorem check_iff (I : Incidence E) (x : (E×Bool)→Bool) :
    (board I).check x=true ↔ Conserves I (read x) := by
  rw [Board.check_iff,← board_iff,emit_read]

/-- Every allowed physical pattern corresponds to exactly one labelled Tait
colouring, whose inverse independently writes the two bits at each site. -/
def colourEquiv (I : Incidence E) : {x // (board I).Accepts x} ≃ {f // Tait I f} where
  toFun x :=
    let J := read x.val
    have h : Conserves I J := (board_iff I J).mp (by simpa [J] using x.property)
    have rev : colour ∘ (index ∘ J)=J := funext fun e=>colour_index _ (h.1 e)
    ⟨index ∘ J,(colouring_iff I _).mp (rev.symm ▸ h)⟩
  invFun f := ⟨emit (colour ∘ f.val),(board_iff ..).mpr ((colouring_iff I _).mpr f.property)⟩
  left_inv x := by
    apply Subtype.ext
    have h := (check_iff I x.val).mp ((Board.check_iff ..).mpr x.property)
    have rev : colour ∘ (index ∘ read x.val)=read x.val := funext fun e=>colour_index _ (h.1 e)
    exact (congrArg emit rev).trans (emit_read x.val)
  right_inv f := by
    apply Subtype.ext
    simp [Function.comp_def]

theorem counts (I : Incidence E) : (board I).equations.length=2*I.vertices.length ∧
    (board I).sensors.length=I.edges.length := by
  refine ⟨?_,by simp [board]⟩
  change (I.vertices.flatMap _).length=_
  induction I.vertices with
  | nil => simp
  | cons v vs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *; omega

end PhysicalPnp.ClauseCurrent
