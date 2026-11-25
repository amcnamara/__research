import PhysicalPnp.IncidenceBagColorSATRaw
import PhysicalPnp.ClauseLocalBlocksPack

/-! A sequential emitter assigns absolute addresses as it walks the clauses.
Each clause is converted to an array once. It reads one indexed literal
per triangle and writes its numerical endpoints. It never renumbers earlier
or later clause records. The meter charges indexed operations, list cells,
fixed-size address arithmetic and copies in append. -/

namespace PhysicalPnp.IncidenceBag.Color.SAT.Emit

open Std.Sat

structure Segment where
  edges : Links ℕ
  work : ℕ

/-- Each template edge gets a conservative 32 indexed steps for both scalar
addresses, record construction and bookkeeping. -/
def atom (g : Links ℕ) : Segment := ⟨g,32*g.length+1⟩

def followed (a b : Segment) : Segment :=
  ⟨a.edges++b.edges,a.work+b.work+2*a.edges.length+3⟩

def sequence (parts : List Segment) : Segment := parts.foldr followed (atom [])

def series (f : Fin n→Segment) := sequence (List.ofFn f)

theorem sequence_edges (ps : List Segment) : (sequence ps).edges=(ps.map Segment.edges).flatten := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>change p.edges++(sequence ps).edges=p.edges++_; rw [ih]

theorem sequence_work (ps : List Segment) (cost len : ℕ)
    (bound : ∀p∈ps,p.work≤cost ∧ p.edges.length≤len) :
    (sequence ps).work≤1+ps.length*(cost+2*len+3) := by
  induction ps with
  | nil=>simp [sequence,atom]
  | cons p ps ih=>
    obtain ⟨hw,hl⟩:=bound p (by simp)
    have rec:=ih (fun q h=>bound q (by simp [h]))
    change p.work+(sequence ps).work+2*p.edges.length+3≤_
    rw [List.length_cons,Nat.succ_mul ps.length (cost+2*len+3)]
    omega

@[simp] theorem series_edges (f : Fin n→Segment) :
    (series f).edges=blocks (fun i=>(f i).edges) := by simp [series,sequence_edges,blocks,List.map_ofFn,Function.comp_def]

theorem series_work (f : Fin n→Segment) (cost len : ℕ) (bd : ∀i,(f i).work≤cost ∧ (f i).edges.length≤len) :
    (series f).work≤1+n*(cost+2*len+3) := by
  apply (sequence_work _ cost len ?_).trans (by rw [List.length_ofFn])
  intro p hp
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
  exact bd i

@[simp] theorem rename_append (f : α→β) (a b : Links α) : rename f (a++b)=rename f a++rename f b :=
  List.map_append

theorem rename_comp (f : α→β) (g : β→γ) (es : Links α) :
    rename g (rename f es)=rename (g ∘ f) es := by
  simp only [rename,List.map_map]
  rfl

theorem rename_blocks (f : α→β) (g : Fin n→Links α) : rename f (blocks g)=blocks (fun i=>rename f (g i)) := by
  simp [rename,blocks,List.map_flatten,List.map_ofFn,Function.comp_def]

def mount (off : ℕ) : Common n ⊕ Fin k→ℕ :=
  Sum.elim (fun a=>(commonNumber n a).val) (fun i=>off+i.val)

def addr (n k off : ℕ) : Site n k→ℕ := mount off ∘ Sum.map id (localNumber k)

def rails (n k off : ℕ) : Segment :=
  series (fun j : Fin (k+1)=>atom [(addr n k off (carry j),addr n k off (ref 2))])

def gates (off : ℕ) (v : Vector (Fin n×Bool) k) : Segment :=
  let atSite:=addr n k off
  series (fun j : Fin k=>atom (gadget (atSite (carry j.castSucc)) (atSite (.inl (literal (v.get j))))
    (atSite (carry j.succ)) (atSite (aux j 0)) (atSite (aux j 1))))

def localPart (off : ℕ) (v : Vector (Fin n×Bool) k) : Segment :=
  let atSite:=addr n k off
  followed (atom [(atSite (carry 0),atSite (ref 1)),(atSite (carry (Fin.last k)),atSite (ref 0))])
    (followed (rails n k off) (gates off v))

def array (c : CNF.Clause (Fin n)) : Vector (Fin n×Bool) c.length := ⟨c.toArray,by simp⟩

theorem part_edges (off : ℕ) (c : CNF.Clause (Fin n)) :
    (localPart off (array c)).edges=rename (mount off) (row c).wires := by
  simp only [localPart,followed,atom,rails,gates,series_edges,row,rename_comp,rowLinks,rename_append,
    rename_blocks,cell,addr]
  congr 1

theorem part_work (off : ℕ) (v : Vector (Fin n×Bool) k) :
    (localPart off v).work≤240*(k+1) := by
  have r : (rails n k off).work≤1+(k+1)*(33+2*1+3) :=
    series_work _ 33 1 (fun _=>⟨le_refl _,le_refl _⟩)
  have g : (gates off v).work≤1+k*(161+2*5+3) :=
    series_work _ 161 5 (fun _=>⟨le_refl _,le_refl _⟩)
  have len : (rails n k off).edges.length=k+1 := by
    rw [rails,series_edges,blocks_length _ 1 (fun _=>rfl),Nat.mul_one]
  change 65+((rails n k off).work+(gates off v).work+2*(rails n k off).edges.length+3)+2*2+3≤_
  omega

/-- The allocation cursor is threaded from left to right, so each emitted
edge has its final address as soon as the corresponding clause is read. -/
structure Chunk extends Segment where
  next : ℕ

def rows (off : ℕ) : CNF (Fin n)→Chunk
  | []=>⟨atom [],off⟩
  | c::cs=>
    let v:=array c
    let r:=localPart off v
    let t:=rows (off+(1+3*v.size)) cs
    ⟨⟨r.edges++t.edges,r.work+t.work+2*r.edges.length+4*v.size+10⟩,t.next⟩

private theorem rebase (P Q : Panel (Common n)) (off : ℕ) :
    rename (mount off) (P.join Q).wires =
      rename (mount off) P.wires ++ rename (mount (off+P.fresh)) Q.wires := by
  rw [Panel.join,rename_append,rename_comp,rename_comp]
  congr 1
  · congr 1
    funext u
    cases u <;> rfl
  · congr 1
    funext u
    cases u with
    | inl i=>rfl
    | inr i=>change off+(P.fresh+i.val)=off+P.fresh+i.val; omega

theorem rows_exact (f : CNF (Fin n)) (off : ℕ) :
    (rows off f).next=off+(bank f).fresh ∧
    (rows off f).edges=rename (mount off) (bank f).wires := by
  induction f generalizing off with
  | nil=>exact ⟨rfl,rfl⟩
  | cons c cs ih=>
    obtain ⟨end_,links⟩:=ih (off+(1+3*c.length))
    have size:=(row_sizes c).1
    change (rows (off+(1+3*(array c).size)) cs).next=_ ∧ _
    have vec : (array c).size=c.length:=rfl
    rw [vec,end_]
    constructor
    · change _=off+((row c).fresh+(bank cs).fresh); omega
    · change (localPart off (array c)).edges++(rows (off+(1+3*(array c).size)) cs).edges=_
      rw [vec,part_edges,links,bank,rebase,←size]

theorem rows_work (f : CNF (Fin n)) (off : ℕ) : (rows off f).work≤1+300*(occurrences f+f.length) := by
  induction f generalizing off with
  | nil=>exact Nat.le_refl _
  | cons c cs ih=>
    have part:=part_work off (array c)
    have len : (localPart off (array c)).edges.length=3+6*c.length := by
      rw [part_edges,rename,List.length_map,(row_sizes c).2]
    have rest:=ih (off+(1+3*(array c).size))
    change (localPart off (array c)).work+(rows (off+(1+3*(array c).size)) cs).work+
      2*(localPart off (array c)).edges.length+4*(array c).size+10≤1+300*((c.length+occurrences cs)+(cs.length+1))
    change (localPart off (array c)).work≤240*(c.length+1) at part
    change (localPart off (array c)).work+(rows (off+(1+3*(array c).size)) cs).work+
      2*(localPart off (array c)).edges.length+4*c.length+10≤_
    omega

end PhysicalPnp.IncidenceBag.Color.SAT.Emit
