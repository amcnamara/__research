import SafeFindRenderCost

namespace SafeFind.Print
open Strip

def book (a l : ℕ) (p : Source) (r : Bank) : List Example :=
  (examples a l r).map fun z => (z.1,z.2.1,z.2.2.1,expand a l p z.2.2.2)

def signs (a l : ℕ) (p : Source) (h : History) :=
  h.map fun b => (b,location a l p (banKey a (names a) b))

def exposed (q : Query) :=
  let p := q.1
  let a := grid p.1
  let l := releases p.1
  (q, names a, chart a l p, period a l p, helpers a l p,
   (List.range l).map (fun i => location a l p (releaseKey i)),
   (List.range p.1).map (fun i => location a l p (targetKey a i 1)),
   signs a l p q.2.1, signs a l p (candidates p.1), book a l p q.2.2.1)

def deliver (q : Query) := serialize (exposed q)

theorem book.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Source} {x4 : X → Bank}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => book (x1 a) (x2 a) (x3 a) (x4 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Source × Bank => book p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold book
    find_prog
  exact via4 book localCode hx1 hx2 hx3 hx4

theorem signs.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Source} {x4 : X → History}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => signs (x1 a) (x2 a) (x3 a) (x4 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Source × History => signs p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold signs
    find_prog
  exact via4 signs localCode hx1 hx2 hx3 hx4


theorem expose : Prog exposed := by
  unfold exposed
  find_prog

theorem deliver_code : Prog deliver := serialize.program expose

def Certified (a l : ℕ) (p : Source) (h : History) (b : Ban) (x : Word)
    (j : ℕ) (w : Word) :=
  j<l ∧ Trial p.1 h b.1 b.2 x ∧ Match a l p h j w ∧
    bit w (location a l p (releaseKey j))=false ∧ inspectTarget a l p w=x

def CertifiedBank (a l : ℕ) (p : Source) (h : History) (r : Bank) :=
  ∀ z∈book a l p r, Certified a l p h z.1 z.2.1 z.2.2.1 z.2.2.2

variable {a l s d : ℕ} {p : Source} {h : History} {r : Bank} {g : Graph}

theorem valid_book (shape : Padding.Shape p) (lay : Layout p.1 a l)
    (go : Ready s d p h r g) : CertifiedBank a l p h r := by
  intro z mem
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
  obtain ⟨e,he,f⟩ := List.mem_flatMap.mp hw
  obtain ⟨u,hu,f⟩ := List.mem_flatMap.mp f
  obtain ⟨x,hx,f⟩ := List.mem_flatMap.mp f
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp f
  have lt := List.mem_range.mp hj
  have trial := go.lists.actual _ he _ hu _ hx
  exact ⟨lt,trial,earlier_signed shape lay go.legal.1 lt trial.1⟩

theorem every_word (shape : Padding.Shape p) (lay : Layout p.1 a l)
    (go : Ready s d p h r g) {e : Edge} (pair : Full p.1 h e) (ink : Pattern)
    {j : ℕ} (hj : j<l) :
    ∃ xs : List Word, xs.length=s ∧ xs.Nodup ∧ (xs.map (earlier a l p j)).Nodup ∧
      ∀ x ∈ xs, ((e,ink),x,j,earlier a l p j x) ∈ book a l p r ∧
        Certified a l p h (e,ink) x j (earlier a l p j x) := by
  obtain ⟨xs,sz,fresh,_,all⟩ := all_present shape lay go pair ink hj
  have mem (x) (hx : x∈xs) : ((e,ink),x,j,earlier a l p j x) ∈ book a l p r :=
    List.mem_map.mpr ⟨_,(all _ hx).1,rfl⟩
  have ok x hx := valid_book shape lay go _ (mem x hx)
  refine ⟨_,sz,fresh,fresh.map_on ?_,fun x hx => ⟨mem x hx,ok x hx⟩⟩
  intro x hx y hy eq
  have read : inspectTarget a l p (earlier a l p j x)=x := (ok x hx).2.2.2.2
  rw [eq] at read
  exact read.symm.trans (ok y hy).2.2.2.2

#print axioms every_word
#print axioms deliver_code
end SafeFind.Print
