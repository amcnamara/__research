import SafeFindVisible

namespace SafeFind.Strip

abbrev Example := Ban × Word × ℕ × Word

def examples (a l : ℕ) (r : Bank) : List Example :=
  r.flatMap fun e => e.2.flatMap fun u => u.2.flatMap fun x =>
    (List.range l).map fun j => ((e.1,u.1),x,j,emit a l j x)

def keys (a : ℕ) (h : History) := h.map (fun b => (b,banKey a (names a) b))

def data (q : Query) :=
  let a := grid q.1.1
  let l := releases q.1.1
  (names a,chart a l q.1,(List.range l).map releaseKey,
   keys a q.2.1, keys a (candidates q.1.1),examples a l q.2.2.1)

def tape (q : Query) := serialize (q,data q)

def CheckedExample (a l : ℕ) (p : Source) (h : History) (b : Ban) (x : Word) (j : ℕ)
    (v : Word) :=
  j<l ∧ Trial p.1 h b.1 b.2 x ∧ Witness a l p h j v ∧ view a v = x ∧
  ¬ fires v (releaseKey j)

variable {a l s d : ℕ} {p : Source} {h : History} {r : Bank} {g : Graph}

theorem displayed (shape : Padding.Shape p) (lay : Layout p.1 a l) (ok : Ready s d p h r g)
    (z : Example) (mem : z ∈ examples a l r) :
    CheckedExample a l p h z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  obtain ⟨e,he,q⟩ := List.mem_flatMap.mp mem
  obtain ⟨u,hu,q⟩ := List.mem_flatMap.mp q
  obtain ⟨x,hx,q⟩ := List.mem_flatMap.mp q
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp q
  have lt := List.mem_range.mp hj
  have actual := ok.lists.actual _ he _ hu _ hx
  exact ⟨lt,actual,emitted shape lay ok.legal.1 actual.1 (.inl lt),
    emit_view lay.pos (actual.1.1.trans lay.square) _ _,fun f =>
      (one_omission lay lt lt).mp f rfl⟩

theorem all_present (shape : Padding.Shape p) (lay : Layout p.1 a l)
    (ok : Ready s d p h r g) {e : Edge} (pair : Full p.1 h e) (ink : Pattern)
    {j : ℕ} (hj : j<l) :
    ∃ xs : List Word, xs.length=s ∧ xs.Nodup ∧ (xs.map (emit a l j)).Nodup ∧
      ∀ x ∈ xs, ((e,ink),x,j,emit a l j x) ∈ examples a l r ∧
        CheckedExample a l p h (e,ink) x j (emit a l j x) := by
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp ((ok.lists.edges e).mpr pair)
  obtain ⟨u,hu,ui⟩ := List.mem_map.mp ((ok.lists.patterns _ hz).symm ▸
    mem_inks ink : ink ∈ z.2.map Prod.fst)
  have m (x : Word) (hx : x ∈ u.2) :
      ((e,ink),x,j,emit a l j x) ∈ examples a l r := by
    refine List.mem_flatMap.mpr ⟨_,hz,List.mem_flatMap.mpr ⟨_,hu,
      List.mem_flatMap.mpr ⟨_,hx,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,?_⟩⟩⟩⟩
    rw [eq,ui]
  have fresh := ok.lists.fresh _ hz _ hu
  have checked (x : Word) (hx : x ∈ u.2) := displayed shape lay ok _ (m _ hx)
  refine ⟨_,ok.lists.length _ hz _ hu,fresh,fresh.map_on ?_,fun x h => ⟨m _ h,checked _ h⟩⟩
  intro x hx y hy same
  have vx := (checked x hx).2.2.2.1
  change view a (emit a l j x) = x at vx
  rw [same] at vx
  exact vx.symm.trans (checked y hy).2.2.2.1

theorem examples.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Bank}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => examples (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Bank => examples p.1 p.2.1 p.2.2) := by
    unfold examples
    find_prog
  exact via3 examples localCode hx1 hx2 hx3

theorem keys.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → History}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => keys (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : ℕ × History => keys p.1 p.2) := by
    unfold keys
    find_prog
  exact via2 keys localCode hx1 hx2

theorem data.program {X : Type} [Wire X]
    {x1 : X → Query}
    (hx1 : Prog x1) :
    Prog (fun a => data (x1 a)) := by
  refine Prog.seq (g:=fun p : Query => data p) ?_ hx1
  unfold data
  find_prog

theorem tape_code : Prog tape := serialize.program (Prog.pair Prog.same (data.program Prog.same))

#print axioms tape_code
#print axioms all_present
end SafeFind.Strip
