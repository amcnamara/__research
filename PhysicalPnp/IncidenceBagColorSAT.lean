import PhysicalPnp.IncidenceBagColorSATClause

/-! Every signed CNF becomes an explicit graph with a common reference
triangle and two opposite literal vertices per variable. Each clause owns
the private vertices of its carry chain. The graph construction has no
formula-width or satisfiability promise. -/

namespace PhysicalPnp.IncidenceBag.Color.SAT

open Std.Sat

def vertex (i : Fin n) (b : Fin 2) : Common n := Sum.inr (i,b)
def anchor (c : Palette) : Common n := Sum.inl c

def frame (n : ℕ) : Links (Common n) :=
  [(anchor 0,anchor 1),(anchor 0,anchor 2),(anchor 1,anchor 2)] ++
    blocks (fun i=>[(vertex i 0,vertex i 1),(vertex i 0,anchor 2),(vertex i 1,anchor 2)])

theorem frame_iff (c : Common n→Palette) : Proper (frame n) c ↔
    (c (anchor 0)≠c (anchor 1) ∧ c (anchor 0)≠c (anchor 2) ∧ c (anchor 1)≠c (anchor 2)) ∧
    ∀i,c (vertex i 0)≠c (vertex i 1) ∧ c (vertex i 0)≠c (anchor 2) ∧ c (vertex i 1)≠c (anchor 2) := by
  simp only [frame,proper_append,proper_blocks]
  simp [Proper]

theorem frame_model (a : Bits n) : Proper (frame n) (commonColor a) := by
  apply (frame_iff ..).mpr
  refine ⟨by change (0 : Palette)≠1 ∧ (0 : Palette)≠2 ∧ (1 : Palette)≠2; decide,fun i=>?_⟩
  cases hi:a i <;> simp [vertex,anchor,commonColor,hi,bitColor]

theorem recolor (e : Palette ≃ Palette) (g : Links α) (h : α→Palette) (proper : Proper g h) :
    Proper g (e ∘ h) := fun r hr equal=>proper r hr (e.injective equal)

theorem normalize (p : Common n→Palette) (good : Proper (frame n) p) :
    ∃ (e : Palette ≃ Palette) (a : Bits n),e ∘ p=commonColor a := by
  obtain ⟨⟨f01,f02,f12⟩,bits⟩:=(frame_iff ..).mp good
  let named : Palette→Palette:=p ∘ anchor
  have inj : Function.Injective named := by
    intro i j h
    change p (anchor i)=p (anchor j) at h
    fin_cases i <;> fin_cases j <;> simp_all
  let key:=Equiv.ofBijective named ⟨inj,Finite.surjective_of_injective inj⟩
  let e:=key.symm
  have fixed (i : Palette) : e (p (anchor i))=i:=key.symm_apply_apply i
  let norm:=e ∘ p
  have ok:=(frame_iff ..).mp (recolor e _ p good)
  let a : Bits n:=fun i=>decide (norm (vertex i 1)=1)
  refine ⟨e,a,?_⟩
  funext u
  cases u with
  | inl q=>exact fixed q
  | inr u=>
    obtain ⟨i,j⟩:=u
    have p₂ : norm (anchor 2)=2:=fixed 2
    have bits := ok.2 i
    change norm _≠norm _ ∧ norm _≠norm _ ∧ norm _≠norm _ at bits
    rw [p₂] at bits
    have two : ∀u v : Palette,u≠v→u≠2→v≠2→(u=0 ∧ v=1) ∨ (u=1 ∧ v=0):=by decide
    have alts:=two _ _ bits.1 bits.2.1 bits.2.2
    change norm (vertex i j)=_
    fin_cases j <;> obtain ⟨h₀,h₁⟩|⟨h₀,h₁⟩:=alts <;> simp [commonColor,bitColor,a,h₀,h₁]

def bank : CNF (Fin n)→Panel (Common n)
  | []=>Panel.empty _
  | c::cs=>(row c).join (bank cs)

theorem bank_iff (f : CNF (Fin n)) (a : Bits n) :
    (bank f).Admits (commonColor a) ↔ f.eval a=true := by
  induction f with
  | nil=>simp [bank,CNF.eval]
  | cons c cs ih=>rw [bank,join_admits,row_iff,ih]; simp [CNF.eval]

def allLinks (f : CNF (Fin n)) : Links (Common n ⊕ Fin (bank f).fresh) :=
  rename Sum.inl (frame n) ++ (bank f).wires

theorem admits_iff (f : CNF (Fin n)) :
    (∃c,Proper (allLinks f) c) ↔ ∃a,f.eval a=true := by
  constructor
  · rintro ⟨c,good⟩
    obtain ⟨public,private_⟩:=(proper_append ..).mp good
    obtain ⟨e,a,fixed⟩:=normalize (c ∘ Sum.inl) ((proper_rename ..).mp public)
    refine ⟨a,(bank_iff ..).mp ⟨e ∘ c ∘ Sum.inr,?_⟩⟩
    convert recolor e _ c private_ using 1
    funext u
    cases u with
    | inl i=>exact (congrFun fixed i).symm
    | inr i=>rfl
  · rintro ⟨a,yes⟩
    obtain ⟨h,valid⟩:=(bank_iff ..).mpr yes
    exact ⟨Sum.elim (commonColor a) h,(proper_append ..).mpr
      ⟨(proper_rename ..).mpr (frame_model a),valid⟩⟩

def commonNumber (n : ℕ) : Common n ≃ Fin (3+n*2) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

def number (n k : ℕ) : (Common n ⊕ Fin k) ≃ Fin (3+n*2+k) :=
  (Equiv.sumCongr (commonNumber n) (Equiv.refl _)).trans finSumFinEquiv

structure Board where
  sites : ℕ
  edges : Edges sites

def compile (f : CNF (Fin n)) : Board :=
  ⟨3+n*2+(bank f).fresh,rename (number n _) (allLinks f)⟩

def Board.Three (B : Board) := Colorable B.edges 3 (fun _=>true)

theorem all_vertices (g : Edges n) : Colorable g 3 (fun _=>true) ↔ ∃c,Proper g c :=
  ⟨fun ⟨c,h⟩=>⟨fun i=>c i rfl,fun e he=>h e he rfl rfl⟩,
   fun ⟨c,h⟩=>⟨fun i _=>c i,fun e he _ _=>h e he⟩⟩

theorem compile_iff (f : CNF (Fin n)) : (compile f).Three ↔ ∃a,f.eval a=true := by
  rw [Board.Three,all_vertices,←admits_iff]
  constructor
  · rintro ⟨c,valid⟩
    exact ⟨_,(proper_rename ..).mp valid⟩
  · rintro ⟨c,valid⟩
    refine ⟨c ∘ (number ..).symm,(proper_rename ..).mpr ?_⟩
    convert valid using 1
    funext i
    simp [Function.comp_def]

def occurrences (f : CNF α) : ℕ := (f.map List.length).sum

theorem bank_sizes (f : CNF (Fin n)) :
    (bank f).fresh=f.length+3*occurrences f ∧ (bank f).wires.length=3*f.length+6*occurrences f := by
  induction f with
  | nil=>exact ⟨rfl,rfl⟩
  | cons c cs ih=>
    obtain ⟨a,b⟩:=row_sizes c
    simp only [bank,Panel.join,List.length_append,rename,List.length_map,List.length_cons]
    change _=cs.length+1+3*(c.length+occurrences cs) ∧ _=3*(cs.length+1)+6*(c.length+occurrences cs)
    omega

theorem sizes (f : CNF (Fin n)) :
    (compile f).sites=3+2*n+f.length+3*occurrences f ∧
    (compile f).edges.length=3+3*n+3*f.length+6*occurrences f := by
  obtain ⟨a,b⟩:=bank_sizes f
  have frameSize : (frame n).length=3+3*n := by
    simp only [frame,List.length_append,List.length_cons,List.length_nil]
    rw [blocks_length _ 3 (fun _=>rfl)]
    omega
  simp only [compile,allLinks,rename,List.length_map,List.length_append,frameSize]
  omega

end PhysicalPnp.IncidenceBag.Color.SAT
