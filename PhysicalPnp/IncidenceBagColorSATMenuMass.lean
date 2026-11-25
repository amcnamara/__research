import PhysicalPnp.IncidenceBagColorSATMenuDirect
import PhysicalPnp.IncidenceBagColorPoolRead

/-! Every occurrence supplies a separate output-carry triangle, and the
three reference anchors supply one additional triangle. The remaining
vertices are the opposite literals and one initial false carry per clause.
This fixes all three color-class cardinalities on every proper coloring
and the minimum possible size of a covering pool on a positive input. -/

namespace PhysicalPnp.IncidenceBag.Color.SAT.Menu.Mass

open Std.Sat

def tick (v j : Palette) : ℕ := if v=j then 1 else 0

def mass [Fintype α] (g : α→Palette) (j : Palette) := ∑i,tick (g i) j

private theorem change_names [Fintype α] [Fintype β] (e : α ≃ β) (g : β→Palette) (j : Palette) :
    mass (g ∘ e) j=mass g j := Equiv.sum_comp e (fun i=>tick (g i) j)

private theorem split [Fintype α] [Fintype β] (g : α ⊕ β→Palette) (j : Palette) :
    mass g j=mass (g ∘ Sum.inl) j+mass (g ∘ Sum.inr) j := by simp [mass,Fintype.sum_sum_type]

private theorem colors (x y z u v j : Palette) (fit : Fits x y z u v) :
    tick z j+tick u j+tick v j=1 := by
  obtain ⟨_,_,uv,uz,vz⟩:=fit
  have once : ∀ (a b c h : Fin 3),a≠b→a≠c→b≠c→tick c h+tick a h+tick b h=1 := by
    unfold tick
    decide +kernel
  exact once _ _ _ _ uv uz vz

/-- The extra carry at the start of every clause is forced to false.
The other local vertices partition into one three-color triangle per
literal, including repeated occurrences of the same name. -/
private theorem local_count (c : CNF.Clause (Fin n)) (a : Bits n) (g : Local c.length→Palette)
    (proper : Proper (rowLinks c) (Sum.elim (commonColor a) g)) (j : Palette) :
    mass g j=c.length+tick 0 j := by
  obtain ⟨start,_,safe,gates⟩:=(row_spec c _).mp proper
  have zero : ∀d : Palette,d≠1→d≠2→d=0:=by decide
  have first : g (.inl 0)=0:=zero _ start (safe 0)
  have one (i : Fin c.length) : tick (g (.inl i.succ)) j+
      (∑b : Fin 2,tick (g (.inr (i,b))) j)=1 := by
    rw [Fin.sum_univ_two]
    rw [←Nat.add_assoc]
    exact colors _ _ _ _ _ j (gates i)
  have total : (∑i : Fin c.length,(tick (g (.inl i.succ)) j+(∑b : Fin 2,tick (g (.inr (i,b))) j)))=c.length := by
    simp only [one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  rw [Finset.sum_add_distrib] at total
  rw [split]
  simp only [mass,Function.comp_apply,Fintype.sum_prod_type,Fin.sum_univ_succ (fun i=>tick (g (.inl i)) j),first]
  omega

private theorem bank_count (f : CNF (Fin n)) (a : Bits n) (g : Fin (bank f).fresh→Palette)
    (ok : Proper (bank f).wires (Sum.elim (commonColor a) g)) (j : Palette) :
    mass g j=occurrences f+f.length*tick 0 j := by
  induction f with
  | nil=>simp [bank,Panel.empty,mass,occurrences]
  | cons c cs ih=>
    let tag:=@finSumFinEquiv (row c).fresh (bank cs).fresh
    let left:=fun i : Fin (row c).fresh=>g (tag (.inl i))
    let right:=fun i : Fin (bank cs).fresh=>g (tag (.inr i))
    obtain ⟨l,r⟩:=(proper_append ..).mp ok
    have rp : Proper (rowLinks c) (Sum.elim (commonColor a) (left ∘ localNumber _)) := by
      convert (proper_rename ..).mp ((proper_rename ..).mp l) using 1
      funext u
      cases u <;> rfl
    have tail : Proper (bank cs).wires (Sum.elim (commonColor a) right) := by
      convert (proper_rename ..).mp r using 1
      funext u
      cases u <;> rfl
    have h₁:=local_count c a _ rp j
    have frontCount := (change_names (localNumber c.length) left j).symm.trans h₁
    have h₂:=ih right tail
    have both : mass g j=mass left j+mass right j := by
      rw [←change_names tag g j,split]; rfl
    rw [both,frontCount,h₂]
    change _=(c.length+occurrences cs)+(cs.length+1)*tick 0 j
    ring

private theorem common_count (a : Bits n) (j : Palette) :
    mass (commonColor a) j=1+n*(if j=2 then 0 else 1) := by
  have first : (∑q : Fin 3,tick q j)=1 := by
    fin_cases j <;> decide
  have pair (i : Fin n) : (∑b : Fin 2,tick (commonColor a (vertex i b)) j)=(if j=2 then 0 else 1) := by
    rw [Fin.sum_univ_two]
    fin_cases j <;> cases h:a i <;> simp [vertex,commonColor,bitColor,tick,h]
  rw [split]
  change (∑q : Fin 3,tick q j)+(∑p : Fin n×Fin 2,tick (commonColor a (vertex p.1 p.2)) j)=_
  rw [first,Fintype.sum_prod_type]; simp [pair]

def count (f : CNF (Fin n)) (j : Palette) :=
  1+occurrences f+n*(if j=2 then 0 else 1)+f.length*tick 0 j

private theorem counted (f : CNF (Fin n)) (a : Bits n) (g : Fin (compile f).sites→Palette)
    (good : Proper (compile f).edges g)
    (front : ∀u,g (number n _ (.inl u))=commonColor a u) (j : Palette) : mass g j=count f j := by
  let ext:=g ∘ number n (bank f).fresh
  have ok : Proper (allLinks f) ext:=(proper_rename ..).mp good
  have tail : Proper (bank f).wires (Sum.elim (commonColor a) (ext ∘ Sum.inr)) := by
    convert ((proper_append ..).mp ok).2 using 1
    funext u
    cases u with
    | inl q=>exact (front q).symm
    | inr q=>rfl
  have domain : mass g j=mass (ext ∘ Sum.inl) j+mass (ext ∘ Sum.inr) j := by
    rw [←change_names (number n _) g j]; exact split ext j
  rw [domain,show ext ∘ Sum.inl=commonColor a from funext front,common_count,bank_count _ _ _ tail]
  unfold count; omega

/-- Renaming the three observed anchor colors fixes the whole histogram. -/
theorem histogram (f : CNF (Fin n)) (g : Fin (compile f).sites→Palette)
    (ok : Proper (compile f).edges g) :
    ∃ e : Palette ≃ Palette,∀j,mass (e ∘ g) j=count f j := by
  let ext:=g ∘ number n (bank f).fresh
  have valid : Proper (allLinks f) ext:=(proper_rename ..).mp ok
  obtain ⟨e,a,fixed⟩:=normalize (ext ∘ Sum.inl) ((proper_rename ..).mp ((proper_append ..).mp valid).1)
  exact ⟨e,fun j=>counted f a _ (recolor e _ _ ok) (congrFun fixed) j⟩

private def readSites (H : Third.Sites n) (i : ℕ) := if h:i<n then decide (⟨i,h⟩∈H) else false

private theorem sites_eq (H : Third.Sites n) : sites (readSites H) n=H := by
  ext i
  simp [sites,readSites,i.isLt]

private theorem fiber_card [Fintype α] (g : α→Palette) (j : Palette) :
    (Finset.univ.filter (fun i=>g i=j)).card=mass g j := by
  exact Finset.card_filter _ _

/-- Every successful pool must include at least one site per occurrence
and one for the reference triangle, whatever rule supplied the pool. -/
theorem valid_size (f : CNF (Fin n)) (H : Third.Sites (compile f).sites)
    (valid : Third.Valid (compile f).edges Finset.univ H) :
    ∃ j : Palette,H.card=count f j := by
  obtain ⟨g,proper,view⟩:=color_of_valid (compile f) (readSites H) ((sites_eq H).symm ▸ valid)
  obtain ⟨e,freq⟩:=histogram f g proper
  have exactSet : H=Finset.univ.filter (fun i=> (e ∘ g) i=e 2) := by
    ext i
    simpa [readSites,i.isLt,Function.comp_apply] using (view i).symm
  exact ⟨e 2,by rw [exactSet,fiber_card,freq]⟩

theorem pool_lower (f : CNF (Fin n)) (H P : Third.Sites (compile f).sites) (sub : H⊆P)
    (valid : Third.Valid (compile f).edges Finset.univ H) : 1+occurrences f≤P.card := by
  obtain ⟨j,sized⟩:=valid_size f H valid
  apply le_trans _ (Finset.card_le_card sub)
  rw [sized,count]; omega

theorem model_mass (f : CNF (Fin n)) (a : Bits n) (sat : f.eval a=true) (j : Palette) :
    mass (fromModel f a) j=count f j :=
  counted f a _ (color_proper f a sat) (fun u=>by simp [fromModel]) j

theorem canonical_card (f : CNF (Fin n)) (a : Bits n) (sat : f.eval a=true) :
    (sites (colorClass (fromModel f a)) (compile f).sites).card=1+occurrences f := by
  have exactSet : sites (colorClass (fromModel f a)) (compile f).sites=
      Finset.univ.filter (fun i=>fromModel f a i=2) := by ext i; simp [sites,colorClass,i.isLt]
  rw [exactSet,fiber_card,model_mass _ _ sat]
  simp [count,tick]

/-- The minimum is attained on every satisfiable compiled formula. -/
theorem attained (f : CNF (Fin n)) (a : Bits n) (sat : f.eval a=true) :
    ∃ H : Third.Sites (compile f).sites,Third.Valid (compile f).edges Finset.univ H ∧ H.card=1+occurrences f :=
  ⟨_,class_valid _ _ (color_proper f a sat),canonical_card f a sat⟩

/-- These are precisely the possible full-class sizes. A common palette
permutation realizes each entry with any supplied satisfying assignment. -/
theorem spectrum (f : CNF (Fin n)) (r : ℕ) :
    (∃ H : Third.Sites (compile f).sites,Third.Valid (compile f).edges Finset.univ H ∧ H.card=r) ↔
      (∃a,f.eval a=true) ∧ ∃j : Palette,count f j=r := by
  constructor
  · rintro ⟨h,valid,eq⟩
    obtain ⟨g,ok,_⟩:=color_of_valid (compile f) (readSites h) ((sites_eq h).symm ▸ valid)
    obtain ⟨j,found⟩:=valid_size f h valid
    exact ⟨⟨_,decoded_model f g ok⟩,j,found.symm.trans eq⟩
  · rintro ⟨⟨a,sat⟩,j,rfl⟩
    let e:=Equiv.swap j (2 : Palette)
    let g:=fromModel f a
    let h:=sites (colorClass (e ∘ g)) (compile f).sites
    have valid:=class_valid _ _ (recolor e _ g (color_proper f a sat))
    have atTwo (v : Palette) : e v=2 ↔ v=j := by
      rw [←show e j=2 from Equiv.swap_apply_left ..,e.injective.eq_iff]
    have cells : h=Finset.univ.filter (fun i=>g i=j) := by
      ext i; simp [h,sites,colorClass,i.isLt,atTwo]
    exact ⟨h,valid,by rw [cells,fiber_card]; exact model_mass _ _ sat j⟩

theorem raw_lower (x : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse x=some p)
    (tips : List ℕ) (ok : PoolRead.Covered x tips) : 1+occurrences p.formula≤(PoolRead.clip (raw x).sites tips).card := by
  have board : raw x=compile p.formula := by simp [raw,parsed]
  unfold PoolRead.Covered at ok
  rw [board] at ok ⊢
  obtain ⟨h,sub,valid⟩:=ok
  exact pool_lower _ h _ sub valid

private theorem measures (s : Bits k) : (source s).length=2*k ∧ occurrences (source s)=3*k := by
  simpa only [source,List.length_finRange] using group_sizes (List.finRange k) s

/-- A valid third class has one of three possible sizes on the equal-length
raw files. The class containing the neutral anchor always has the smallest. -/
theorem matched_classes (s : Bits k) (H : Third.Sites (raw (file s)).sites)
    (valid : Third.Valid (raw (file s)).edges Finset.univ H) :
    H.card=3*k+1 ∨ H.card=4*k+1 ∨ H.card=6*k+1 := by
  have numbered (b : Board) (eq : b=compile (source s)) (h : Third.Sites b.sites)
      (ok : Third.Valid b.edges Finset.univ h) :
      h.card=3*k+1 ∨ h.card=4*k+1 ∨ h.card=6*k+1 := by
    subst b
    obtain ⟨j,size⟩:=valid_size _ h ok
    obtain ⟨m,l⟩:=measures s
    fin_cases j <;> simp [count,tick,m,l] at size <;> omega
  exact numbered _ (raw_board s) H valid

theorem covered_size (s : Bits k) (tips : List ℕ) (ok : PoolRead.Covered (file s) tips) :
    3*k+1≤(PoolRead.clip (raw (file s)).sites tips).card := by
  unfold PoolRead.Covered at ok
  rw [raw_board] at ok ⊢
  obtain ⟨h,subset,works⟩:=ok
  have minimum:=pool_lower _ _ _ subset works
  have found := (measures s).2
  omega

theorem small_pool_fails (s : Bits k) (tips : Work.Job (List ℕ))
    (small : (PoolRead.clip (raw (file s)).sites tips.value).card<3*k+1) :
    (PoolRead.run (file s) tips).value=false := by
  apply Bool.eq_false_iff.mpr
  exact fun yes=>Nat.not_lt_of_ge (covered_size s tips.value ((PoolRead.run_iff ..).mp yes)) small

private theorem public_eq (s : Bits k) : publicSet (file s)=installed s := by
  have width : ((source s).relabel Fin.val).length/2=k := by
    change ((source s).map (CNF.Clause.relabel Fin.val)).length/2=k
    rw [List.length_map,(measures s).1,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  rw [publicSet,file,HistoryCNF.parse_serialize]
  change installed (Vector.ofFn (signs ((source s).relabel Fin.val) (((source s).relabel Fin.val).length/2))).get=installed s
  rw [width,signs_read]
  apply congrArg installed
  funext i
  simp [Vector.get]

/-- Materialize an increasing list of distinct named sites from the raw
input and the public reader. -/
def publicTips (x : Word) : List ℕ :=
  let chosen:=publicSet x
  ((List.finRange (raw x).sites).filter (fun i=>decide (i.val∈chosen))).map Fin.val

private theorem list_card (x : Word) :
    (publicTips x).length=(PoolRead.clip (raw x).sites (publicTips x)).card := by
  let marks:=(List.finRange (raw x).sites).filter (fun i=>decide (i.val∈publicSet x))
  have unique : marks.Nodup:=(List.nodup_finRange _).filter _
  have numbered : marks.toFinset=PoolRead.clip (raw x).sites (publicTips x) := by
    ext i
    simp [marks,PoolRead.clip,publicTips]
    exact ⟨fun h=>⟨i,h,rfl⟩,fun ⟨_,h,e⟩=>e ▸ h⟩
  rw [←numbered,List.toFinset_card_of_nodup unique]
  exact List.length_map Fin.val

private theorem installed_clip (s : Bits k) :
    PoolRead.clip (compile (source s)).sites
      (((List.finRange (compile (source s)).sites).filter (fun i=>decide (i.val∈installed s))).map Fin.val)=
      sites (choice s) (compile (source s)).sites := by
  ext i
  have bound : i.val<3+13*k:=(source_sizes s).1 ▸ i.isLt
  simp [PoolRead.clip,installed]
  exact ⟨fun ⟨_,h,e⟩=>e ▸ h.2,fun h=>⟨i,⟨bound,h⟩,rfl⟩⟩

/-- The reader materializes an input-dependent list of exactly the minimum
size, with full coverage on the corresponding raw file. -/
theorem public_minimum (s : Bits k) :
    PoolRead.Covered (file s) (publicTips (file s)) ∧ (publicTips (file s)).length=3*k+1 := by
  rw [list_card]
  unfold PoolRead.Covered publicTips
  rw [public_eq,raw_board,installed_clip]
  have sat := (eval_iff s s).mpr rfl
  refine ⟨⟨_,Finset.Subset.rfl,class_valid _ _ (color_proper _ _ sat)⟩,?_⟩
  rw [choice,canonical_card _ _ sat,(measures s).2]
  omega

/-- The budget applies after the reader has inspected the whole raw word. -/
theorem budget_iff (s : Bits k) (r : ℕ) :
    (∃ tips : List ℕ,PoolRead.Covered (file s) tips ∧
      (PoolRead.clip (raw (file s)).sites tips).card≤r) ↔ 3*k+1≤r := by
  constructor
  · exact fun ⟨tips,ok,small⟩=>(covered_size s tips ok).trans small
  · intro enough
    obtain ⟨ok,size⟩:=public_minimum s
    exact ⟨_,ok,by rw [←list_card,size]; exact enough⟩

theorem hundred (s : Bits 100) : (raw (file s)).sites=1303 ∧
    (publicTips (file s)).length=301 ∧
    ∀ tips : Work.Job (List ℕ),(PoolRead.clip (raw (file s)).sites tips.value).card≤300 →
      (PoolRead.run (file s) tips).value=false := by
  refine ⟨(congrArg Board.sites (raw_board s)).trans (source_sizes s).1,(public_minimum s).2,?_⟩
  exact fun tips small=>small_pool_fails s tips (by omega)

end PhysicalPnp.IncidenceBag.Color.SAT.Menu.Mass
