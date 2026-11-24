import PhysicalPnp.ClauseSyndromeAxis
import PhysicalPnp.SignedCutFlowSolver
import Mathlib.Logic.Equiv.Fin.Basic

/-! An explicit unit-record minimum-cut test for an injection from requested
coordinates into cells. A multiplicity of d on each permitted middle arc is
sufficient when there are d requested coordinates. -/
namespace PhysicalPnp.ClauseSyndrome.Axis.Flow

open SignedCutFlow (Digraph Side cap cross)

def vertices (d m : ℕ) := 2+(d+m)
def edges (d m : ℕ) := d+(m+(d*m)*d)
abbrev V (d m : ℕ) := Fin 2 ⊕ (Fin d ⊕ Fin m)
abbrev E (d m : ℕ) := Fin d ⊕ (Fin m ⊕ ((Fin d×Fin m)×Fin d))

def vIndex (d m : ℕ) : V d m ≃ Fin (vertices d m) :=
  ((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv

def eIndex (d m : ℕ) : E d m ≃ Fin (edges d m) :=
  ((Equiv.refl _).sumCongr (((Equiv.refl _).sumCongr
    ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans finSumFinEquiv)).trans finSumFinEquiv

def src (d m : ℕ) := vIndex d m (.inl 0)
def dst (d m : ℕ) := vIndex d m (.inl 1)
def row (m : ℕ) (i : Fin d) := vIndex d m (.inr (.inl i))
def col (d : ℕ) (j : Fin m) := vIndex d m (.inr (.inr j))

theorem distinct (d m : ℕ) : src d m≠dst d m := fun h=>(by decide : (0 : Fin 2)≠1)
  (Sum.inl.inj ((vIndex d m).injective h))

def record (link : Fin d→Fin m→Bool) : E d m→Fin (vertices d m)×Fin (vertices d m)
  | .inl i=>(src d m,row m i)
  | .inr (.inl j)=>(col d j,dst d m)
  | .inr (.inr ((i,j),_))=>(row m i,if link i j then col d j else row m i)

def graph (link : Fin d→Fin m→Bool) : Digraph (vertices d m) (edges d m) :=
  ⟨fun e=>(record link ((eIndex d m).symm e)).1,fun e=>(record link ((eIndex d m).symm e)).2⟩

def select (q : Fin a→Bool) : Finset (Fin a) := Finset.univ.filter (fun i=>q i=true)
def cone (link : Fin d→Fin m→Bool) (S : Finset (Fin d)) :=
  S.biUnion (fun i=>select (link i))

def crossing (link : Fin d→Fin m→Bool) (R : Finset (Fin d)) (C : Finset (Fin m)) :=
  ∑ i : Fin d,∑j : Fin m, if i∈R ∧ j∉C ∧ link i j=true then d else 0

def off (p : Fin d→Bool) := ∑i, if p i then 0 else 1

private theorem complement_count (p : Fin d→Bool) : off p+(select p).card=d := by
  rw [select,Finset.card_filter,off,←Finset.sum_add_distrib]
  calc _ = ∑_i : Fin d, (1:ℕ) := Finset.sum_congr rfl (fun i _=>by cases p i <;> rfl)
       _ = _ := by simp

theorem capacity (link : Fin d→Fin m→Bool) (q : Side (vertices d m))
    (source : q (src d m)=true) (sink : q (dst d m)=false) :
    cap (graph link) q = off (q∘row m) + (select (q∘col d)).card +
      crossing link (select (q∘row m)) (select (q∘col d)) := by
  have first (i : Fin d) : cross (q (src d m)) (q (row m i)) =
      (if q (row m i) then 0 else 1) := by rw [source]; cases q (row m i) <;> rfl
  have last (j : Fin m) : cross (q (col d j)) (q (dst d m)) =
      (if q (col d j) then 1 else 0) := by rw [sink]; cases q (col d j) <;> rfl
  have middle (i : Fin d) (j : Fin m) :
      (∑_ : Fin d, cross (q (row m i)) (q (if link i j then col d j else row m i)))=
        if q (row m i)=true ∧ ¬q (col d j)=true ∧ link i j=true then d else 0 := by
    cases a : q (row m i) <;> cases b : q (col d j) <;> cases h : link i j <;> simp [a,b,h,cross]
  rw [cap,←(eIndex d m).sum_comp]
  simp only [graph,Equiv.symm_apply_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,record,first,last,middle]
  simp only [off,select,Finset.card_filter,Function.comp_apply,crossing,Finset.mem_filter,Finset.mem_univ,true_and]
  omega

def cut (R : Finset (Fin d)) (C : Finset (Fin m)) (v : Fin (vertices d m)) : Bool :=
  match (vIndex d m).symm v with
  | .inl j=>decide (j.val=0)
  | .inr (.inl i)=>decide (i∈R)
  | .inr (.inr j)=>decide (j∈C)

@[simp] theorem cut_src (R : Finset (Fin d)) (C : Finset (Fin m)) : cut R C (src d m)=true := by simp [cut,src]
@[simp] theorem cut_dst (R : Finset (Fin d)) (C : Finset (Fin m)) : cut R C (dst d m)=false := by simp [cut,dst]
@[simp] theorem cut_rows (R : Finset (Fin d)) (C : Finset (Fin m)) : select (cut R C∘row m)=R := by
  ext i; simp [cut,row,select]
@[simp] theorem cut_cols (R : Finset (Fin d)) (C : Finset (Fin m)) : select (cut R C∘col d)=C := by
  ext i; simp [cut,col,select]

theorem closed_cost (link : Fin d→Fin m→Bool) (R : Finset (Fin d)) : crossing link R (cone link R)=0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  apply if_neg
  rintro ⟨ri,out,yes⟩
  exact out (Finset.mem_biUnion.mpr ⟨i,ri,by simpa [select] using yes⟩)

theorem open_cost (link : Fin d→Fin m→Bool) (R : Finset (Fin d)) (C : Finset (Fin m))
    (open_ : ¬cone link R⊆C) : d≤crossing link R C := by
  obtain ⟨j,near,far⟩ := Finset.not_subset.mp open_
  obtain ⟨i,ri,edge⟩ := Finset.mem_biUnion.mp near
  have h : i∈R ∧ j∉C ∧ link i j=true := ⟨ri,far,by simpa [select] using edge⟩
  let cost := fun (i : Fin d) (j : Fin m)=>if i∈R ∧ j∉C ∧ link i j=true then d else 0
  calc d = cost i j := (if_pos h).symm
       _ ≤ ∑a,cost i a := Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ _)
       _ ≤ crossing link R C := Finset.single_le_sum (f:=fun p=>∑a,cost p a)
         (fun _ _=>Nat.zero_le _) (Finset.mem_univ _)

def report (link : Fin d→Fin m→Bool) := SignedCutFlow.solve (graph link) (src d m) (dst d m)
def test (link : Fin d→Fin m→Bool) := decide (d≤(report link).value)

theorem test_iff (link : Fin d→Fin m→Bool) : test link=true ↔
    ∀R : Finset (Fin d), R.card≤(cone link R).card := by
  let out := report link
  have cert := (SignedCutFlow.solve_spec (graph link) (src d m) (dst d m) (distinct d m)).1
  change _ ↔ _
  rw [test,decide_eq_true_eq]
  constructor
  · intro full R
    let C := cone link R
    let q := cut R C
    have mincut := SignedCutFlow.minimum_cut (graph link) _ _ (distinct d m) q (cut_src ..) (cut_dst ..)
    rw [cert.tight,capacity link q (cut_src ..) (cut_dst ..)] at mincut
    have sides := complement_count (q∘row m)
    simp only [q,cut_cols,cut_rows,C,closed_cost,Nat.add_zero] at mincut sides
    change d≤(SignedCutFlow.solve (graph link) (src d m) (dst d m)).value at full
    omega
  · intro hall
    let R := select (out.side ∘ row m)
    let C := select (out.side ∘ col d)
    have cost : out.value=off (out.side∘row m)+C.card+crossing link R C :=
      cert.tight.symm.trans (capacity link out.side cert.source cert.sink)
    have total : off (out.side∘row m)+R.card=d := complement_count _
    change d≤out.value
    by_cases clean : cone link R⊆C
    · have need := (hall R).trans (Finset.card_le_card clean)
      omega
    · have danger := open_cost link R C clean
      omega

theorem probes (link : Fin d→Fin m→Bool) :
    (report link).edgeProbes+(report link).pathProbes≤
      (edges d m+1)*(vertices d m*edges d m)+edges d m*(edges d m*edges d m) :=
  SignedCutFlow.probe_bound _ _ _ (distinct d m)

end PhysicalPnp.ClauseSyndrome.Axis.Flow
