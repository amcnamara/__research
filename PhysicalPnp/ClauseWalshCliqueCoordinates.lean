import PhysicalPnp.ClauseWalshClique
import Mathlib.Data.Finset.Prod

/-! Numbering equivalence between public nonconstant characters and the edges
of a complete graph on one additional reference site. -/

namespace PhysicalPnp.ClauseWalshClique

open IsingPatchNetwork (Increasing)
open ClauseWalsh (parity)

def spoke (i : Fin n) : Increasing (n+1) := ⟨(0,i.succ),Fin.succ_pos _⟩
def internal (e : Increasing n) : Increasing (n+1) := ⟨(e.val.1.succ,e.val.2.succ),Fin.succ_lt_succ_iff.mpr e.property⟩

theorem edge_cases (e : Increasing (n+1)) :
    (∃ i,e=spoke i) ∨ ∃ p,e=internal p := by
  obtain ⟨⟨u,v⟩,h⟩ := e
  cases u using Fin.cases with
  | zero =>
    cases v using Fin.cases with
    | zero => exact (lt_irrefl _ h).elim
    | succ j => exact .inl ⟨j,rfl⟩
  | succ i =>
    cases v using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ h).elim
    | succ j => exact .inr ⟨⟨(i,j),Fin.succ_lt_succ_iff.mp h⟩,rfl⟩

def support (e : Increasing (n+1)) : Finset (Fin n) :=
  Finset.univ.filter (fun i=>i.succ=e.val.1 ∨ i.succ=e.val.2)

@[simp] theorem support_spoke (i : Fin n) : support (spoke i)={i} := by ext j; simp [support,spoke]
@[simp] theorem support_internal (e : Increasing n) : support (internal e)={e.val.1,e.val.2} := by
  ext j; simp [support,internal]

theorem support_injective : Function.Injective (@support n) := by
  intro e f same
  rcases edge_cases e with ⟨i,rfl⟩|⟨u,rfl⟩ <;> rcases edge_cases f with ⟨j,rfl⟩|⟨v,rfl⟩
  · simp only [support_spoke] at same
    rw [Finset.singleton_injective same]
  · have sizes := congrArg Finset.card same
    simp [v.property.ne] at sizes
  · have sizes := congrArg Finset.card same
    simp [u.property.ne] at sizes
  · simp only [support_internal] at same
    have mem (z : Fin n) : z=u.val.1 ∨ z=u.val.2 ↔ z=v.val.1 ∨ z=v.val.2 := by
      simpa using Finset.ext_iff.mp same z
    have lo := (mem _).1 (Or.inl (rfl : u.val.1=u.val.1))
    have hi := (mem _).1 (Or.inr (rfl : u.val.2=u.val.2))
    have hu := u.property
    have hv := v.property
    apply congrArg internal
    exact Subtype.ext (Prod.ext (by omega) (by omega))

theorem named (hn : 2≤n) (s : Finset (Fin n)) : s∈rows n ↔ ∃ e,support e=s := by
  rw [row_iff hn]
  constructor
  · rintro (⟨i,rfl⟩|⟨p,rfl⟩)
    · exact ⟨spoke i,support_spoke i⟩
    · exact ⟨internal p,support_internal p⟩
  · rintro ⟨e,rfl⟩
    rcases edge_cases e with ⟨i,rfl⟩|⟨p,rfl⟩
    · exact .inl ⟨i,support_spoke _⟩
    · exact .inr ⟨p,support_internal _⟩

def difference (x : Fin m→Bool) (e : Increasing m) := x e.val.1 ^^ x e.val.2

theorem measured (e : Increasing (n+1)) (x : Fin n→Bool) :
    parity (support e) x=difference (Fin.cons false x) e := by
  rcases edge_cases e with ⟨i,rfl⟩|⟨p,rfl⟩
  · rw [support_spoke,ClauseWalsh.parity_singleton]
    simp [spoke,difference]
  · rw [support_internal,ClauseWalsh.parity_insert _ _ (by simp [p.property.ne]),ClauseWalsh.parity_singleton]
    simp [internal,difference]

theorem gauge (e : Increasing (n+1)) (x : Fin (n+1)→Bool) :
    parity (support e) (fun i=>x i.succ ^^ x 0)=difference x e := by
  rcases edge_cases e with ⟨i,rfl⟩|⟨p,rfl⟩
  · rw [support_spoke,ClauseWalsh.parity_singleton]
    exact Bool.xor_comm ..
  · rw [support_internal,ClauseWalsh.parity_insert _ _ (by simp [p.property.ne]),ClauseWalsh.parity_singleton]
    have xor_cancel (a b c : Bool) : ((a ^^ c) ^^ (b ^^ c))=(a ^^ b) := by revert a b c; decide
    exact xor_cancel ..

theorem complete_transcript (y : Increasing (n+1)→Bool) :
    (∃ x : Fin n→Bool,∀e,parity (support e) x=y e) ↔
      ∃ x : Fin (n+1)→Bool,∀e,difference x e=y e := by
  refine ⟨fun ⟨x,h⟩=>⟨Fin.cons false x,fun e=>(measured e x).symm.trans (h e)⟩,?_⟩
  exact fun ⟨x,h⟩=>⟨fun i=>x i.succ ^^ x 0,fun e=>(gauge e x).trans (h e)⟩

end PhysicalPnp.ClauseWalshClique
