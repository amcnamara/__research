import PhysicalPnp.OraclePhysicalSeparation

/-! Any finite set of observed short-address replies can be preserved,
including several observed marks at a single length. Pre-answer each
short query of each competing reader from the specified finite table;
diagonalize the remaining queries. Above the observed horizon the final
memory has at most one marked address at each length. -/
namespace PhysicalPnp.OraclePhysical

def overlay (B : ℕ) (base tail : Oracle) (w : Word) :=
  if w.length≤B then base w else tail w

def supply (B : ℕ) (base : Oracle) : Reader→Reader
  | .leaf b=>.leaf b
  | .ask q child=>if q.length≤B then supply B base (child (base q))
    else .ask q (fun b=>supply B base (child b))

theorem supply_run (B : ℕ) (base tail : Oracle) (r : Reader) :
    (supply B base r).run tail=r.run (overlay B base tail) := by
  induction r with
  | leaf b=>rfl
  | ask q child ih=>
    by_cases short : q.length≤B <;> simp [supply,UniqueProbeTranscript.Tree.run,overlay,short,ih]

theorem supply_cost (B : ℕ) (base tail : Oracle) (r : Reader) :
    (supply B base r).cost tail≤r.cost (overlay B base tail) := by
  induction r with
  | leaf b=>rfl
  | ask q child ih=>
    by_cases short : q.length≤B
    · simp only [supply,if_pos short]
      change _≤(child (overlay B base tail q)).cost (overlay B base tail)+1
      simpa only [overlay,if_pos short] using (ih (base q)).trans (Nat.le_succ _)
    · simp only [supply,if_neg short]
      apply Nat.succ_le_succ
      simpa only [overlay,if_neg short] using ih (tail q)

theorem overlay_slice (B : ℕ) (base tail : Oracle) (n : ℕ) (long : B<n) :
    slice (overlay B base tail) n=slice tail n := by
  apply Bool.eq_iff_iff.mpr
  rw [slice_iff,slice_iff]
  constructor <;> rintro ⟨w,len,hit⟩ <;> refine ⟨w,len,?_⟩ <;>
    simpa only [overlay,len,if_neg (Nat.not_le.mpr long)] using hit

def SparseAbove (B : ℕ) (a : Oracle) :=
  ∀u v : Word,B<u.length → u.length=v.length → a u=true → a v=true → u=v

theorem defeats_any_prefix (B : ℕ) (base : Oracle) (reader : ℕ→ℕ→Reader) :
    ∃a : Oracle,(∀w : Word,w.length≤B → a w=base w) ∧ SparseAbove B a ∧
      ∀i (p : Polynomial ℕ) (lower : ℕ),∃n>lower,
        (reader i n).run a≠language a (unary n) ∨ p.eval n<(reader i n).cost a := by
  obtain ⟨tail,sparse,hard⟩:=defeats_enumeration (fun i n=>supply B base (reader i n))
  let a:=overlay B base tail
  refine ⟨a,fun _ h=>if_pos h,?_,?_⟩
  · intro u v long eq hu hv
    apply sparse u v eq
    · simpa only [a,overlay,if_neg (Nat.not_le.mpr long)] using hu
    · simpa only [a,overlay,if_neg (Nat.not_le.mpr (eq ▸ long))] using hv
  · intro i clock lower
    obtain ⟨n,size,fail⟩:=hard i clock (max lower B)
    have long : B<n := (le_max_right ..).trans_lt size
    refine ⟨n,(le_max_left ..).trans_lt size,?_⟩
    rcases fail with mistake|many
    · left
      simpa only [supply_run,unary_language,a,overlay_slice B base tail n long] using mistake
    · exact Or.inr (many.trans_le (supply_cost B base tail (reader i n)))

/-- The complete replies, stopping time and output of any bounded-address
finite experiment are preserved, even when later queries are adaptive. -/
theorem preserves_experiment (B : ℕ) (base a : Oracle) (agrees : ∀w : Word,w.length≤B → a w=base w)
    (r : Reader) (bounded : ∀q b,(q,b)∈r.trace base → q.length≤B) :
    r.trace a=r.trace base ∧ r.run a=r.run base := r.replay base a (fun q b h=>agrees q (bounded q b h))

namespace Native

theorem separation_any_prefix (B : ℕ) (base : Oracle) :
    ∃a : Oracle,(∀w : Word,w.length≤B → a w=base w) ∧ SparseAbove B a ∧
      InNP a (language a) ∧ ¬InP a (language a) := by
  obtain ⟨codes,onto⟩:=enumerate_clocks
  obtain ⟨a,fixed,sparse,hard⟩:=defeats_any_prefix B base (fun i=>unaryReader (codes i))
  exact ⟨a,fixed,sparse,native_verifier a,excludes_clocks a codes onto hard⟩

end Native
end PhysicalPnp.OraclePhysical
