import PhysicalPnp.UniqueProbeTranscriptCore
import PhysicalPnp.Machine
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold

/-! A fixed sparse oracle separates unary existential address search from
every reader in a countable family of adaptive short-query protocols.
An address is an arbitrary binary word. Each stage freezes every length
through the longest query actually asked, including queries outside its
own fresh slice. This is the negative-oracle construction of Baker,
Gill and Solovay, *Relativizations of the P =? NP Question* (1975),
https://doi.org/10.1137/0204037. The memory is an extra resource shared
by both machines. Loading it from ordinary public input has a separate cost. -/
namespace PhysicalPnp.OraclePhysical

abbrev Oracle := Word → Bool
abbrev Reader := UniqueProbeTranscript.Tree Word Bool

def unary (n : ℕ) : Word := List.replicate n false

def words (n : ℕ) : Finset Word :=
  (Finset.univ : Finset (Fin n→Bool)).image List.ofFn

theorem mem_words (n : ℕ) (w : Word) : w∈words n ↔ w.length=n := by
  simp only [words,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨v,rfl⟩; simp
  · intro h; subst n; exact ⟨w.get,List.ofFn_get w⟩

theorem words_card (n : ℕ) : (words n).card=2^n := by
  simp [words,Finset.card_image_of_injective _ List.ofFn_injective,Fintype.card_fun]

def slice (a : Oracle) (n : ℕ) := decide (∃w∈words n,a w=true)

def language (a : Oracle) (x : Word) :=
  if x=unary x.length then slice a x.length else false

@[simp] theorem unary_language (a : Oracle) (n : ℕ) : language a (unary n)=slice a n := by
  simp [language,unary]

theorem slice_iff (a : Oracle) (n : ℕ) :
    slice a n=true ↔ ∃w : Word,w.length=n ∧ a w=true := by simp [slice,mem_words]

def verify (x w : Word) : Reader :=
  if x=unary x.length ∧ w.length=x.length then .ask w (fun b=>.leaf b) else .leaf false

theorem verify_cost (a : Oracle) (x w : Word) : (verify x w).cost a≤1 := by
  unfold verify
  split <;> simp [UniqueProbeTranscript.Tree.cost,UniqueProbeTranscript.Tree.trace]

theorem verified (a : Oracle) (x : Word) :
    language a x=true ↔ ∃w : Word,w.length=x.length ∧ (verify x w).run a=true := by
  by_cases tally : x=unary x.length
  · simp only [language,if_pos tally,slice_iff]
    constructor <;> rintro ⟨w,hw,hit⟩ <;> refine ⟨w,hw,?_⟩ <;>
      simpa only [verify,if_pos (And.intro tally hw),UniqueProbeTranscript.Tree.run] using hit
  · simp [language,tally,verify,UniqueProbeTranscript.Tree.run]

def Sparse (a : Oracle) := ∀u v : Word,u.length=v.length → a u=true → a v=true → u=v

/-- A bounded prefix marks at most one word at any given length. -/
structure Prefix where
  limit : ℕ
  mark : ℕ → Option Word

def Prefix.read (p : Prefix) (w : Word) :=
  if w.length≤p.limit then decide (p.mark w.length=some w) else false

theorem Prefix.sparse (p : Prefix) : Sparse p.read := by
  intro u v len hu hv
  simp only [Prefix.read,ite_eq_left_iff,decide_eq_true_eq] at *
  by_cases bound : u.length≤p.limit
  · have bound' : v.length≤p.limit := len ▸ bound
    simp [Prefix.read,bound,bound'] at hu hv
    rw [len,hv] at hu
    exact Option.some.inj hu.symm
  · simp [Prefix.read,bound] at hu

def Extends (p : Prefix) (a : Oracle) := ∀w : Word,w.length≤p.limit → a w=p.read w

/-- The bound controls decision-path queries. The reader may freely choose
addresses at any length and may stop after a reply-dependent number of reads. -/
def Short (r : ℕ→Reader) :=
  ∀limit : ℕ,∃n>limit,∀a : Oracle,(r n).cost a<2^n

private def visited (r : Reader) (a : Oracle) := ((r.trace a).map Prod.fst).toFinset

private theorem seen {r : Reader} {a : Oracle} {q : Word} {b : Bool} (h : (q,b)∈r.trace a) :
    q∈visited r a := List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Prod.fst) h)

private theorem unseen (r : Reader) (a : Oracle) (n : ℕ) (few : r.cost a<2^n) :
    ∃ w∈words n,w∉visited r a := by
  by_contra! all
  have lower:=Finset.card_le_card all
  have upper : (visited r a).card≤r.cost a :=
    (List.toFinset_card_le _).trans_eq (List.length_map ..)
  rw [words_card] at lower
  omega

/-- Add a diagonal slice while reserving every address on the earlier transcript. -/
def extendAt (p : Prefix) (machine : Reader) (n : ℕ) (z : Word) : Prefix :=
  ⟨max n ((visited machine p.read).sup List.length),fun k =>
    if k=n then (if machine.run p.read then none else some z) else
      if k≤p.limit then p.mark k else none⟩

theorem extendAt_spec (p : Prefix) (machine : Reader) (n : ℕ) (fresh : p.limit < n)
    (z : Word) (length : z.length=n) (unqueried : ∀b,(z,b)∉machine.trace p.read) :
    let t := extendAt p machine n z
    n≤t.limit ∧ Extends p t.read ∧ ∀a : Oracle,Extends t a →
      machine.trace a=machine.trace p.read ∧ machine.run a≠slice a n := by
  let queries:=visited machine p.read
  have unused : z∉queries := by
    intro h
    obtain ⟨⟨q,b⟩,mem,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact unqueried b (eq ▸ mem)
  let answer:=machine.run p.read
  let t : Prefix := ⟨max n (queries.sup List.length),fun k=>
    if k=n then (if answer then none else some z) else
      if k≤p.limit then p.mark k else none⟩
  change n≤t.limit ∧ Extends p t.read ∧ ∀a : Oracle,Extends t a →
    machine.trace a=machine.trace p.read ∧ machine.run a≠slice a n
  have above : n≤t.limit := le_max_left ..
  have old : Extends p t.read := by
    intro w bound
    have keep : w.length≤t.limit := bound.trans (fresh.le.trans above)
    have diff : w.length≠n := by omega
    simp [Prefix.read,t,diff,bound,keep]
  refine ⟨above,old,?_⟩
  intro a agree
  have replay:=machine.replay p.read a (by
    intro q b mem
    have queried : q∈queries := seen mem
    have bound : q.length≤t.limit := (Finset.le_sup queried).trans (le_max_right ..)
    rw [agree q bound]
    by_cases eq : q.length=n
    · have diff : z≠q := fun same=>unused (same ▸ queried)
      have long : ¬q.length≤p.limit := by omega
      cases val : answer <;> simp [Prefix.read,t,bound,eq,val,long,diff,show ¬n≤p.limit by omega]
    · by_cases prior : q.length≤p.limit
      · exact old q prior
      · simp [Prefix.read,t,bound,eq,prior])
  refine ⟨replay.1,?_⟩
  rw [replay.2]
  change answer≠slice a n
  cases v : answer with
  | false=>
    have hit : a z=true := by
      rw [agree z (length ▸ above)]
      simp [Prefix.read,t,length,v,above]
    rw [(slice_iff a n).mpr ⟨z,length,hit⟩]
    decide
  | true=>
    intro eq
    obtain ⟨w,hw,hit⟩:=(slice_iff a n).mp eq.symm
    rw [agree w (hw ▸ above)] at hit
    simp [Prefix.read,t,hw,v,above] at hit

/-- Every extension of the new finite prefix gives the same complete
transcript and the opposite existential answer. -/
theorem extend_stage (p : Prefix) (r : ℕ→Reader) (short : Short r) :
    ∃t : Prefix,p.limit<t.limit ∧ Extends p t.read ∧
      ∃n>p.limit,n≤t.limit ∧ ∀a : Oracle,Extends t a →
        (r n).trace a=(r n).trace p.read ∧ (r n).run a≠slice a n := by
  obtain ⟨n,fresh,small⟩:=short p.limit
  obtain ⟨z,hz,unused⟩:=unseen (r n) p.read n (small _)
  obtain ⟨above,old,hard⟩:=extendAt_spec p (r n) n fresh z ((mem_words ..).mp hz)
    (fun _ h=>unused (seen h))
  exact ⟨_,fresh.trans_le above,old,n,fresh,above,hard⟩

end PhysicalPnp.OraclePhysical
