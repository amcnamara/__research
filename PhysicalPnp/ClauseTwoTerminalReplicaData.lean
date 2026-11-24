import PhysicalPnp.ClauseTwoTerminalReplicaMeter

/-! The number of source assignments controls the divisibility schedule.
Large multiplicities caused by physical wiring are powers of two, and thus
cannot hide a positive model count from any odd prime. -/
namespace PhysicalPnp.ClauseTwoTerminal.ReplicaFiles.DataMeter

open ClauseSyndrome Replica
open scoped Function

def namesCount (x : Word) := ((SpectralRawFormula.parse x).map fun p=>p.names.length).getD 0

theorem model_bound (x : Word) : models x≤2^namesCount x := by
  cases h : SpectralRawFormula.parse x with
  | none=>simp [models,namesCount,h]
  | some p=>
    simp only [models,namesCount,h,Option.map_some,Option.getD_some,ClauseSpectralCompleteness.modelCount]
    simpa using Finset.card_filter_le (Finset.univ : Finset (Fin p.names.length→Bool))
      (fun a=>p.formula.eval a=true)

theorem scale_avoids (x : Word) (p : ℕ) (pr : p.Prime) (odd : 2<p) : ¬p∣scale x := by
  have two : ¬p∣2 := fun h=>Nat.not_le_of_lt odd (Nat.le_of_dvd (by decide) h)
  cases h : SpectralRawFormula.parse x with
  | none=>simpa [scale,h] using pr.not_dvd_one
  | some a=>
    simp only [scale,h,Option.map_some,Option.getD_some,Balance.scale]
    intro div
    exact (pr.dvd_mul.mp div).elim two fun d=>two (pr.dvd_of_dvd_pow d)

theorem flag_iff (x : Word) (p : ℕ) (pr : p.Prime) (odd : 2<p) :
    volume (file x p)%p≠0 ↔ ¬p∣models x := by
  rw [volume_file,prime_residue _ _ p pr odd,source_count]
  change ¬(scale x*models x)%p=0 ↔ _
  rw [←Nat.dvd_iff_mod_eq_zero,pr.dvd_mul]
  simp [scale_avoids x p pr odd]

def unscale (p factor residue : ℕ) := ((factor:ZMod p)⁻¹*(residue:ZMod p)).val

theorem model_residue (x : Word) (p : ℕ) (pr : p.Prime) (odd : 2<p) :
    unscale p (scale x) (volume (file x p)%p)=models x%p := by
  letI : Fact p.Prime:=⟨pr⟩
  have nz : (scale x:ZMod p)≠0 := fun h=>scale_avoids x p pr odd ((ZMod.natCast_zmod_eq_zero_iff_dvd ..).mp h)
  have rem (a : ℕ) : ((a%p:ℕ):ZMod p)=(a:ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' ..).mpr (Nat.mod_mod ..)
  rw [unscale,volume_file,prime_residue _ _ p pr odd,source_count,rem,Nat.cast_mul,
    ←mul_assoc,inv_mul_cancel₀ nz,one_mul,ZMod.val_natCast]

/-- Stop building as soon as the running product exceeds the source range. -/
def untilCovered (limit gain : ℕ) : List ℕ→List ℕ
  | []=>[]
  | p::ps=>if limit<gain then [] else p::untilCovered limit (gain*p) ps

theorem schedulePrefix (limit gain : ℕ) (ps : List ℕ) : (untilCovered limit gain ps) <+: ps := by
  induction ps generalizing gain with
  | nil=>exact ⟨[],rfl⟩
  | cons a ps ih=>
    rw [untilCovered]
    split
    · exact ⟨_,rfl⟩
    · obtain ⟨tail,eq⟩:=ih (gain*a)
      exact ⟨tail,congrArg (List.cons a) eq⟩

theorem covers (limit gain : ℕ) (ps : List ℕ) (enough : limit<gain*ps.prod) :
    limit<gain*(untilCovered limit gain ps).prod := by
  induction ps generalizing gain with
  | nil=>exact enough
  | cons a ps ih=>
    rw [untilCovered]
    split
    · simpa
    · rw [List.prod_cons,←Nat.mul_assoc]
      exact ih _ (by simpa [Nat.mul_assoc] using enough)

def schedule (x : Word) := untilCovered (2^namesCount x) 1 (Meter.schedule (namesCount x))

theorem scheduled (x : Word) (p : ℕ) (hp : p∈schedule x) : p.Prime ∧ 2<p ∧ p≤PrimeBudget.bound (namesCount x) :=
  Meter.parameters (namesCount x) p ((schedulePrefix (2^namesCount x) 1 _).sublist.subset hp)

theorem number (x : Word) : (schedule x).length≤namesCount x+1 := by
  simpa only [Meter.size] using (schedulePrefix (2^namesCount x) 1 (Meter.schedule (namesCount x))).length_le

theorem range_covered (x : Word) : 2^namesCount x<(schedule x).prod := by
  let v:=namesCount x
  have perm:=((PrimeBudget.selected v).sort_perm_toList (·≤·)).prod_eq
  have all : (3:ℕ)^v<(Meter.schedule v).prod := by
    simpa [Meter.schedule,perm,Finset.prod_toList] using PrimeBudget.selected_product v
  have enough : (2:ℕ)^v<(Meter.schedule v).prod :=
    (Nat.pow_le_pow_left (by decide : 2≤3) v).trans_lt all
  simpa [schedule,v] using covers (2^v) 1 (Meter.schedule v) (by simpa using enough)

private theorem coprime (x : Word) : (schedule x).Pairwise (Nat.Coprime on id) := by
  have nd : (schedule x).Nodup :=
    ((PrimeBudget.selected (namesCount x)).sort_nodup (·≤·)).sublist (schedulePrefix ..).sublist
  exact nd.pairwise_of_forall_ne
    fun a ha b hb ne=>(Nat.coprime_primes (scheduled x a ha).1 (scheduled x b hb).1).mpr ne

def decode (x : Word) (read : ℕ→Word→ℕ) : ℕ :=
  (Nat.chineseRemainderOfList (fun p=>unscale p (scale x) (read p (file x p))) id (schedule x) (coprime x)).val

theorem decode_exact (x : Word) (read : ℕ→Word→ℕ)
    (valid : ∀p∈schedule x,read p (file x p)=volume (file x p)%p) : decode x read=models x := by
  let a p:=unscale p (scale x) (read p (file x p))
  have fit (p : ℕ) (hp : p∈schedule x) : models x ≡ a p [MOD id p] := by
    obtain ⟨pr,odd,_⟩:=scheduled x p hp
    rw [show a p=models x%p by unfold a; rw [valid p hp,model_residue _ _ pr odd]]
    exact (Nat.mod_modEq _ _).symm
  have eq:=Nat.chineseRemainderOfList_modEq_unique a id _ (coprime x) fit
  have below : models x<((schedule x).map id).prod := by
    simpa only [List.map_id] using (model_bound x).trans_lt (range_covered x)
  exact (eq.eq_of_lt_of_lt below (Nat.chineseRemainderOfList_lt_prod a id _ (coprime x)
    (fun p hp=>(scheduled x p hp).1.ne_zero))).symm

def verdict (x : Word) (bit : ℕ→Word→Bool) :=
  (schedule x).any fun p=>bit p (file x p)

theorem raw (x : Word) (bit : ℕ→Word→Bool)
    (valid : ∀p∈schedule x,bit p (file x p)=true ↔ volume (file x p)%p≠0) :
    verdict x bit=true ↔ HistoryCNF.BinarySAT x := by
  rw [verdict,List.any_eq_true,←models_positive]
  have flag (p : ℕ) (hp : p∈schedule x) :
      bit p (file x p)=true ↔ ¬p∣models x := by
    obtain ⟨pr,odd,_⟩:=scheduled _ _ hp
    exact (valid _ hp).trans (flag_iff x p pr odd)
  constructor
  · rintro ⟨p,hp,yes⟩
    have nz:=(flag _ hp).mp yes
    exact Nat.pos_of_ne_zero fun eq=>nz (eq ▸ dvd_zero _)
  · intro positive
    by_contra! no
    have divides (p : ℕ) (hp : p∈schedule x) : p∣models x := by
      by_contra absent
      have:= (flag _ hp).mpr absent
      simp [no p hp] at this
    have joint : models x ≡ 0 [MOD ((schedule x).map id).prod] :=
      (Nat.modEq_list_prod_iff' (coprime x)).mpr fun p hp=>Nat.modEq_zero_iff_dvd.mpr (divides _ hp)
    have le : (schedule x).prod≤models x := by
      simpa only [List.map_id] using Nat.le_of_dvd positive (Nat.modEq_zero_iff_dvd.mp joint)
    exact (not_lt_of_ge (le.trans (model_bound x))) (range_covered x)

end PhysicalPnp.ClauseTwoTerminal.ReplicaFiles.DataMeter
