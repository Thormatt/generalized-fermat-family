module

public import Proofs.Beal.VariableOrbitLineRank
import Mathlib.Tactic

/-! # Generators of the visible line and of the locally trivial radical -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitLineSpan
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField VariableCover VariableLocalization VariableAmbient VariableWitt
open VariableAwayFields (Range j)
open VariableOrbitRankInvolutions (τ)
open VariableOrbitRankRadical (localMap group)
open VariableOrbitRankAudit (count)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitRoom (radical)
open VariableOrbitRoomImages (space)
open scoped Classical
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 240000
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : Range p q)
    {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    [Field M] [Finite M] [CharP M q] (hw : IsPrimitiveRoot w p)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K) (i : K →+* M)
    [ho : Fact (Odd q)]
local notation "θ" => j E h
local notation "τ₀" => powerMap q (RingEquiv.toRingHom (τ E h))
open VariableOrbitLineRank (Visible)
variable {U : Type*} [CommGroup U]

omit ho in
theorem span {S : Subgroup U} (fin : Finite S) (cap : Nat.card S ≤ q)
    {a : U} (mem : a ∈ S) (tors : a^q=1) (live : a≠1) {c : U} (m : c ∈ S) :
    ∃! k : Fin q, a^k.val = c := by
  let _ : Fintype S := Fintype.ofFinite _
  let f : Fin q → S := fun k => ⟨a^k.val,S.pow_mem mem _⟩
  have inj : Function.Injective f := fun _ _ e =>
    VariableOrbitLineRank.inj tors live (congrArg Subtype.val e)
  have le : Fintype.card S ≤ Fintype.card (Fin q) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact cap
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,le_antisymm (Fintype.card_le_of_injective _ inj) le⟩
  obtain ⟨k,e⟩ := bij.2 ⟨c,m⟩
  exact ⟨k,congrArg Subtype.val e,fun i hi => inj ((Subtype.ext hi).trans e.symm)⟩

omit ho hq in
theorem live_power {a c : U} (nz : c≠1)
    (h : ∃! k : Fin q, a^k.val = c) :
    ∃ k : ℕ, 0<k ∧ k<q ∧ c=a^k := by
  obtain ⟨k,e,_⟩ := h
  refine ⟨k.val,Nat.pos_of_ne_zero ?_,k.isLt,e.symm⟩
  intro z
  exact nz (by rw [←e,z,pow_zero])

omit ho in
theorem vanish {V : Type*} [CommGroup V] {f : U →* V}
    {S : Subgroup U} (fin : Finite S) (cap : Nat.card S ≤ q)
    {a : U} (mem : a ∈ S) (tors : a^q=1) (live : f a ≠ 1)
    {c : U} (m : c ∈ S) (zero : f c=1) : c=1 := by
  have nz : a≠1 := fun v => live (by rw [v,map_one])
  obtain ⟨k,e,_⟩ := span fin cap mem tors nz m
  have ft : (f a)^q=1 := by rw [←map_pow,tors,map_one]
  have ep := congrArg f e
  rw [map_pow,zero] at ep
  have kg : k.val=0 := by
    refine pow_injOn_Iio_orderOf (x:=f a) ?_ ?_ (ep.trans (pow_zero (f a)).symm)
    · rw [Set.mem_Iio,orderOf_eq_prime ft live];exact k.isLt
    rw [Set.mem_Iio,orderOf_eq_prime ft live];exact hq.out.pos
  rw [←e,kg,pow_zero]

omit ho hq in
theorem flip (t : U →* U) (inv : Function.Involutive t) (c : U) : t (c*t c)=c*t c := by
  rw [map_mul,inv c,mul_comm]

theorem space_bound (rank : count E h ≤ q) :
    Finite (space E h) ∧ Nat.card (space E h) ≤ q := by
  have emb : Nonempty (space E h ↪ VariableOrbitRankCyclotomic.mixed E h) :=
    VariableOrbitRankDirect.embed E h _ (fun c hc => (VariableOrbitRoomImages.mem E h c).mp hc)
  obtain ⟨f⟩ := emb
  exact ⟨Finite.of_injective f f.injective,(Nat.card_le_card_of_injective f f.injective).trans
    ((VariableOrbitRankAudit.transfer E h).trans rank)⟩

omit [Algebra (ZMod q) K] in
theorem fixed (rank : count E h ≤ q) (vis : Visible E h hw i) {c : PowerClasses q E}
    (m : c ∈ space E h) (zero : localMap E h hw i c = 1) : c=1 := by
  obtain ⟨a,ok,nz⟩ := vis
  obtain ⟨f,b⟩ := space_bound E h rank
  exact vanish (U:=PowerClasses q E) (V:=(ZMod p)ˣ → PowerClasses q (T q M))
    (q:=q) (f:=localMap E h hw i) (a:=a) (c:=c) (S:=space E h) f b ok (VariableKernel.classes_exponent a) nz m zero

omit [Algebra (ZMod q) K] in
theorem negative (rank : count E h ≤ q) (vis : Visible E h hw i)
    {c : PowerClasses q E} (m : c ∈ radical E h hw i) : τ₀ c=c⁻¹ := by
  have n := (group E h hw i).mul_mem m.1 m.2
  have e : c * τ₀ c ∈ space E h :=
    ⟨n.1,flip (U:=PowerClasses q E) τ₀ (VariableOrbitRankInvolutions.powers E h).2.1 c⟩
  exact eq_inv_of_mul_eq_one_right (fixed E h hw i rank vis e n.2)

include ord in
theorem generate (laws : Laws) (rank : count E h ≤ q) (vis : Visible E h hw i)
    {a c : PowerClasses q E} (ma : a ∈ radical E h hw i) (live : a≠1)
    (mc : c ∈ radical E h hw i) (nz : c≠1) : ∃ k : ℕ, 0<k ∧ k<q ∧ c=a^k := by
  obtain ⟨f,b⟩ := VariableOrbitLineRank.bound E h hw ord i laws rank vis
  exact live_power nz
    (span f b ma (VariableKernel.classes_exponent a) live mc)

#print axioms span
#print axioms fixed
#print axioms negative
#print axioms generate

end
end Proofs.Beal.VariableOrbitLineSpan
