module

public import Proofs.Beal.VariableOrbitRoom
public import Proofs.Beal.VariableOrbitRankMany
import Mathlib.Tactic

/-! # A seven-dimensional test for the signed radical -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCapacity
noncomputable section

open NumberField VariableCover VariableAmbient
open VariableOrbitRoom (radical)
open VariableOrbitRankAudit (count)
open VariableOrbitRankEligible (Data)
open VariableOrbitRankFiltration (W)
open VariableOrbitRankSpecialize (Geometry)
open VariableOrbitRayAuxArtin (Laws)
open scoped Classical IsMulCommutative

set_option maxHeartbeats 2200000
set_option maxRecDepth 7400

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)

def Limit : Prop :=
  ∀ {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K]
    [Field M] [Finite M] [CharP M q] {w : K} (hw : IsPrimitiveRoot w p),
    orderOf (q:ZMod p) = Module.finrank (ZMod q) K →
    ∀ i : K →+* M, Finite (radical E h hw i) ∧
      Nat.card (radical E h hw i) < q^7

variable [Fact (Odd q)]

theorem of_count (laws : Laws) (bound : count E h ≤ q^3) : Limit E h := by
  intro K M _ _ _ _ _ _ _ w hw ord i
  obtain ⟨fin,b⟩ := VariableOrbitRankCyclotomic.bound E h hw ord i laws
  refine ⟨fin,b.trans_lt ?_⟩
  have ub := (VariableOrbitRankAudit.transfer E h).trans bound
  exact (Nat.pow_le_pow_left ub 2).trans_lt (by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right hq.out.one_lt (by decide))

variable {K M : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    [Field M] [Finite M] [CharP M q]
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    (i : K →+* M)
    {G J L C A : Type*} [CommGroup G] [CommGroup J] [CommGroup L] [CommGroup C] [CommGroup A]
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (d : Data G J L C (PowerClasses q E) ((ZMod p)ˣ → PowerClasses q (T q M)))

include ord in
theorem endpoint (limit : Limit E h) (geo : Geometry E h hw i gen d) (ψ : L →* A)
    (inj : Function.Injective (fun y : L => y^q))
    (ker : ∀ x, d.red x=1 → ∃ z, x=z^q)
    (zero : ∀ x, ψ (d.loc x)=1) (ann : ∀ y, ψ y ^ q=1) (m : ℕ) :
    Finite (W q d.loc ψ m) ∧ Nat.card (W q d.loc ψ m)<q^7 := by
  obtain ⟨fin,lt⟩ := limit hw ord i
  have compat := VariableOrbitRankSpecialize.compatible E h hw i gen d geo
  obtain ⟨last,wle⟩ := VariableOrbitRankGlobal.endpoint d compat geo.divide fin ψ
    inj ker zero ann m
  exact ⟨last,wle.trans_lt lt⟩

omit [Fact (Odd q)] in
theorem obstruction {V : Type} [Field V] [CharP V q] [Algebra (ZMod q) V]
    {G L A : Type*} [CommGroup G] [CommGroup L] [CommGroup A]
    {loc : G →* L} {ψ : L →* A} {m : ℕ} {v : Fin 8 → V}
    (low : Finite (W q loc ψ m) ∧ Nat.card (W q loc ψ m)<q^7)
    (ind : LinearIndependent (ZMod q) v)
    (family : VariableOrbitRankMany.Family (q:=q) loc ψ m v) : False := by
  let _ := low.1
  have b := VariableOrbitRankMany.lower ψ loc ind family
  rw [Fintype.card_fin, show q^8=q*q^7 by ring] at b
  exact low.2.not_ge (Nat.le_of_mul_le_mul_left b hq.out.pos)

#print axioms of_count
#print axioms endpoint
#print axioms obstruction

end
end Proofs.Beal.VariableOrbitRoomCapacity
