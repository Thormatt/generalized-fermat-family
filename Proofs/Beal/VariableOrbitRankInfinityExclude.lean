module

public import Proofs.Beal.VariableOrbitRankInfinityInputs
public import Proofs.Beal.VariableOrbitRankNegativeEndpoint
public import Proofs.Beal.VariableOrbitClassInput
public import Proofs.Beal.VariableOrbitRankCriterion
import Mathlib.Tactic

/-! # Force a rank of at least two on the infinity branch -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityExclude
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 9400

open NumberField VariableCover VariableAmbient VariableCusp
open VariableOrbitRankAudit (count)
open VariableOrbitRayAuxArtin (Laws)
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRankInfinityDistinct (C)
open VariableOrbitRankInfinityPoint (beta)
open VariableOrbitRankNegativePlaces (f)
open VariableOrbitRankInfinityReal (j_fixed tame_fixed nonzero virtuality)
open VariableOrbitRankInfinityInputs (visible good inputs)
open VariableOrbitRankInfinityPower (Data)
open VariableOrbitRankInfinityTest (Test iff_bright)

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (laws : Laws) (big : 32<p)
    {witness : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) witness)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
include E ho hv hw ord gen laws big base degree size

theorem forced {o : Bool} (ns : 2*C o w-1≠0) (test : Test q o w)
    {a b : ℤ} (ab : IsCoprime a b) (depth : (q:ℤ)^2 ∣ a+b)
    (sn : a+b≠0) (input : Data p q a b v) : q < count E h := by
  obtain ⟨j,hj⟩ := ho.out
  have pos : 2<q := by have := hq.out.two_le; omega
  obtain ⟨M,_,_,_,i,solves⟩ := VariableSplitSamples.finite_extension q K
  let β := VariableAwayAssembly.embed E h hv (beta j (C o v))
  have model : β=VariableAwayAssembly.embed E h hv (beta j (C o v)) := rfl
  have nt := good E h hv hw o big ns
  have ne := nonzero E h hv model big nt
  let _ : IsDedekindDomain (Cover q (β^2)) := cover_dedekind q (pow_ne_zero _ ne)
  let _ : ∀ t : (ZMod p)ˣ, IsDedekindDomain (Cover q ((f E h hw i t β)^2)) :=
    fun t => cover_dedekind q (pow_ne_zero _ ((map_ne_zero (f E h hw i t)).mpr ne))
  have hj' := j_fixed E h hv model
  have hs := tame_fixed E h hv model gen
  have bright := VariableOrbitRankInfinityVisible.places E h hv hw model degree size
    ((iff_bright E h hv hw model hj.symm big ns).mp test)
  have geo := VariableOrbitRankNegativeEndpoint.audit E h hv hw ord i gen laws ne hj' hs
    (VariableOrbitClassInput.of_inverse hv (by omega) ho.out base)
    (virtuality E h hv model hj.symm big nt ne) (visible E h hw i ne bright)
  exact geo.2.2 big pos base degree size
    (inputs E h hv hw o i gen ne hj' hs model big ns degree size hj.symm solves bright ab depth sn input)

theorem exclude (rank : count E h ≤ q) {o : Bool} (ns : 2*C o w-1≠0) (test : Test q o w)
    {a b : ℤ} (ab : IsCoprime a b) (depth : (q:ℤ)^2 ∣ a+b)
    (sn : a+b≠0) (input : Data p q a b v) : False :=
  (not_lt_of_ge rank) (forced E h hv hw ord gen laws big base degree size ns test ab depth sn input)

theorem numerator (testN : ¬q^2 ∣ VariableOrbitRankCriterion.numerator E h)
    {o : Bool} (ns : 2*C o w-1≠0) (test : Test q o w)
    {a b : ℤ} (ab : IsCoprime a b) (depth : (q:ℤ)^2 ∣ a+b)
    (sn : a+b≠0) (input : Data p q a b v) : False :=
  exclude E h hv hw ord gen laws big base degree size
    (VariableOrbitRankCriterion.bound E h testN) ns test ab depth sn input

#print axioms forced
#print axioms exclude
#print axioms numerator

end
end Proofs.Beal.VariableOrbitRankInfinityExclude
