module

public import Proofs.Beal.VariableOrbitRankInfinityBranch
public import Proofs.Beal.VariableOrbitRayTraceBranch
public import Proofs.Beal.VariableOrbitRayShiftDual
import Mathlib.Tactic

/-! # Transport of an infinity branch digit over the half-order orbit -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityVisible
noncomputable section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 8400

open NumberField VariableWitt VariableAmbient VariableSplitLocal VariableCharacter
open VariableOrbitWittInclude (ext integer)
open VariableOrbitRankInfinityBranch (extend)
open VariableOrbitRankInfinityPoint (beta)
open VariableOrbitRankInfinityDistinct (C)
open VariableOrbitRankInfinitySign (map_beta map_C C_inv)
open VariableAwayAssembly (embed f f_embed)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitRayOrbitSum (primitive)
open VariableOrbitRayShiftOrbit (covers)

def Bright (q : ℕ) [Fact q.Prime] {K : Type*} [Field K] [Finite K] [CharP K q]
    (F : T q K) : Prop :=
  ∃ x d : W q K, ∃ A : Disk q (ρ q K) x d, incl q K A.β = F ∧
    shift q (ρ q K A.E) ≠ 0

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {K M : Type*} [Field K] [Finite K] [CharP K q] [Field M] [Finite M] [CharP M q]

theorem Bright.map {F : T q K} (ok : Bright q F) (i : K →+* M) : Bright q (ext q i F) := by
  obtain ⟨x,d,A,rfl,nz⟩ := ok
  refine ⟨_,_,extend i A,(integer q i _).symm,?_⟩
  have e := (map_ne_zero i).mpr nz
  simp only [shift,map_sub,map_sum,map_inv₀,map_natCast] at e
  exact e

variable {o : Bool} {g : ℕ} {w z : K}

theorem inverse (nw : w ≠ 0) : Z q w⁻¹ = (Z q w)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [Z,Z,←map_mul,liftRoot,liftRoot,←map_mul,inv_mul_cancel₀ nw,map_one,map_one]

theorem transport (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
    (initial : Bright q (beta g (C o ((Z q w)^q)))) (hz : IsPrimitiveRoot z p)
    (hw' : IsPrimitiveRoot w p) :
    Bright q (beta g (C o ((Z q z)^q))) := by
  obtain ⟨j,lt,eq⟩ := hw'.eq_pow_of_pow_eq_one hz.pow_eq_one
  have pos : 0<j := by
    by_contra! h
    rw [show j=0 by omega,pow_zero] at eq
    exact hz.ne_one hp.out.one_lt eq.symm
  have full := VariableOrbitRayShiftDual.full (p:=p) (q:=q) (by
    rw [Nat.Coprime.orderOf_pow (Nat.coprime_two_right.mpr degree),size])
  obtain ⟨n,e⟩ := covers hw' full pos lt
  rw [eq] at e
  have h := initial.map (iterateFrobenius K q n)
  rw [map_beta,map_C,map_pow,VariableOrbitWittInclude.teich,iterateFrobenius_def] at h
  rcases e with e|e
  · rwa [e] at h
  · rwa [e,inverse (hz.ne_zero hp.out.ne_zero),inv_pow,C_inv] at h

variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] {v : B}
    (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (hw : IsPrimitiveRoot w p)
    {β : E} (model : β = embed E h hv (beta g (C o v)))

include model in
theorem image : f E h hw β = beta g (C o ((Z q w)^q)) := by
  rw [model,map_beta,map_C,map_beta,map_C,f_embed]

variable (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1)
include model degree size

theorem places (single : Bright q (f E h hw β)) :
    ∀ t : (ZMod p)ˣ, Bright q (small E h hw t β) := by
  rw [image E h hv hw model] at single
  intro t
  rw [small,image E h hv _ model]
  exact transport degree size single (primitive hw t.ne_zero) hw

theorem all (t₀ : (ZMod p)ˣ) (single : Bright q (small E h hw t₀ β)) :
    ∀ t : (ZMod p)ˣ, Bright q (small E h hw t β) := by
  apply places E h hv hw model degree size
  rw [small,image E h hv _ model] at single
  rw [image E h hv hw model]
  exact transport degree size single hw (primitive hw t₀.ne_zero)

#print axioms Bright.map
#print axioms transport
#print axioms places
#print axioms all

end
end Proofs.Beal.VariableOrbitRankInfinityVisible
