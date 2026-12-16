module

public import Proofs.Beal.VariableOrbitProjectBasePoint
import Mathlib.Tactic

/-! # A local prime-power tower with nontrivial projected signed character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectLocalTower
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProjectScale (chart)
open VariableOrbitProjectDiskExist (abscissa equation residue)
open VariableOrbitProjectGeometric (on_curve simple curve)
open VariableOrbitProjectRelation (cl)
open VariableCover (Cover pointIdealClass powers PowerClasses)

variable {R K k : Type*} [CommRing R] [IsDomain R] [Field K] [Field k] [CharZero k]
    {g : ℕ} [hp : Fact (2*g+1).Prime] {ξ : R} {red : R →+* K}
    [IsAdicComplete (Ideal.span {1-ξ}) R]
    (surj : Function.Surjective red) (ker : ∀ a, red a=0 ↔ 1-ξ ∣ a)
    (hξ : IsPrimitiveRoot ξ (2*g+1))
    [IsLocalRing R] [IsIntegrallyClosed R] [Algebra R k] [IsFractionRing R k]
    [IsDedekindDomain (Cover (2*g+1) (1/4:k))] [Fact (Odd (2*g+1))]
    {φ : R →+* R} {ψ : k →+* k} (fix : φ ξ=ξ)
    (fro : ∀ w, red (φ w)=red w^(2*g+1))
    (comp : ∀ w, ψ (algebraMap R k w)=algebraMap R k (φ w))
    (hd : ψ (1/4)=1/4) {m : ℕ} (hg : 3≤g) (hm : 2≤m)
    {x y v : R} (yv : y=((2*g+1:ℕ):R)^m*v) (point : 4*x^(2*g+1)=y^2-1)
    (live : red v≠red v^(2*g+1))
open VariableOrbitProjectBasePoint (original)
open VariableOrbitProjectLocalPoint (A signed)
open VariableOrbitProjectSimple (scale ramification scale_ne)
open VariableSplitThirdChain (D)
open VariableLocalization (classMap)
local notation "J" => ClassGroup (Cover (2*g+1) (1/4:k))
local notation "π" => 1-ξ
local notation "ι" => algebraMap R k
local notation "F" => classMap (2*g+1) ψ hd
local notation "P₀" => pointIdealClass (ι x) (ι y/2) (original ι point)

include surj ker hξ fix fro comp hg hm yv live

theorem tower : ∃ U T : J, U^((2*g+1)^(m-1))=P₀/T ∧ T^2=1 ∧
    signed g k (D F (U^2))≠1 := by
  have hi := IsFractionRing.injective R k
  obtain ⟨b,hb,T,two,base⟩ := VariableOrbitProjectBasePoint.base surj ker hξ ι hi hg hm yv point
  obtain ⟨u,hu,lead⟩ := VariableOrbitProjectDivision.iterate surj ker hξ ι hi hb hg hm v
  refine ⟨A surj ker hξ ι hi hb u,T,hu.trans base,two,?_⟩
  intro trivial
  have eq := VariableOrbitProjectCharacter.projected surj ker hξ ι hi hb comp hd u trivial
  have one := VariableOrbitProjectCyclotomic.one ker
  let _ := VariableOrbitProjectSimple.char hξ one
  have nz : π≠0 := sub_ne_zero.mpr (hξ.ne_one hp.out.one_lt).symm
  have fixed : φ π=π := by rw [map_sub,map_one,fix]
  have cfix : red (scale ξ g)^(2*g+1)=red (scale ξ g) := by
    have h := congrArg φ (ramification hξ)
    rw [map_natCast,map_mul,map_pow,fixed,ramification hξ] at h
    rw [←fro, mul_left_cancel₀ (pow_ne_zero _ nz) h.symm]
  have char2 : (2:K)≠0 := by
    intro eq
    have h : (2:ℕ)=0 := CharP.natCast_injOn_Iio K (2*g+1)
      (show (2:ℕ)<2*g+1 by omega) (show (0:ℕ)<2*g+1 by omega)
      (by simpa using eq)
    omega
  let a (i : Fin g) := if i.val=0 then red (scale ξ g)*red v else 0
  have sum : ∑ i, a i = red (scale ξ g)*red v := by
    let i : Fin g := ⟨0,by omega⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact ite_eq_left rfl
    intro j _ ne
    exact ite_eq_right (fun h => ne (Fin.ext h))
  have move : (∑ i, a i)≠(∑ i, a i)^(2*g+1) := by
    rw [sum,mul_pow,cfix]
    exact fun h => live (mul_left_cancel₀ (scale_ne one) h)
  exact VariableOrbitProjectSignal.detect (L:=k) (u:=fun i => π^(g+1)*u i)
    ker ⟨scale ξ g,ramification hξ⟩ nz char2 fixed fro lead move eq

#print axioms tower

end
end Proofs.Beal.VariableOrbitProjectLocalTower
