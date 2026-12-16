module

public import Proofs.Beal.VariableOrbitProjectTwistStart
public import Proofs.Beal.VariableOrbitProjectTwistCharacter
import Mathlib.Tactic

/-! # The projected local endpoint for a scaled split parameter -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectTwistTower
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableCover (Cover pointIdealClass)
open VariableLocalization (classMap)
open VariableOrbitProjectTwistPoint (A)
open VariableOrbitProjectSimple (scale ramification scale_ne)
open VariableSplitThirdChain (D)
variable {R K k : Type*} [CommRing R] [IsDomain R] [Field K] [Field k] [CharZero k]
    {g : ℕ} [hp : Fact (2*g+1).Prime] {ξ : R} {red : R →+* K}
    [IsAdicComplete (Ideal.span {1-ξ}) R] [Fact (Odd (2*g+1))]
    [IsLocalRing R] [IsIntegrallyClosed R] [Algebra R k] [IsFractionRing R k]
    (surj : Function.Surjective red) (ker : ∀ a, red a=0 ↔ 1-ξ ∣ a)
    (hξ : IsPrimitiveRoot ξ (2*g+1))
    {β d : k} [IsDedekindDomain (Cover (2*g+1) d)] (hβ : β^2=d) (ne : β≠0)
    {φ : R →+* R} {ψ : k →+* k} (fix : φ ξ=ξ)
    (fro : ∀ w, red (φ w)=red w^(2*g+1))
    (comp : ∀ w, ψ (algebraMap R k w)=algebraMap R k (φ w))
    (hd : ψ d=d) (fixβ : ψ β=β)
    {m : ℕ} (hg : 3≤g) (hm : 2≤m)
    {x : k} {y v : R} (yv : y=((2*g+1:ℕ):R)^m*v)
    (point : x^(2*g+1)=(β*algebraMap R k y)^2-d)
    (live : red v≠red v^(2*g+1))

local notation "J" => ClassGroup (Cover (2*g+1) d)
local notation "π" => 1-ξ
local notation "ι" => algebraMap R k
local notation "F" => classMap (2*g+1) ψ hd
local notation "P₀" => pointIdealClass x (β*ι y) point
local notation "χ" => VariableSplitSigned.signedCharacter (2*g+1) hβ ne

include surj ker hξ fix fro comp fixβ hg hm yv live

/-- The first coordinate and branch scale may both lie outside the
valuation ring. Only the normalized second coordinate needs a digit. -/
theorem tower : ∃ U T : J, U^((2*g+1)^(m-1))=P₀/T ∧ T^2=1 ∧ χ (D F (U^2))≠1 := by
  have hi := IsFractionRing.injective R k
  obtain ⟨b,hb,T,two,base⟩ :=
    VariableOrbitProjectTwistStart.base surj ker hξ ι hi hβ ne hg hm yv point
  obtain ⟨u,hu,lead⟩ :=
    VariableOrbitProjectTwistDivision.iterate surj ker hξ ι hi hβ ne hb hg hm v
  refine ⟨A surj ker hξ ι hi hβ ne hb u,T,hu.trans base,two,?_⟩
  intro trivial
  have eq := VariableOrbitProjectTwistCharacter.projected surj ker hξ ι hi hβ ne hb
    comp hd fixβ u trivial
  have one := VariableOrbitProjectCyclotomic.one ker
  let _ := VariableOrbitProjectSimple.char hξ one
  have nz : π≠0 := sub_ne_zero.mpr (hξ.ne_one hp.out.one_lt).symm
  have fixed : φ π=π := by rw [map_sub,map_one,fix]
  have cfix : red (scale ξ g)^(2*g+1)=red (scale ξ g) := by
    have h := congrArg φ (ramification hξ)
    rw [map_natCast,map_mul,map_pow,fixed,ramification hξ] at h
    rw [←fro, mul_left_cancel₀ (pow_ne_zero _ nz) h.symm]
  have char2 : (2:K)≠0 := by
    simpa using CharP.cast_ne_zero_of_ne_of_prime (R:=K) (p:=2*g+1) Nat.prime_two (by omega)
  let a (i : Fin g) := if i.val=0 then red (scale ξ g)*red v else 0
  have move : (∑ i, a i)≠(∑ i, a i)^(2*g+1) := by
    let i : Fin g := ⟨0,by omega⟩
    have sum : ∑ j, a j = red (scale ξ g)*red v := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · exact ite_eq_left rfl
      intro j _ diff
      exact ite_eq_right (fun h => diff (Fin.ext h))
    rw [sum,mul_pow,cfix]
    exact fun h => live (mul_left_cancel₀ (scale_ne one) h)
  exact VariableOrbitProjectSignal.detect (L:=k) (u:=fun i => π^(g+1)*u i)
    ker ⟨scale ξ g,ramification hξ⟩ nz char2 fixed fro lead move eq

#print axioms tower

end
end Proofs.Beal.VariableOrbitProjectTwistTower
