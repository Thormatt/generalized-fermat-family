module

public import Proofs.Beal.VariableOrbitProjectTwistDivision
public import Proofs.Beal.VariableOrbitProjectSignal
public import Proofs.Beal.VariableSplitCoverAction
public import Proofs.Beal.VariableSplitThirdChain
import Mathlib.Tactic

/-! # Frobenius projection of a signed value at arbitrary branch scale -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectTwistCharacter
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitProjectDiskExist (abscissa equation residue)
open VariableOrbitProjectSimple (scale ramification)
open VariableOrbitProjectTerminal (start)
variable {R K k : Type*} [CommRing R] [IsDomain R] [Field K] [Field k] [CharZero k]
    {g : ℕ} [hp : Fact (2*g+1).Prime] {ξ : R} {red : R →+* K}
    [IsAdicComplete (Ideal.span {1-ξ}) R]
    (surj : Function.Surjective red) (ker : ∀ a, red a=0 ↔ 1-ξ ∣ a)
    (hξ : IsPrimitiveRoot ξ (2*g+1)) (ι : R →+* k) (hi : Function.Injective ι)
    {β d : k} (hβ : β^2=d) (ne : β≠0) {b : k} (hb : b^(2*g+1) = -d)
    [IsDedekindDomain (VariableCover.Cover (2*g+1) d)]
local notation "π" => 1-ξ
local notation "X₀" => abscissa surj ker hξ
open VariableCover (Cover pointIdealClass powers)
open VariableOrbitProjectGeometric (on_curve simple)
open VariableOrbitProjectRelation (cl)
open VariableOrbitProjectTwistChart (chart)
local notation "J" => ClassGroup (Cover (2*g+1) d)
local notation "ch" => chart hξ ι hi hβ ne hb
open VariableOrbitProjectTwistPoint (P A)
local notation "p₀" => P surj ker hξ ι hi hβ ne hb
local notation "A₀" => A surj ker hξ ι hi hβ ne hb
open VariableOrbitProjectSignal (minus plus)
open VariableLocalization (classMap powerMap)
open VariableSplitThirdChain (D D_apply)
variable [Fact (Odd (2*g+1))]
local notation "χ" => VariableSplitSigned.signedCharacter (2*g+1) hβ ne
local notation "mk" => QuotientGroup.mk' (powers (2*g+1) k)

theorem vector (u : Fin g → R) :
    let V := fun i => π^(g+1)*u i
    ∃ t : kˣ, (t:k)=ι (minus V)/ι (plus V) ∧ χ (A₀ u)=mk t := by
  intro V
  have entry (i : Fin g) :
      ∃ a : kˣ, (a:k)=ι (1-V i) / ι (1+V i) ∧ χ (p₀ i (u i) / p₀ i 0)=mk a := by
    obtain ⟨a,ha,ea⟩ := VariableOrbitProjectTwistPoint.value surj ker hξ ι hi hβ ne hb i (u i)
    obtain ⟨r,hr,er⟩ := VariableOrbitProjectTwistPoint.value surj ker hξ ι hi hβ ne hb i 0
    refine ⟨a/r,?_,by rw [map_div,ea,er,map_div]⟩
    simp only [mul_zero,map_zero,zero_sub,zero_add,div_one] at hr
    rw [Units.val_div_eq_div_val,ha,hr,div_neg,div_one,←neg_div,neg_sub,map_sub,map_add,
      map_one,add_comm (1:k)]
  choose t ht et using entry
  refine ⟨∏ i, t i,?_,?_⟩
  · simp only [Units.coe_prod,ht,Finset.prod_div_distrib,minus,plus,map_prod]
  · simp only [A,map_prod,et]

/-- Projecting a square gives the same ratio of products for every
branch ordinate fixed by the coefficient automorphism. -/
theorem projected {φ : R →+* R} {ψ : k →+* k} (comp : ∀ u, ψ (ι u)=ι (φ u))
    (hd : ψ d=d) (fixβ : ψ β=β) (u : Fin g → R)
    (trivial : χ (D (classMap (2*g+1) ψ hd) (A₀ u ^ 2))=1) :
    let V := fun i => π^(g+1)*u i
    ∃ w : k, w^(2*g+1)=ι ((minus V * φ (plus V))^2)/ι ((plus V * φ (minus V))^2) := by
  obtain ⟨t,ht,et⟩ := vector surj ker hξ ι hi hβ ne hb u
  have move : χ (classMap (2*g+1) ψ hd (A₀ u ^ 2))=powerMap (2*g+1) ψ (χ (A₀ u ^ 2)) :=
    VariableSplitCoverAction.signed_character_map (2*g+1) ψ hd ne ne fixβ hβ hβ _
  rw [D_apply,map_div,move,map_pow,et,map_pow] at trivial
  let r := t^2 / (Units.map ψ.toMonoidHom t)^2
  have ht' : mk r=1 := by
    rw [show r=t^2 / (Units.map ψ.toMonoidHom t)^2 from rfl,map_div,map_pow,map_pow]
    exact trivial
  obtain ⟨w,hw⟩ := (QuotientGroup.eq_one_iff _).mp ht'
  refine ⟨w,?_⟩
  change w^(2*g+1) = t^2 / (Units.map ψ.toMonoidHom t)^2 at hw
  rw [←Units.val_pow_eq_pow_val,hw,Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val,Units.coe_map,
    show ψ.toMonoidHom (t:k) = ψ t from rfl,ht,map_div₀,comp,comp]
  simp only [map_pow,map_mul,div_pow,mul_pow]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ac_rfl

#print axioms vector
#print axioms projected

end
end Proofs.Beal.VariableOrbitProjectTwistCharacter
