module

public import Proofs.Beal.VariableOrbitRankInfinitySupport
public import Proofs.Beal.VariableOrbitProjectSupport
import Mathlib.Tactic

/-! # Every finite valuation of twice the infinity parameter is a q-th power -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankInfinityVirtual
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRankProduct (δ Y Z)
open VariableOrbitRankCross (cross)
variable {K : Type*} [Field K] {g q : ℕ}
set_option maxHeartbeats 1800000
open VariableOrbitRankInfinityRatios (edge)
open VariableOrbitRankInfinityPoint (scale beta ref ordinate)
variable {p : ℕ} [hp : Fact p.Prime] {x y z j k l : K}

open NumberField IsDedekindDomain VariableCover VariableLocalization
open VariableOrbitProjectZero (Virtual)
open VariableSplitSigned (signedCharacter)

theorem identity (hg : 2*g+1=q) (two : (2:K)≠0) {C : K} (t : 2*C-1≠0) :
    2*beta g C = (2*C-1)^q / (-(C*(1-C)))^(g+1) := by
  have s : scale C=(2*C-1)^2/(-(C*(1-C))) := by rw [scale,neg_div,div_neg_eq_neg_div]
  rw [beta,s,div_pow,←pow_mul,show 2*(g+1)=q+1 by omega,pow_succ]
  simp only [div_eq_mul_inv,mul_inv]
  calc
    _ = (2*C-1)^q * ((-(C*(1-C))) ^ (g+1))⁻¹ * (2*(2:K)⁻¹) * ((2*C-1)*(2*C-1)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ two,mul_inv_cancel₀ t,mul_one,mul_one]

theorem order (hg : 2*g+1=q) (two : (2:K)≠0) {C : K}
    (t : 2*C-1≠0) {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (V : Valuation K Γ)
    (c : V C=1) (d : V (1-C)=1) :
    V (2*beta g C) = V (2*C-1)^q := by
  rw [identity hg two t,map_div₀,map_pow,map_pow,V.map_neg,map_mul,c,d,mul_one,one_pow,div_one]

variable [hq : Fact q.Prime] [ho : Fact (Odd q)]
    (E : Type*) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    (h : VariableAwayFields.Range p q)
local notation "θ" => VariableAwayFields.j E h

theorem virtuality (hg : 2*g+1=q) (σ : K →+* E)
    {C : K} (e : C=cross (δ x) (δ j) (δ k) (δ l)) (t : 2*C-1≠0)
    (hz : IsPrimitiveRoot z p) (xx : x^p=1) (jj : j^p=1) (kk : k^p=1) (ll : l^p=1)
    (ja : δ j≠δ x) (ka : δ k≠δ x) (la : δ l≠δ x)
    (jk : δ j≠δ k) (jl : δ j≠δ l) (lk : δ l≠δ k)
    {d β : E} [IsDedekindDomain (Cover q d)] (hβ : β^2=d) (ne : β≠0)
    (model : β = σ (beta g C)) (a : ClassGroup (Cover q d))
    (sign : powerMap q (θ).toRingHom (signedCharacter q hβ ne a) = (signedCharacter q hβ ne a)⁻¹) :
    Virtual q (signedCharacter q hβ ne a) := by
  apply VariableOrbitProjectSupport.virtuality E h hβ ne _ a sign
  intro P _
  let V := (P.valuation E).comap σ
  have two : (2:K)≠0 := by
    intro n
    have w := congrArg σ n
    rw [map_ofNat,map_zero] at w
    exact (two_ne_zero : (2:E)≠0) w
  have val : V C=1 ∧ V (1-C)=1 := by
    rw [e]
    exact VariableOrbitRankInfinitySupport.units V hz xx jj kk ll ja ka la jk jl lk
  refine ⟨V (2*C-1),?_⟩
  rw [model,←map_ofNat σ 2,←map_mul]
  exact order hg two t V val.1 val.2

#print axioms identity
#print axioms virtuality

end
end Proofs.Beal.VariableOrbitRankInfinityVirtual
