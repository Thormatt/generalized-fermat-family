module

public import Proofs.Beal.VariableOrbitRankLeading
public import Proofs.Beal.VariableOrbitProjectTwistTower
import Mathlib.Tactic

/-! # A scaled division tower with its exact leading coefficient

The projected class has reading minus four times the Frobenius
difference of the sum of terminal ordinates. At the chosen point
only disk zero contributes. -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRankRationalTower
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

open VariableCover (Cover pointIdealClass powers PowerClasses)
open VariableLocalization (classMap powerMap)
open VariableOrbitProjectTwistPoint (A)
open VariableOrbitProjectSimple (scale ramification)
open VariableOrbitProjectSignal (minus plus)
open VariableSplitThirdChain (D D_apply)
open VariableOrbitRankLeading (Reads)

variable {R K k : Type*} [CommRing R] [Field K] [Field k] [Algebra R k]
    {red : R →+* K} {φ : R →+* R} {ψ : k →+* k}
local notation "ι" => algebraMap R k

theorem projected {q : ℕ} [Fact q.Prime] [CharP K q] {π : R}
    (zero : red (π^(q-1))=0) (fixed : φ π=π) (fro : ∀ w, red (φ w)=red w^q)
    (comp : ∀ w, ψ (algebraMap R k w)=algebraMap R k (φ w))
    {I : Type*} [Fintype I] {u : I → R} {a : I → K} {t : kˣ}
    (lead : ∀ i, ∃ v, u i=π^(q-1)*v ∧ red v=a i)
    (eq : (t:k)=ι (minus u)/ι (plus u)) :
    let z := QuotientGroup.mk' (powers q k) t
    Reads q red π (z^2 / powerMap q ψ (z^2)) (-4*((∑ i, a i)-(∑ i, a i)^q)) := by
  intro z
  obtain ⟨h,k'⟩ := VariableOrbitProjectSignal.read zero
    (by rw [map_pow,fixed] : φ (π^(q-1))=π^(q-1)) fro lead
  refine ⟨t^2 / (Units.map ψ.toMonoidHom t)^2,_,_,_,_,?_,?_,h,k',?_⟩
  · rw [map_div,map_pow,map_pow,map_pow]
    rfl
  · rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,
      Units.coe_map,show ψ.toMonoidHom (t:k)=ψ t from rfl,eq,map_div₀,comp,comp]
    simp only [map_pow,map_mul,div_pow,mul_pow]
    simp only [div_eq_mul_inv,mul_inv,inv_inv]
    ac_rfl
  · ring

variable [IsDomain R] [CharZero k] [IsFractionRing R k]
    {g : ℕ} [hp : Fact (2*g+1).Prime] {ξ : R}
    [IsAdicComplete (Ideal.span {1-ξ}) R] [Fact (Odd (2*g+1))]
    (surj : Function.Surjective red) (ker : ∀ a, red a=0 ↔ 1-ξ ∣ a)
    (hξ : IsPrimitiveRoot ξ (2*g+1))
    {β d : k} [IsDedekindDomain (Cover (2*g+1) d)] (hβ : β^2=d) (ne : β≠0)
    (fix : φ ξ=ξ) (fro : ∀ w, red (φ w)=red w^(2*g+1))
    (comp : ∀ w, ψ (algebraMap R k w)=algebraMap R k (φ w))
    (hd : ψ d=d) (fixβ : ψ β=β)
    {m : ℕ} (hg : 3≤g) (hm : 2≤m)
    {x : k} {y v : R} (yv : y=((2*g+1:ℕ):R)^m*v)
    (point : x^(2*g+1)=(β*algebraMap R k y)^2-d)
local notation "J" => ClassGroup (Cover (2*g+1) d)
local notation "π" => 1-ξ
local notation "F" => classMap (2*g+1) ψ hd
local notation "P₀" => pointIdealClass x (β*ι y) point
local notation "χ" => VariableSplitSigned.signedCharacter (2*g+1) hβ ne

include surj ker hξ fix fro comp fixβ hg hm yv

theorem tower : ∃ U T : J, U^((2*g+1)^(m-1))=P₀/T ∧ T^2=1 ∧
    Reads (2*g+1) red π (χ (D F (U^2)))
      (-4*red (scale ξ g)*(red v-red v^(2*g+1))) := by
  have hi := IsFractionRing.injective R k
  obtain ⟨b,hb,T,two,base⟩ :=
    VariableOrbitProjectTwistStart.base surj ker hξ ι hi hβ ne hg hm yv point
  obtain ⟨u,hu,lead⟩ :=
    VariableOrbitProjectTwistDivision.iterate surj ker hξ ι hi hβ ne hb hg hm v
  refine ⟨A surj ker hξ ι hi hβ ne hb u,T,hu.trans base,two,?_⟩
  have one := VariableOrbitProjectCyclotomic.one ker
  let _ := VariableOrbitProjectSimple.char hξ one
  have nz : π≠0 := sub_ne_zero.mpr (hξ.ne_one hp.out.one_lt).symm
  have fixed : φ π=π := by rw [map_sub,map_one,fix]
  have cfix : red (scale ξ g)^(2*g+1)=red (scale ξ g) := by
    have h := congrArg φ (ramification hξ)
    rw [map_natCast,map_mul,map_pow,fixed,ramification hξ] at h
    rw [←fro,mul_left_cancel₀ (pow_ne_zero _ nz) h.symm]
  let a (i : Fin g) := if i.val=0 then red (scale ξ g)*red v else 0
  have sum : ∑ j, a j = red (scale ξ g)*red v := by
    let i : Fin g := ⟨0,by omega⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact ite_eq_left rfl
    intro j _ diff
    exact ite_eq_right (fun h => diff (Fin.ext h))
  obtain ⟨t,ht,et⟩ := VariableOrbitProjectTwistCharacter.vector surj ker hξ ι hi hβ ne hb u
  have move (Z : J) : χ (F Z) = powerMap (2*g+1) ψ (χ Z) :=
    VariableSplitCoverAction.signed_character_map (2*g+1) ψ hd ne ne fixβ hβ hβ _
  rw [D_apply,map_div,move,map_pow,et]
  have digit := projected (a:=a) (u:=fun i => π^(g+1)*u i) (VariableOrbitRankLeading.zero ker)
    fixed fro comp lead ht
  dsimp only at digit
  rw [sum,mul_pow,cfix,←mul_sub,←mul_assoc] at digit
  exact digit

#print axioms projected
#print axioms tower

end
end Proofs.Beal.VariableOrbitRankRationalTower
