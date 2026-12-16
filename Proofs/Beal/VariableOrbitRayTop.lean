module

public import Proofs.Beal.VariableOrbitRayTopOrder
public import Proofs.Beal.VariableOrbitRayTopClass
public import Proofs.Beal.VariableOrbitRayTopTame
public import Proofs.Beal.VariableOrbitRaySmallTests
public import Proofs.Beal.VariableOrbitRaySigned
public import Proofs.Beal.VariableOrbitClassInput
import Mathlib.Tactic

/-! # Elimination of the fixed top line by descent to prime conductor -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayTop

open NumberField VariableCover VariableLocalization VariableCusp
open VariableExclusion (powerClass)
open VariableSplitTameCriterion (Admissible)
open VariableAwayAssembly (embed)
open VariableAwayJointDisk (beta)
open VariableAwayFields (xi_primitive j_xi)
open VariableOrbitRayTame (gal)
open VariableOrbitRaySmallTests (Lines)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    [IsCMField B] {v : B}
variable (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p) (br : Branch)
variable {K : Type} [Field K] [Finite K] [CharP K q] {w : K} (hw : IsPrimitiveRoot w p)
variable {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))

local notation "θ" => VariableAwayFields.j E h
local notation "β₀" => beta E h hv br
local notation "σ₀" => RingEquiv.toRingHom (AlgEquiv.toRingEquiv (gal h E gen))
local notation "cc" => AlgEquiv.toRingEquiv (IsCMField.complexConj B)

/-- Choose an exactly inverted representative, retaining every order.
The conductor primes have order zero by inertia. The three possible
dyadic orders of 2β are all multiples of q. -/
theorem literal {c : PowerClasses q E} (adm : Admissible q β₀ (θ).toRingHom c) :
    ∃ y : Eˣ, powerClass q y = c ∧ VariableExclusion.Admissible q θ y := by
  obtain ⟨y,inv,eq⟩ := VariableOrbitAdmissible.inverted θ
    (VariableOrbitRaySigned.involutive E h) adm.2
  refine ⟨y,eq,inv,?_⟩
  exact VariableExceptional.orders θ (xi_primitive E h)
    (j_xi E h (xi_primitive E h).pow_eq_one)
    (hp.out.odd_of_ne_two (ne_of_gt h.odd)) (VariableAwayJointDisk.root E h hv)
    (VariableAwayJointDisk.scale E h hv br) (β:=β₀) rfl y inv
    (VariableOrbitSevenVirtual.orders_of_virtual adm.1 eq)

/-- The norm of a tame-fixed class restricts to its (q−1)-st power.
The descended virtual element is killed by the minus-class test in B. -/
theorem fixed (classes : VariableQuotient.NoInvertedClasses q B)
    {c : PowerClasses q E} (adm : Admissible q β₀ (θ).toRingHom c)
    (fix : powerMap q σ₀ c = c) : c = 1 := by
  obtain ⟨y,rfl,inv,virt⟩ := literal E h hv br adm
  let _ : Algebra B E := (embed E h hv).toAlgebra
  let _ := IsCyclotomicExtension.isAbelianGalois {p*q} ℚ E
  let _ := IsGalois.tower_top_of_isGalois ℚ B E
  have deg : Module.finrank B E = q-1 := VariableTransfer.degree_eq h.ne.symm
  let τ : Gal(E/B) :=
    { (gal h E gen).toRingEquiv with commutes' := VariableOrbitRayCurve.tame_embed E h hv gen }
  have raised := VariableOrbitRayTame.raise h gen E (xi_primitive E h).pow_eq_one
  let x := VariableOrbitRayTopTame.norm B y
  have norm : powerMap q (algebraMap B E) (powerClass q x) = powerClass q y^(q-1) :=
    VariableOrbitRayTopTame.norm_class deg (xi_primitive E h) gen τ raised y fix
  have good : VariableExclusion.Admissible q cc x := by
    refine ⟨VariableOrbitRayTopTame.norm_inverted deg (xi_primitive E h) gen τ raised θ cc
      (VariableAwayFields.restrict E h (algebraMap B E)) (VariableOrbitRayTame.commute h gen E)
        y inv,?_⟩
    rw [← map_pow] at norm
    refine VariableOrbitRayTopOrder.descend (by rw [deg]; exact Nat.sub_lt hq.out.pos one_pos)
      norm ?_
    intro Q
    rw [Units.val_pow_eq_pow_val,map_pow,WithZero.log_pow,nsmul_eq_mul]
    exact dvd_mul_of_dvd_right (virt Q) _
  have kill := VariableOrbitRayTopClass.trivial (hp.out.odd_of_ne_two (ne_of_gt h.odd))
    ((Nat.coprime_primes hq.out hp.out).mpr h.ne) classes good
  rw [kill,map_one] at norm
  calc
    powerClass q y = powerClass q y ^ (q-1) * powerClass q y := by
      rw [← norm]
      exact (one_mul (powerClass q y)).symm
    _ = 1 := by rw [←pow_succ,Nat.sub_add_cancel hq.out.pos,VariableKernel.classes_exponent]

theorem excluded (classes : VariableQuotient.NoInvertedClasses q B)
    (V : Eˣ) (c : PowerClasses q E) : ¬ Lines E h hv br hw gen V (q-1) c := by
  rintro ⟨_,_,adm,nz,_,eig⟩
  apply nz
  apply fixed E h hv br gen classes adm
  rw [eig]
  have mod : g^(q-1) ≡ 1 [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,gen.pow_eq_one]
  exact (pow_eq_pow_of_modEq mod (VariableKernel.classes_exponent c)).trans (pow_one _)

theorem of_inverse {L : ℕ → ℕ} (test : VariableOrbitJacobiLinear.Certificate q
    (-1 : (ZMod p)ˣ) L) (V : Eˣ) (c : PowerClasses q E) :
    ¬ Lines E h hv br hw gen V (q-1) c :=
  excluded E h hv br hw gen (VariableOrbitClassInput.of_inverse hv h.odd ho.out test) V c

#print axioms literal
#print axioms fixed
#print axioms excluded
#print axioms of_inverse

end
end Proofs.Beal.VariableOrbitRayTop
