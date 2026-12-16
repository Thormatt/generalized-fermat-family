module

public import Proofs.Beal.VariableOrbitArtinAction
public import Proofs.Beal.VariableOrbitArtinLine
public import Proofs.Beal.VariableOrbitRayOneActions
import Mathlib.Tactic

/-! # Reflection of a locally trivial tame class into a class group character -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitArtinReflect
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableCover VariableLocalization VariableAmbient
open VariableWitt VariableCusp VariableClassAction
open VariableExclusion (powerClass)
open VariableAwayFields (xi z xi_primitive z_primitive)
open VariableAwayAssembly (f_z f_xi)
open VariableAwayJointDisk (beta)
open VariableOrbitRayOrbitSum (primitive)
open VariableOrbitRayTame (gal)
open VariableOrbitRayTraceBranch (small)
open VariableOrbitMotionSign (rad)
open VariableOrbitRaySmallList (Invisible)
open scoped IsMulCommutative

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
variable {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
variable (h : VariableAwayFields.Range p q) (hw : IsPrimitiveRoot w p)
    (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
local notation "U" => (ZMod p)ˣ
local notation "sm" => small E h hw
local notation "PE" => HeightOneSpectrum (𝓞 E)
local notation "Cl" => ClassGroup (𝓞 E)
local notation "θ" => VariableAwayFields.j E h
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000

variable [ho : Fact (Odd q)]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B]
    [IsCMField B] {v : B} (hv : IsPrimitiveRoot v p) (br : Branch)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (recip : VariableOrbitRayReciprocity.Principal)
    (detect : VariableOrbitArtinDetect.Detect)
local notation "σ₀" => AlgEquiv.toRingEquiv (gal h E gen)
include ord recip detect

/-- A nontrivial invisible class of weight l forces a nonzero class group
character of weight 1−l modulo q−1, still inverted on the p-side. -/
theorem character {l : ℕ} (le : l≤q) {c : PowerClasses q E}
    (bad : Invisible E h hv br hw gen l c) :
    ∃ (G : Type) (_ : CommGroup G) (χ : Cl →* G),
      (∃ C, χ C≠1) ∧ (∀ C, (χ C)^q=1) ∧
      (∀ C, χ (action E θ C)=(χ C)⁻¹) ∧
      ∀ C, χ (action E σ₀ C)=(χ C)^(g^(q-l):ℕ) := by
  obtain ⟨adm,nz,locs,eig⟩ := bad
  obtain ⟨x,rfl,_,virt⟩ := VariableOrbitRayTop.literal E h hv br adm
  obtain ⟨L,fl,nl,al,fd,ab,split,τ,deg,nt,unram⟩ :=
    VariableOrbitArtinLine.extension E h hw ord nz locs virt
  let _ := IsCyclotomicExtension.Rat.isTotallyComplex E
    (h.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos))
  obtain ⟨χ,live,ev⟩ := VariableOrbitArtinClass.character recip detect unram nt
  have ξp := xi_primitive E h
  refine ⟨Gal(L/E),inferInstance,χ,live,fun C => VariableOrbitRayOneRadical.period L ξp nz (χ C),?_,?_⟩
  · obtain ⟨ρ,compat,cross⟩ := VariableOrbitRayOneActions.invert L ξp nz θ
      (VariableAwayFields.j_xi E h ξp.pow_eq_one) adm.2
    let neg : Gal(L/E) →* Gal(L/E) :=
      ⟨⟨fun t => t⁻¹, inv_one⟩,fun t u => mul_inv t u⟩
    exact VariableOrbitArtinAction.equivariant θ ρ compat χ unram ev neg cross
  obtain ⟨ρ,compat,cross⟩ := VariableOrbitRayOneCross.all L ξp nz σ₀
    (VariableOrbitRayTame.raise h gen E ξp.pow_eq_one) eig
  have eq : g^l*g^(q-l) ≡ g*1 [MOD q] := by
    rw [←pow_add,Nat.add_sub_of_le le,mul_one,←ZMod.natCast_eq_natCast_iff,
      Nat.cast_pow,ZMod.pow_card]
  have move (t : Gal(L/E)) (z : L) : ρ (t z)=(t^(g^(q-l):ℕ)) (ρ z) := by
    simpa only [pow_one] using cross 1 (g^(q-l)) eq t z
  exact VariableOrbitArtinAction.equivariant σ₀ ρ compat χ unram ev (powMonoidHom (g^(q-l))) move

#print axioms character

end
end Proofs.Beal.VariableOrbitArtinReflect
