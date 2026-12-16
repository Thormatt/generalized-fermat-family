module

public import Proofs.Beal.VariableOrbitCompositeEven
public import Proofs.Beal.VariableOrbitCompositeBridge
public import Proofs.Beal.VariableOrbitRayEvenLine
public import Proofs.Beal.VariableOrbitArtinReflect
import Mathlib.Tactic

/-! # One mixed table kills both members of each complementary pair of weights -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitCompositeKill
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

open VariableOrbitCompositeCertificate (Certificate)
open VariableOrbitCompositeBridge (generator inversion tame)

def Table {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (ne : p≠q) : Prop :=
  ∀ t, 1<t → t<q-1 → Even t → ∃ W, Certificate ne t W

variable {l : ℕ} {W : ℕ → ℕ} {c : PowerClasses q E}

omit [Algebra (ZMod q) K] in
theorem direct (ev : Even l) (test : Certificate h.ne.symm l W)
    (bad : Invisible E h hv br hw gen l c) : False := by
  obtain ⟨adm,nz,_,eig⟩ := bad
  obtain ⟨C,ne,kill,sign,move⟩ := VariableOrbitRayEvenLine.extract E h hv br gen ev adm nz eig
  let _ := IsCyclotomicExtension.Rat.isCMField E (S:={p*q})
    ⟨p*q,rfl,h.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  apply ne
  have ha : ((g^l:ℕ):ZMod q)=(generator gen:ZMod q)^l := Nat.cast_pow _ _
  apply VariableOrbitCompositeEven.classes h.ne.symm h.odd ho.out
    (IsCyclotomicExtension.zeta_spec (p*q) ℚ E) (g:=generator gen) gen ha test C kill
  · rw [inversion]; exact sign
  rw [tame]; exact move

include ord recip detect

theorem reflected (bound : l≤q) (test : Certificate h.ne.symm (q-l) W)
    (bad : Invisible E h hv br hw gen l c) : False := by
  obtain ⟨G,group,χ,⟨C,nz⟩,kill,sign,eig⟩ :=
    VariableOrbitArtinReflect.character E h hw ord hv br gen recip detect bound bad
  let _ := IsCyclotomicExtension.Rat.isCMField E (S:={p*q})
    ⟨p*q,rfl,h.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  apply nz
  have ha : ((g^(q-l):ℕ):ZMod q)=(generator gen:ZMod q)^(q-l) := Nat.cast_pow _ _
  refine VariableOrbitCompositeEven.dual h.ne.symm h.odd ho.out
    (IsCyclotomicExtension.zeta_spec (p*q) ℚ E) (g:=generator gen) gen ha test χ kill ?_ ?_ C
  · rw [inversion]; exact sign
  rw [tame]; exact eig

theorem clear (table : Table h.ne.symm) (low : 1<l) (high : l<q-1) :
    ¬ Invisible E h hv br hw gen l c := by
  rcases Nat.even_or_odd l with ev|od
  · obtain ⟨W,test⟩ := table l low high ev
    exact direct E h hw hv br gen ev test
  have even : Even (q-l) := by
    obtain ⟨i,e⟩ := ho.out
    obtain ⟨j,f⟩ := od
    exact ⟨i-j,by omega⟩
  obtain ⟨W,test⟩ := table (q-l) (by omega) (by omega) even
  exact reflected E h hw ord hv br gen recip detect (by omega) test

#print axioms direct
#print axioms reflected
#print axioms clear

end
end Proofs.Beal.VariableOrbitCompositeKill
