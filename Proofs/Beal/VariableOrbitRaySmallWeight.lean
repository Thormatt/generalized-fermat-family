module

public import Proofs.Beal.VariableOrbitRayNonfixed
import Mathlib.Tactic

/-! # Unramified extension reflects membership in a fixed line outside weight one -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRaySmallWeight
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableAmbient VariableWitt VariableCover VariableLocalization VariableDetection
open VariableExclusion (powerClass)
open VariableOrbitWittAction (power power_root)
open VariableOrbitWittInclude (natural)
open VariableOrbitRayTraceFixed (fixed descend)
variable {q g : ℕ} [hq : Fact q.Prime]
    {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K]
    {M : Type} [Field M] [Finite M] [CharP M q] (i : K →+* M)
local notation "φ" => VariableOrbitWittInclude.ext q
  (iterateFrobenius M q (Module.finrank (ZMod q) K))
local notation "inc" => VariableOrbitWittInclude.ext q i
local notation "D" => T q K
local notation "R" => T q M

open VariableOrbitAffineEnd (On)
open VariableKernel (classes_exponent)
variable (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
local notation "a" => VariableOrbitRayTame.coprime gen
local notation "δ" => powerMap q (power q K g a)
local notation "ι" => powerMap q inc
local notation "Δ" => powerMap q (power q M g a)

theorem quotient {G : Type*} [CommGroup G] (x y : G) {k : ℕ} (e : y^k=y) :
    x^k/y=(x/y)^k := by rw [div_pow,e]

include i gen
theorem inject {l : ℕ} (lo : 1≤l) (hi : l≤q-1) (ne : l≠1)
    {x : PowerClasses q D} (eig : δ x=x^(g^l:ℕ)) (kill : ι x=1) : x=1 := by
  by_contra nz
  have e := VariableSplitMulti.eigen_eq (classes_exponent x) nz
    (eig.symm.trans (VariableOrbitRayNonfixed.weight i a kill))
  rw [Nat.cast_pow] at e
  have pos : 0<l-1 := by omega
  have lt : l-1<q-1 := by omega
  have eq : (g:ZMod q)^(l-1)=1 := by
    apply mul_right_cancel₀ (gen.ne_zero (Nat.sub_pos_of_lt hq.out.one_lt).ne')
    rw [←pow_succ,Nat.sub_add_cancel lo,e,one_mul]
  exact lt.not_ge (Nat.le_of_dvd pos ((gen.pow_eq_one_iff_dvd _).mp eq))

omit [Algebra (ZMod q) K] in
theorem naturality (x : PowerClasses q D) : ι (δ x)=Δ (ι x) := by
  obtain ⟨v,rfl⟩ := VariableOrbitInflation.onto x
  exact congrArg (powerClass q) (Units.ext (natural q i g a (v:D)))

theorem reflects {l : ℕ} (lo : 1≤l) (hi : l≤q-1) (ne : l≠1)
    {x t : PowerClasses q D} (eig : δ x=x^(g^l:ℕ)) (fix : δ t=t) :
    On (ι t) (ι x) ↔ On t x := by
  constructor
  · rintro ⟨n,e⟩
    by_cases dead : ι x=1
    · exact ⟨0,by rw [inject i gen lo hi ne eig dead,zpow_zero]⟩
    have eq : (ι x)^(g^l:ℕ)=(ι x)^1 := by
      rw [pow_one,←map_pow,←eig,naturality i gen,e,map_zpow,←naturality i gen,fix]
    have h := VariableSplitMulti.eigen_eq (classes_exponent _) dead eq
    have ht : (t^n)^(g^l:ℕ)=t^n := by
      rw [pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff ..).mp h) (classes_exponent (t^n)),pow_one]
    refine ⟨n,div_eq_one.mp (inject i gen lo hi ne ?_ ?_)⟩
    · rw [map_div,map_zpow,fix,eig]
      exact quotient x (t^n) ht
    rw [map_div,map_zpow,e,div_self']
  · rintro ⟨n,rfl⟩
    exact ⟨n,by rw [map_zpow]⟩

#print axioms inject
#print axioms reflects

end
end Proofs.Beal.VariableOrbitRaySmallWeight
