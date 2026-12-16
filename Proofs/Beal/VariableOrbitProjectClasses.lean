module

public import Proofs.Beal.VariableOrbitProjectOdd
import Mathlib.Tactic

/-! # Signed virtual classes vanish throughout the projected division -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectClasses
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000

open NumberField IsDedekindDomain VariableCover VariableLocalization VariableCusp
open VariableExclusion (powerClass)
open VariableClassAction (action)
open VariableOrbitRayTame (gal)
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [ho : Fact (Odd q)]
variable (E : Type) [Field E] [NumberField E] [IsCyclotomicExtension {p*q} ℚ E]
    {B : Type*} [Field B] [NumberField B] [IsCyclotomicExtension {p} ℚ B] [IsCMField B]
    {v : B} (h : VariableAwayFields.Range p q) (hv : IsPrimitiveRoot v p)
open VariableAmbient VariableWitt
variable {K : Type} [Field K] [Finite K] [CharP K q] [Algebra (ZMod q) K] {w : K}
    (hw : IsPrimitiveRoot w p) (ord : orderOf (q:ZMod p) = Module.finrank (ZMod q) K)
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
    (recip : VariableOrbitRayReciprocity.Principal) (detect : VariableOrbitArtinDetect.Detect)
local notation "sm" => VariableOrbitRayTraceBranch.small E h hw
local notation "θ" => VariableAwayFields.j E h
local notation "σ₀" => AlgEquiv.toRingEquiv (gal h E gen)
local notation "Cl" => ClassGroup (𝓞 E)
open VariableOrbitProjectZero (Virtual)
open VariableOrbitCompositeKill (Table)

omit ho in
/-- A reverse weight is converted into a nonnegative exponent on
the tame generator using the exponent q of the Kummer quotient. -/
theorem weight {F : Type*} [Field F] {c y : PowerClasses q F} {i l : ℕ}
    (rev : y ^ (g^i:ℕ) = c) (dv : q-1 ∣ i+l)
    (gen : IsPrimitiveRoot (g:ZMod q) (q-1)) : y = c ^ (g^l:ℕ) := by
  rw [←rev,←pow_mul,←pow_add]
  have mod : g^(i+l) ≡ 1 [MOD q] := by
    obtain ⟨t,ht⟩ := dv
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,ht,pow_mul,
      gen.pow_eq_one,one_pow]
  rw [pow_eq_pow_of_modEq mod (VariableKernel.classes_exponent y),pow_one]

include hv gen hw ord recip detect in
/-- Even at a nonterminal multiple of q-1 the local condition can be
omitted. In particular this applies to the final class. -/
theorem vanish (base : VariableQuotient.NoInvertedClasses q B) (table : Table h.ne.symm)
    {i m : ℕ} (bound : i ≤ (q-1)*m) {c : PowerClasses q E} (virt : Virtual q c)
    (sign : powerMap q (θ).toRingHom c = c⁻¹)
    (rev : powerMap q (σ₀).toRingHom c ^ (g^i:ℕ) = c)
    (locs : i < (q-1)*m → ∀ d, powerMap q (sm d) c = 1) : c = 1 := by
  by_cases dv : q-1 ∣ i
  · apply VariableOrbitProjectZero.fixed E h hv gen base virt sign
    simpa only [pow_zero,pow_one] using weight rev (l:=0) dv gen
  have early : i < (q-1)*m := lt_of_le_of_ne bound (fun e => dv ⟨m,e⟩)
  have pos := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero dv)
  have lt := Nat.mod_lt i (Nat.sub_pos_of_lt hq.out.one_lt)
  let l := q-1 - i%(q-1)
  have lo : 0 < l := Nat.sub_pos_of_lt lt
  have hi : l < q-1 := Nat.sub_lt (Nat.sub_pos_of_lt hq.out.one_lt) pos
  have sum : q-1 ∣ i+l := by
    refine ⟨i/(q-1)+1,?_⟩
    have e := Nat.mod_add_div i (q-1)
    rw [Nat.mul_add,Nat.mul_one]
    unfold l
    omega
  have eig := weight rev sum gen
  rcases Nat.even_or_odd l with ev | od
  · exact VariableOrbitProjectEven.vanish E h hv gen table lo hi ev virt sign eig
  exact VariableOrbitProjectOdd.vanish E h hv gen hw ord recip detect base table hi od
    virt sign eig (locs early)

#print axioms weight
#print axioms vanish

end
end Proofs.Beal.VariableOrbitProjectClasses
