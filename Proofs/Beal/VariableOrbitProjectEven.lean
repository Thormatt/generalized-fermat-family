module

public import Proofs.Beal.VariableOrbitProjectZero
public import Proofs.Beal.VariableOrbitCompositeKill
import Mathlib.Tactic

/-! # Nonzero even weights of signed virtual classes -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitProjectEven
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
    {g : ℕ} (gen : IsPrimitiveRoot (g:ZMod q) (q-1))
local notation "θ" => VariableAwayFields.j E h
local notation "σ₀" => AlgEquiv.toRingEquiv (gal h E gen)
local notation "Cl" => ClassGroup (𝓞 E)
open VariableOrbitProjectZero (Virtual admissible)
open VariableOrbitCompositeKill (Table)
open VariableOrbitCompositeBridge (generator inversion tame)

include hv in
/-- This obstruction requires no local vanishing at primes over q. -/
theorem vanish (table : Table h.ne.symm) {l : ℕ} (lo : 0 < l) (hi : l < q-1)
    (ev : Even l) {c : PowerClasses q E}
    (virt : Virtual q c) (sign : powerMap q (θ).toRingHom c = c⁻¹)
    (eig : powerMap q (σ₀).toRingHom c = c^(g^l:ℕ)) : c = 1 := by
  by_contra nz
  obtain ⟨W,test⟩ := table l (by obtain ⟨t,ht⟩ := ev; omega) hi ev
  obtain ⟨C,ne,kill,inv,move⟩ := VariableOrbitRayEvenLine.extract E h hv .unramified gen
    ev (admissible virt sign _) nz eig
  let _ := IsCyclotomicExtension.Rat.isCMField E (S:={p*q})
    ⟨p*q,rfl,h.odd.trans_le (Nat.le_mul_of_pos_right p hq.out.pos)⟩
  have ha : ((g^l:ℕ):ZMod q)=(generator gen:ZMod q)^l := Nat.cast_pow _ _
  apply ne
  apply VariableOrbitCompositeEven.classes h.ne.symm h.odd ho.out
    (IsCyclotomicExtension.zeta_spec (p*q) ℚ E) (g:=generator gen) gen ha test C kill
  · rw [inversion]; exact inv
  rw [tame]; exact move

#print axioms vanish

end
end Proofs.Beal.VariableOrbitProjectEven
