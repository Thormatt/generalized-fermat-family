module

public import Proofs.Beal.VariableOrbitShiftInteger
public import Proofs.Beal.VariableOrbitDiagonalFamily
import Mathlib.Tactic

/-! # The signed family without an ordinary axis score

The shifted obstruction supplies the axis exclusion directly. The
restricted slope criteria and the remaining ray inputs are unchanged.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitShiftFamily
open NumberField
open VariableOrbitJacobiLinear (Certificate)
open VariableOrbitRayOrbitSum (primitive)
open VariableOrbitCompositeFamily (primitive_generator)
open VariableOrbitJacobiInterior (Laws)
open VariableOrbitDiagonalFamily (Common)
open VariableMultiples (Excluded)
noncomputable section
set_option maxHeartbeats 5300000
set_option maxRecDepth 9000

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "U" => (ZMod p)ˣ
local notation "d₀" => orderOf (q:ZMod p)
local notation "B" => CyclotomicField p ℚ
local notation "E" => CyclotomicField (p*q) ℚ
local notation "K" => GaloisField q d₀
local notation "hv" => IsCyclotomicExtension.zeta_spec p ℚ B

local instance cyclo (n : ℕ) [NeZero n] : IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) :=
  CyclotomicField.isCyclotomicExtension n ℚ

theorem integer (laws : Laws) (H : Common p q)
    (weights : ∃ W, Certificate q (-1:U) W) (degree : Odd d₀)
    (axis : ∀ {a b : ℤ} {k : ℕ}, IsCoprime a b → (q:ℤ)^2 ∣ b →
      VariableOrbitProjectAxisLinear.Data p q k a b (IsCyclotomicExtension.zeta p ℚ B) →
      False) : Excluded p q := by
  let _ := IsCyclotomicExtension.Rat.isCMField B (S:={p}) ⟨p,rfl,H.range.odd⟩
  let _ : Fact (Odd q) := ⟨H.odd⟩
  obtain ⟨W,test⟩ := weights
  obtain ⟨g,gen⟩ := primitive_generator q
  obtain ⟨w,hw⟩ := VariableOrbitJacobiFamily.root H.range
  have ord := (GaloisField.finrank q (VariableOrbitJacobiFamily.positive H.range).ne').symm
  have large : 2<q := by
    have := hq.out.two_le
    obtain ⟨n,e⟩ := H.odd
    omega
  obtain ⟨d,A,c,dual⟩ := H.digits
  obtain ⟨classes,detect⟩ := VariableOrbitRayUnitFoldTest.both hv H.range.ne large d dual
    (laws.base.real p H.large B)
  intro a b c nz prim
  exact VariableOrbitShiftInteger.excluded E H.range hv H.odd hw gen test
    (VariableOrbitDiagonalEntry.enter hv H.range H.odd H.slope test H.sieve classes detect)
    ord (ord ▸ degree) (VariableOrbitRayLinux.trace_pq laws.base.artin p q _ E)
    (fun t i => H.visible t (primitive hw (Units.ne_zero i)))
    (VariableOrbitShiftReady.inputs E H.range hv hw gen ⟨laws.base.artin,laws.detect⟩
      ord test H.table) axis nz prim

#print axioms integer
end
end Proofs.Beal.VariableOrbitShiftFamily
