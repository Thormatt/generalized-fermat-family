module

public import Proofs.Beal.VariableOrbitRayOddBoth
import Mathlib.Tactic

/-! # Opposite trace outcomes above the short-degree range

At q=3, p=11 gives an obstruction in degree 5. At the same q and
p=23 the entire traced infinity tangent vanishes in degree 11.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOddExample
open VariableOrbitRayOrbitSum VariableOrbitRayOddBoth
open VariableOrbitRayObstruction (Relations)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem order_eleven : orderOf (3:ZMod 11)=5 := orderOf_eq_prime (by decide) (by decide)

theorem order_twenty_three : orderOf (3:ZMod 23)=11 := orderOf_eq_prime (by decide) (by decide)

theorem eleven_row : orbit 3 5 (1:ZMod 11)=1 := by decide +kernel

theorem twenty_three_rows : ∀ i : ZMod 23, orbit 3 11 i=0 := by decide +kernel

variable {K : Type*} [Field K] [Finite K] [Algebra (ZMod 3) K] {w : K}

theorem eleven (hw : IsPrimitiveRoot w 11) (deg : Module.finrank (ZMod 3) K=5) :
    ¬Relations (fun i : ZMod 11 => traced 3 w i) := by
  rw [iff_nonzero hw (by decide) (by decide),deg]
  exact ⟨1,by rw [eleven_row];exact one_ne_zero⟩

theorem twenty_three (hw : IsPrimitiveRoot w 23) (deg : Module.finrank (ZMod 3) K=11) :
    Relations (fun i : ZMod 23 => traced 3 w i) ∧ ∀ i : ZMod 23, traced 3 w i=0 := by
  have zero : ∀ i:ZMod 23, orbit 3 (Module.finrank (ZMod 3) K) i=0 := by
    rw [deg];exact twenty_three_rows
  exact ⟨(iff_zero hw (by decide) (by decide)).mpr zero,traced_zero hw (by decide) zero⟩

#print axioms order_eleven
#print axioms order_twenty_three
#print axioms eleven_row
#print axioms twenty_three_rows
#print axioms eleven
#print axioms twenty_three
end
end Proofs.Beal.VariableOrbitRayOddExample
