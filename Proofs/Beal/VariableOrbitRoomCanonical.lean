module

public import Proofs.Beal.VariableOrbitRoomSupport
public import Proofs.Beal.VariableOrbitRoomCorrelation
public import Proofs.Beal.VariableOrbitRoomCarry
import Mathlib.Tactic

/-! # A canonical finite Jacobi table from any vector in the determinant kernel -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCanonical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRoomJacobi (Table)
open VariableOrbitRoomLog (hist)
open VariableOrbitRoomNull (lower weight)
open VariableOrbitRoomCorrelation (offset correlation)
open VariableOrbitCMLine (space)
open VariableOrbitCMKernel (kernel)
open VariableAwayFields (Range)

variable {p q ℓ : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [Fact ℓ.Prime]
    (h : Range p q)
local notation "U" => (ZMod (p*q))ˣ

def table (large : 2<q) {v : U → ZMod q} (hv : v ∈ space q (kernel h))
    {r : ZMod ℓ} (hr : IsPrimitiveRoot r (p*q))
    (k : U) (hk : IsUnit ((k:ZMod (p*q))+1)) : Table (p*q) q ℓ := by
  have big : 2 < p*q := lt_of_lt_of_le h.odd (Nat.le_mul_of_pos_right p hq.out.pos)
  let _ : Fact (1<p*q) := ⟨by omega⟩
  exact {
    coeff := hist hr k
    weight := weight v
    support := lower k
    offset := offset (p*q) ℓ
    root := r
    large := big
    prim := hr
    tame := VariableOrbitRoomSupport.tame hr
    correlation := correlation hr k hk big
    cop := VariableOrbitRoomNull.cop v
    lookup := VariableOrbitRoomSupport.lookup hr k
    opposite := VariableOrbitRoomSupport.opposite k
    rows := VariableOrbitRoomCarry.rows h large hv k hk }

#print axioms table

end
end Proofs.Beal.VariableOrbitRoomCanonical
