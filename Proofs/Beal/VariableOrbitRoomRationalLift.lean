module

public import Proofs.Beal.VariableOrbitRoomRationalField
public import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-! # Tame Witt character values are determined by their residues -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomRationalLift
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500

open VariableWitt
variable {N q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [CharP K q]
local notation "D" => DirichletCharacter (W q K) N
local notation "U" => (ZMod N)ˣ

open VariableOrbitRoomRationalField (Rational Realizes)
set_option synthInstance.maxHeartbeats 200000

/-- A common prime-to-q torsion order makes reduction injective. -/
theorem roots {n : ℕ} (good : ¬ q ∣ n) {x y : W q K}
    (hx : x^n = 1) (hy : y^n = 1) (same : ρ q K x = ρ q K y) : x = y := by
  have nn : n ≠ 0 := fun e => good (e.symm ▸ dvd_zero q)
  have pos : ρ q K y ≠ 0 := by
    intro h
    have e := congrArg (ρ q K) hy
    rw [map_pow,map_one,h,zero_pow nn] at e
    exact zero_ne_one e
  have unit : (n:K) ≠ 0 := fun e => good ((CharP.cast_eq_zero_iff K q n).mp e)
  have nz : (∑ i ∈ Finset.range n, x^i*y^(n-1-i)) ≠ 0 := by
    intro eq
    have red := congrArg (ρ q K) eq
    simp only [map_sum,map_mul,map_pow,map_zero,same,geom_sum₂_self] at red
    exact mul_ne_zero unit (pow_ne_zero _ pos) red
  have z := geom_sum₂_mul x y n
  rw [hx,hy,sub_self] at z
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left nz)

variable [NeZero N]

omit [CharP K q] in
theorem torsion (χ : D) (u : U) : χ (u:ZMod N) ^ N.totient = 1 := by
  rw [← map_pow, ← Units.val_pow_eq_pow_val, ← ZMod.card_units_eq_totient,
    pow_card_eq_one, Units.val_one, map_one]

theorem unique (good : ¬q ∣ N.totient) {χ χ' : D}
    (same : ∀ u : U, ρ q K (χ (u:ZMod N)) = ρ q K (χ' (u:ZMod N))) :
    χ = χ' :=
  MulChar.ext fun u => roots good (torsion χ u) (torsion χ' u) (same u)

theorem fixed (good : ¬q ∣ N.totient) (χ : D) (rat : Rational χ) (u : U) :
    χ (u:ZMod N)^q = χ (u:ZMod N) := by
  refine roots good ?_ (torsion χ u) ?_
  · rw [pow_right_comm,torsion,one_pow]
  rw [map_pow,rat u]

theorem teich (good : ¬q ∣ N.totient) (χ : D) (u : U) :
    χ (u:ZMod N) = liftRoot q (ρ q K (χ (u:ZMod N))) := by
  refine roots good (torsion χ u) ?_ (residue_liftRoot q _).symm
  rw [← liftRoot_pow,← map_pow,torsion,map_one]
  exact map_one (WittVector.teichmuller q)

#print axioms roots
#print axioms torsion
#print axioms unique
#print axioms fixed
#print axioms teich

end
end Proofs.Beal.VariableOrbitRoomRationalLift
