module

public import Proofs.Beal.VariableOrbitRoomKernel
public import Proofs.Beal.VariableOrbitProjectOrder
public import Proofs.Beal.VariableOrbitProjectResidue
import Mathlib.Tactic

/-! # Evaluating the polynomial obstruction before and after reduction -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomEval
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open Polynomial
open VariableAmbient VariableIntegral
open VariableLocalMatrix (scalar Truncated)
open VariableOrbitProjectResidue (red)
open VariableOrbitRayOrbitSum (phase)
open VariableOrbitRayTraceBranch (small)
open VariableAwayFields (z xi)
open NumberField
set_option maxHeartbeats 2500000
set_option maxRecDepth 8200

variable {R S : Type*} [CommRing R] [CommRing S]

def pair (q : ℕ) (F : ℤ[X]) (u t : R) : R :=
  aeval (u*t) F * aeval (u*t^(q-1)) F

def cross (p q : ℕ) (F : ℤ[X]) (u v t : R) : R :=
  pair q F u t * pair q F (v^(p-1)) t

theorem eval_map (f : R →+* S) (F : ℤ[X]) (u : R) : f (aeval u F) = aeval (f u) F :=
  (aeval_algHom_apply f.toIntAlgHom u F).symm

theorem pair_map (f : R →+* S) (q : ℕ) (F : ℤ[X]) (u t : R) :
    f (pair q F u t)=pair q F (f u) (f t) := by
  simp only [pair,map_mul,eval_map,map_pow]

theorem cross_map (f : R →+* S) (p q : ℕ) (F : ℤ[X]) (u v t : R) :
    f (cross p q F u v t)=cross p q F (f u) (f v) (f t) := by
  simp only [cross,map_mul,pair_map,map_pow]

variable {K : Type} [Field K] [Finite K] (p q : ℕ) [Fact q.Prime] [CharP K q]

def localCross (F : ℤ[X]) (u v : K) :=
  cross p q F (zOrder q u) (zOrder q v) (xiOrder q K)

def jet (F : ℤ[X]) (u v : K) : Truncated q K :=
  cross p q F (scalar q u) (scalar q v) (1 + VariableLocalMatrix.T q K)

def residue (F : ℤ[X]) (u v : K) : K := cross p q F u v 1

theorem red_cross (F : ℤ[X]) (u v : K) :
    red q K (localCross p q F u v) = residue p q F u v := by
  rw [localCross,cross_map,VariableOrbitProjectResidue.red_z,
    VariableOrbitProjectResidue.red_z,VariableOrbitProjectResidue.red_xi]
  rfl

theorem reduce_cross (F : ℤ[X]) (u v : K) :
    reduce q K (localCross p q F u v) = jet p q F u v := by
  rw [localCross,cross_map,reduce_z,reduce_z,reduce_xi]
  rfl

theorem field_cross (F : ℤ[X]) (u v : K) :
    (localCross p q F u v : T q K) = cross p q F (Z q u) (Z q v) (ξ q K) := by
  change (order q K).val.toRingHom (cross p q F _ _ _) = _
  rw [cross_map]
  exact congrArg (cross p q F (Z q u) (Z q v)) (xi_val q K)

/-- All operations in this predicate take place over K and K[t]/(t^(q-1)). -/
def Test (F : ℤ[X]) (u : K) : Prop :=
  residue p q F u (u^q) ≠ 0 ∧
  scalar q (residue p q F u (u^q)) * jet p q F (u^q) u ≠
    scalar q (residue p q F (u^q) u) * jet p q F u (u^q)

#print axioms cross_map
#print axioms red_cross
#print axioms reduce_cross
#print axioms field_cross

end
end Proofs.Beal.VariableOrbitRoomEval
