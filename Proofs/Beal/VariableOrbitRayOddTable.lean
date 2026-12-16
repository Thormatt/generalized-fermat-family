module

public import Proofs.Beal.VariableOrbitRayOddPeriod
import Mathlib.Tactic

/-! # Taking the q-th power before summing over the Frobenius cycle -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRayOddTable
open Finset MonoidAlgebra
open VariableOrbitRayOddPeriod (index freq stable)
open VariableOrbitRayOddGeneral (away)
open VariableOrbitRayReduced (table)
open VariableOrbitRayOrbitSum (orbit)
open VariableOrbitRayFourier (oddPart)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {p q d : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
local notation "P" => ZMod p
local notation "Q" => ZMod q

def cycle (p q d : ℕ) [Fact p.Prime] : MonoidAlgebra (ZMod q) (ZMod p) :=
  ∑ j ∈ range d, single ((q:ZMod p)^j) 1

def hits (q d : ℕ) (x y : P) : ZMod q :=
  ∑ j ∈ range d, if x*(q:P)^j=y then 1 else 0

omit hq in
theorem ratio {x : P} (nx : x≠0) (y : P) :
    hits q d x y=freq q d (y/x) := by
  simp only [freq,hits,eq_div_iff nx,mul_comm _ x]

theorem preserve (ne : p≠q) (cop : q.Coprime (index p q)) (fixed : (q:P)^d=1)
    (x y : P) : hits q d (x^q) (y^q) = hits q d x y := by
  by_cases nx : x=0
  · have e : (0:P)=y^q ↔ 0=y := by
      exact ⟨fun h => (eq_zero_of_pow_eq_zero h.symm).symm,
        fun h => by rw [←h,zero_pow hq.out.ne_zero]⟩
    simp only [hits,nx,zero_pow hq.out.ne_zero,zero_mul,e]
  rw [ratio (pow_ne_zero _ nx),ratio nx,←div_pow,stable ne cop fixed]

theorem single_count (x y : P) (c : Q) :
    (single x c * cycle p q d).coeff y=c*hits q d x y := by
  simp only [cycle,hits,mul_sum,single_mul_single,coeff_sum,Finsupp.finsetSum_apply,
    coeff_single,Finsupp.single_apply,mul_ite,mul_one,mul_zero]

theorem raised (ne : p≠q) (cop : q.Coprime (index p q)) (fixed : (q:P)^d=1)
    (f : P → Q) (y : P) :
    (table f ^ q * cycle p q d).coeff (y^q) = (table f * cycle p q d).coeff y := by
  let _ : CharP (MonoidAlgebra Q P) q :=
    (CharP.charP_iff_prime_eq_zero hq.out).mpr (by
      rw [←map_natCast (algebraMap Q (MonoidAlgebra Q P)),CharP.cast_eq_zero Q q,map_zero])
  simp only [table,sum_pow_char,single_pow,ZMod.pow_card,sum_mul,coeff_sum,
    Finsupp.finsetSum_apply,single_count,preserve ne cop fixed]

theorem read (ne : p≠q) (f : P → Q) (y : P) :
    (table f * cycle p q d).coeff y = ∑ j ∈ range d, f (y/(q:P)^j) := by
  simp only [cycle,mul_sum,table,sum_mul,single_mul_single,mul_one,coeff_sum,
    Finsupp.finsetSum_apply,coeff_single,Finsupp.single_apply]
  refine sum_congr rfl fun j _ => ?_
  simp [←eq_div_iff (pow_ne_zero j (away ne))]

theorem folded (ne : p≠q) :
    table (orbit q d : P → Q) = table (oddPart q) * cycle p q d := by
  apply MonoidAlgebra.ext
  ext y
  rw [read ne]
  simp [orbit,table,coeff_single,Finsupp.single_apply]

#print axioms preserve
#print axioms raised
#print axioms read
#print axioms folded
end
end Proofs.Beal.VariableOrbitRayOddTable
