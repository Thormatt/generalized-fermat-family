module

public import Proofs.Beal.VariableOrbitOddMomentCycle
public import Proofs.Beal.VariableOrbitOddMomentNatural
import Mathlib.Tactic

/-! # Natural number evaluation of the tower sums -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitOddMomentGridNat
open Finset VariableOrbitOddMomentGrid
open VariableOrbitOddMomentNatural (total cast_total)
open VariableOrbitOddMomentCycle
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def column (q : ℕ) (T : ℕ → ℕ) (u n : ℕ) :=
  total (fun t => T ((q*t+u)%(q*(q-1)))) n % q

def seed (q : ℕ) (T : ℕ → ℕ) (u n : ℕ) :=
  column q T u (n%(q-1))

def cell (q : ℕ) (T : ℕ → ℕ) (up : Bool) (A u x : ℕ) :=
  let u' := if up then u+1 else u+q*(q-1)-1
  let w := v q up A u x
  (seed q T u' A + seed q T u w + q - seed q T u' w)%q

def sumBox (q : ℕ) (T : ℕ → ℕ) (up add : Bool) (A a m : ℕ) :=
  total (fun h => total (fun b =>
    cell q T up A (h/m) (offset q add a m (h/q) b)) (m*(q-1))) (q*m) % q

def sumBand (q : ℕ) (T : ℕ → ℕ) (up add : Bool) (A H a m : ℕ) :=
  total (fun h =>
    let z := edge q H h
    total (fun i => cell q T up A (h/m) (offset q add a m (h/q) (z+i)))
      (edge q H (h+1)-z)) (q*m) % q

variable {q : ℕ} [hq : Fact q.Prime] {P : ℕ → ZMod q} {T : ℕ → ℕ}
    {c : ZMod q} (eq : ∀ i, (T i : ZMod q) = P i*c)
include eq

theorem cast_column (u n : ℕ) :
    (column q T u n : ZMod q) =
    (∑ t ∈ range n, P ((q*t+u)%(q*(q-1)))) * c := by
  rw [column,ZMod.natCast_mod,cast_total,sum_mul]
  simp only [eq]

theorem cast_seed (u n : ℕ) : (seed q T u n : ZMod q) = V q P u n*c :=
  cast_column eq _ _

theorem cast_cell (up : Bool) (A u x : ℕ) :
    (cell q T up A u x : ZMod q) = term q P up A u x*c := by
  have le (i n k : ℕ) : seed q T i n ≤ k+q :=
    le_trans (Nat.mod_lt _ hq.out.pos).le (Nat.le_add_left _ _)
  simp only [cell,term,ZMod.natCast_mod,Nat.cast_sub (le _ _ _),Nat.cast_add,
    ZMod.natCast_self,add_zero,cast_seed eq,sub_mul,add_mul]

theorem cast_box (up add : Bool) (A a m : ℕ) :
    (sumBox q T up add A a m : ZMod q) = block q P up add A a m*c := by
  simp only [sumBox,block,ZMod.natCast_mod,cast_total,sum_mul,cast_cell eq]

theorem cast_band (up add : Bool) (A H a m : ℕ) :
    (sumBand q T up add A H a m : ZMod q) = tower q P up add A H a m*c := by
  rw [sumBand,ZMod.natCast_mod,cast_total,tower,sum_mul]
  apply sum_congr rfl
  intro h _
  rw [sum_Ico_eq_sum_range,sum_mul]
  simp only [cast_total,cast_cell eq]

#print axioms cast_box
#print axioms cast_band

end Proofs.Beal.VariableOrbitOddMomentGridNat
