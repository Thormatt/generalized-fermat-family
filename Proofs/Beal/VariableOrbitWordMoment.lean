module

public import Proofs.Beal.VariableOrbitWordObstruction
import Mathlib.Tactic

/-! # Two vanishing moments remove the orbit and coprimality constraints -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitWordMoment
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitPairTransfer VariableOrbitWordTransfer VariableOrbitWordRatio
variable {G : Type*} [CommGroup G] (R : G →* G) (A : Subgroup G)
  {q n : ℕ} {h d : G}

def moment (w : List (ℕ × ℤ)) : ℤ := (w.map fun t => ((2:ℤ)^t.1-1)*t.2).sum

/-- In the quotient, the affine progression has initial ratio h/Rh.
The exponent on that ratio accumulates as 1+2+⋯+2^(i-1). -/
theorem progression (odd : Nat.Coprime 2 q) (tors : ∀ z : G, z^q=1)
    (br : Branch R h d) (images : ∀ i < n, R^[i] d ∈ A)
    {i : ℕ} (le : i≤n) :
    R^[i] h / h * ratio R h ^ ((2:ℤ)^i-1) ∈ A := by
  induction i with
  | zero => simp
  | succ i ih =>
    have comm (j : ℕ) : R^[j] (ratio R h)=ratio R (R^[j] h) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',ratio,map_div,ratio]
    have z := chain R A (x:=ratio R h) i (by
      intro j hj
      rw [Function.iterate_succ_apply',comm]
      apply step R A odd tors (shift R br j) (images j (by omega))
      simpa only [Function.iterate_succ_apply'] using images (j+1) (by omega))
    rw [comm,show ratio R (R^[i] h)=R^[i] h/R (R^[i] h) from rfl] at z
    have add : (2:ℤ)^(i+1)-1=2^i-1+↑((2:ℕ)^i) := by push_cast;ring
    rw [Function.iterate_succ_apply',add,zpow_add,zpow_natCast]
    convert A.mul_mem (ih (by omega)) z using 1
    rw [div_div_eq_mul_div,mul_comm ((ratio R h) ^ ((2:ℕ)^i)),mul_div_right_comm,
      mul_mul_mul_comm (R^[i] h / h),mul_comm (R^[i] h / h),div_mul_div_cancel]

theorem weighted (odd : Nat.Coprime 2 q) (tors : ∀ z : G, z^q=1)
    (br : Branch R h d) (images : ∀ i < n, R^[i] d ∈ A)
    (w : List (ℕ × ℤ)) (width : ∀ t ∈ w, t.1 ≤ n) :
    word R h w / h^((w.map Prod.snd).sum) * ratio R h ^ moment w ∈ A := by
  induction w with
  | nil => simp [word,moment]
  | cons t w ih =>
    obtain ⟨i,c⟩ := t
    have m := A.zpow_mem (progression R A odd tors br images
      (i:=i) (width (i,c) (List.mem_cons_self ..))) c
    have mw := ih (fun u hu => width u (List.mem_cons_of_mem _ hu))
    rw [mul_zpow,div_zpow,←zpow_mul] at m
    have mo : moment ((i,c)::w)=((2:ℤ)^i-1)*c+moment w := rfl
    simp only [word,mo,List.map_cons,List.sum_cons,zpow_add]
    rw [mul_div_mul_comm,mul_mul_mul_comm]
    exact A.mul_mem m mw

theorem project (odd : Nat.Coprime 2 q) (tors : ∀ z : G, z^q=1)
    (br : Branch R h d) (images : ∀ i < n, R^[i] d ∈ A)
    (u : List (ℕ × ℤ)) (width : ∀ t ∈ u, t.1 ≤ n)
    (sum : (q:ℤ) ∣ (u.map Prod.snd).sum) (extra : (q:ℤ) ∣ moment u) :
    word R h u ∈ A := by
  have e := weighted R A odd tors br images u width
  obtain ⟨k,hk⟩ := sum
  obtain ⟨j,hj⟩ := extra
  rwa [hk,hj,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,tors,tors,one_zpow,one_zpow,
    div_one,mul_one] at e

#print axioms progression
#print axioms project

end
end Proofs.Beal.VariableOrbitWordMoment
