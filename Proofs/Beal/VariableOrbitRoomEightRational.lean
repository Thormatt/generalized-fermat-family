module

public import Proofs.Beal.VariableOrbitRoomEight
public import Proofs.Beal.VariableOrbitRankRational
import Mathlib.Tactic

/-! # Independence of the eight rational tangent inputs

The first eight rays may overlap their doubles. The smallest index with
nonzero coefficient cannot be hit by any of the active doubles.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomEightRational
noncomputable section

open Finset
open VariableOrbitRankOrbit (tangent)
open VariableOrbitRankRational (value doubled)
open VariableOrbitRoomEight (ray ray_ne rays)
open VariableOrbitJacobiLinear (Certificate)

set_option maxHeartbeats 1400000

variable {p q : ℕ} [Fact q.Prime] {K : Type*} [Field K] [Algebra (ZMod q) K]
local notation "Q" => ZMod q

def first (i : Fin 8) : Fin 16 := ⟨i.val,by omega⟩
def second (i : Fin 8) : Fin 16 := ⟨2*i.val+1,by omega⟩
def labels (p : ℕ) (i : Fin 8) := ray p (first i)

theorem triangular {v : Fin 16 → K} (basis : LinearIndependent Q v) :
    LinearIndependent Q (fun i => 2*v (second i) - v (first i)) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c eq
  let push (f : Fin 8 → Fin 16) (u : Fin 8 → Q) (j : Fin 16) : Q :=
    ∑ i, if f i=j then u i else 0
  have move (f : Fin 8 → Fin 16) (u : Fin 8 → Q) :
      ∑ j, push f u j • v j = ∑ i, u i • v (f i) := by
    simp only [push,Finset.sum_smul,ite_smul,zero_smul]
    rw [sum_comm]
    simp
  let w (j : Fin 16) := push second (fun i => c i*2) j - push first c j
  have h : ∑ j, w j • v j = 0 := by
    simp only [w,sub_smul,sum_sub_distrib,move]
    simpa only [Algebra.smul_def,map_mul,map_ofNat,mul_assoc,mul_sub,sum_sub_distrib] using eq
  intro i
  by_contra bad
  let S := univ.filter (fun j => c j ≠ 0)
  have pos : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
  let k := S.min' pos
  have nk := (mem_filter.mp (S.min'_mem pos)).2
  have off : push second (fun j => c j*2) (first k) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    split_ifs with e
    · have lt : j < k := by
        have ej := congrArg Fin.val e
        change 2*j.val+1=k.val at ej
        change j.val < k.val
        rw [←ej]
        omega
      have zero : c j = 0 := by
        by_contra nz
        exact lt.not_ge (S.min'_le j (mem_filter.mpr ⟨mem_univ _,nz⟩))
      simp only [zero,zero_mul]
    · rfl
  have on : push first c (first k) = c k := by
    have inj : Function.Injective first := fun _ _ e => Fin.ext (congrArg (fun a : Fin 16 => a.val) e)
    simp [push,inj.eq_iff]
  have z := Fintype.linearIndependent_iff.mp basis w h (first k)
  change push second _ (first k) - push first c (first k) = 0 at z
  rw [off,on,zero_sub,neg_eq_zero] at z
  exact nk z

variable [Fact p.Prime] {w : K}

theorem label_double (p : ℕ) (i : Fin 8) : 2*labels p i = ray p (second i) := by
  change 2*((i.val+1:ℕ) : ZMod p) = ((2*i.val+1+1:ℕ) : ZMod p)
  rw [show 2*i.val+1+1=2*(i.val+1) by omega,Nat.cast_mul,Nat.cast_ofNat]

theorem agreement (hw : IsPrimitiveRoot w p) (big : 32<p) :
    (fun i => value w (labels p i)) =
      (fun i => 2*tangent w (ray p (second i)) - tangent w (ray p (first i))) := by
  funext i
  have nz : 2*labels p i ≠ 0 := (label_double p i).trans_ne (ray_ne big _)
  exact (doubled hw nz).trans
    (congrArg (fun u => 2*tangent w u - tangent w (labels p i)) (label_double p i))

theorem independent (hw : IsPrimitiveRoot w p) (big : 32<p) (ne : p≠q) (large : 2<q)
    {l : ℕ → ℕ} (base : Certificate q (-1:(ZMod p)ˣ) l)
    (degree : Odd (orderOf (q:ZMod p))) (size : 2*orderOf (q:ZMod p)=p-1) :
    LinearIndependent Q (fun i => value w (labels p i)) := by
  rw [agreement hw big]
  exact triangular (v:=fun i => tangent w (ray p i)) (rays hw big ne large base degree size)

#print axioms triangular
#print axioms label_double
#print axioms agreement
#print axioms independent

end
end Proofs.Beal.VariableOrbitRoomEightRational
