module

public import Proofs.Beal.VariableOrbitTwinAxisRatio
public import Proofs.Beal.VariableOrbitRankInfinityDistinct
import Mathlib.Tactic

/-! # The two axis labels 2 and 4 are independent across split places -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitTwinMinor
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRayOrbitSum (phase)
open VariableOrbitRankAxis (value)
open VariableOrbitRankInfinityDistinct (distinct)
open VariableOrbitRankProduct (δ)
variable {K : Type*} [Field K] {p q : ℕ} [hp : Fact p.Prime] [Fact q.Prime]

def X (z : K) := z + z⁻¹

theorem distinct_values {z : K} (hz : IsPrimitiveRoot z p) {a b : ℕ}
    (ne : a ≠ b) (lt : a+b < p) : X (z^a) ≠ X (z^b) := by
  have nd (x : K) (h : x≠0) : δ x=2-X x := by unfold δ X;field_simp;ring
  have ht := distinct hz ne lt
  have nz := hz.ne_zero hp.out.ne_zero
  rw [nd _ (pow_ne_zero _ nz),nd _ (pow_ne_zero _ nz)] at ht
  exact fun e => ht (by rw [e])

theorem pair {x y A B : K} (diff : x≠y)
    (e : A*(x^2-2)=B*x) (f : A*(y^2-2)=B*y) : A*(x+y)=B := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr diff)
  linear_combination e - f

theorem quadratic {x y z A B : K} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (e : A*(x^2-2)=B*x) (f : A*(y^2-2)=B*y) (g : A*(z^2-2)=B*z) :
    A=0 ∧ B=0 := by
  have b := pair xy e f
  have c := pair xz e g
  have n : A=0 := (mul_eq_zero.mp (show A*(y-z)=0 by linear_combination b-c)).resolve_right
    (sub_ne_zero.mpr yz)
  exact ⟨n,by rw [←b,n,zero_mul]⟩

variable {w : ZMod q} (hw : IsPrimitiveRoot w p) (big : 7 ≤ p)
local notation "U" => (ZMod p)ˣ
include big

theorem valid {a : ℕ} (lo : 1<a) (hi : a≤4) :
    (a:ZMod p) ≠ 0 ∧ (a:ZMod p) ≠ 1 ∧ (a:ZMod p) ≠ -1 := by
  have nz (k : ℕ) (l : 0<k) (u : k<p) : (k:ZMod p)≠0 :=
    ZMod.val_pos.mp (by rw [ZMod.val_natCast_of_lt u]; exact l)
  refine ⟨nz a (by omega) (by omega),?_,?_⟩
  · have va := ZMod.val_natCast_of_lt (show a<p by omega)
    intro he
    rw [he,ZMod.val_one] at va
    omega
  · intro he
    exact nz (a+1) (by omega) (by omega) (by rw [Nat.cast_add,Nat.cast_one,he,neg_add_cancel])

include hw

theorem independent {A B : ZMod q}
    (h : ∀ u : U, A*value (phase w (u:ZMod p)) (4:ZMod p) =
      B*value (phase w (u:ZMod p)) (2:ZMod p)) : A=0 ∧ B=0 := by
  have nz := hw.ne_zero hp.out.ne_zero
  have rt : IsPrimitiveRoot (w^2) p :=
    hw.pow_of_coprime 2 (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (by decide) (by omega))).symm
  have e (i : ℕ) (lo : 0 < i) (hi : i≤3) :
      A*(X ((w^2)^i)^2-2)=B*X ((w^2)^i) := by
    have ni : (i:ZMod p)≠0 := ZMod.val_pos.mp
      (by rw [ZMod.val_natCast_of_lt (by omega : i<p)];exact lo)
    have r := h (Units.mk0 _ ni)
    have cast (k : ℕ) (hk : k<p) : (k:ZMod p).val=k := ZMod.val_natCast_of_lt hk
    have eq : X ((w^i)^4)=X ((w^i)^2)^2-2 := by
      have nw := pow_ne_zero i nz
      generalize w^i=z at nw ⊢
      unfold X
      field_simp
      ring
    rw [pow_right_comm w 2 i,←eq]
    have c₄ : (4:ZMod p).val=4 := by simpa using cast 4 (by omega)
    have c₂ : (2:ZMod p).val=2 := by simpa using cast 2 (by omega)
    simpa only [value,phase,Units.val_mk0,cast i (by omega),c₄,c₂,X] using r
  exact quadratic (distinct_values rt (by decide : 1≠2) (by omega))
    (distinct_values rt (by decide : 1≠3) (by omega))
    (distinct_values rt (by decide : 2≠3) (by omega))
    (e 1 (by decide) (by decide)) (e 2 (by decide) (by decide)) (e 3 (by decide) (by decide))

theorem test : VariableOrbitTwinAxisRatio.Test (p:=p) w := by
  refine ⟨(2:ℕ),(4:ℕ),valid big (by decide) (by decide),valid big (by decide) (by decide),?_,?_⟩
  · intro n
    by_contra! h
    exact one_ne_zero (independent hw big (A:=1) (B:=n) (by simpa using h)).1
  · intro n
    by_contra! h
    exact one_ne_zero (independent hw big (A:=n) (B:=1)
      (by intro u;rw [one_mul];simpa using (h u).symm)).2

#print axioms independent
#print axioms test

end
end Proofs.Beal.VariableOrbitTwinMinor
