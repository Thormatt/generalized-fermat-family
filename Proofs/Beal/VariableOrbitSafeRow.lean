module

public import Proofs.Beal.VariableOrbitSafeDouble
import Mathlib.Tactic

/-! # Exact rows at variable multipliers

Assume p+1=hN with q dividing N. In coordinates x=bN+a, multiplication
by 2h sends x to 2(ha+b) modulo p. Folding by x ↦ p−x leaves the lower
half of this rectangle, including the appropriate part of its central row.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitSafeRow
open Finset VariableOrbitProgressionConvolution VariableOrbitSafeHalf VariableOrbitSafeDouble
noncomputable section
set_option maxHeartbeats 2000000

variable {p q h N : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    {f : R p q} {F : ZMod q → ZMod q}
local notation "U" => (ZMod p)ˣ

def slot (F : ZMod q → ZMod q) (h a b : ZMod q) : ZMod q :=
  F a * (F (2*(h*a+b)) - F a)

def part (F : ZMod q → ZMod q) (p h a b : ℕ) : ZMod q :=
  if 2*(h*a+b)<p then slot F h a b else 0

variable (m : Model f F) (e : p+1=h*N) (dv : q∣N) (d : (ZMod p)ˣ) (hd : (d:ZMod p)=2*h)
include e

omit hp in
theorem indices {a b : ℕ} (la : a<N) (lb : b<h) :
    b*N+a + ((h-1-b)*N+(N-1-a)) = p ∧
    h*a+b + (h*(N-1-a)+(h-1-b)) = p := by
  have x := congrArg (·*N) (show b+(h-1-b)+1=h by omega)
  have y := congrArg (h*·) (show a+(N-1-a)+1=N by omega)
  simp only [add_mul,mul_add,one_mul,mul_one] at x y
  omega

include dv hd in
theorem low {a b : ℕ} (la : a<N) (lb : b<h) (cut : 2*(h*a+b)<p) :
    delta F (d:ZMod p) ((b*N+a:ℕ):ZMod p) = slot F h a b := by
  have le := (indices e la lb).1
  have lt : b*N+a < p := by
    by_contra! t
    have eq : h-1-b=0 := by
      by_contra nz
      have := Nat.mul_pos (Nat.pos_of_ne_zero nz) (show 0<N by omega)
      omega
    have ea : N-1-a=0 := by omega
    have z := (indices e la lb).2
    rw [eq,ea,mul_zero] at z
    omega
  have en : (h:ZMod p)*N=1 := by
    rw [←Nat.cast_mul,←e,Nat.cast_add,Nat.cast_one,ZMod.natCast_self,zero_add]
  have mod : (d:ZMod p)*((b*N+a:ℕ):ZMod p)=((2*(h*a+b):ℕ):ZMod p) := by
    rw [hd]
    push_cast
    linear_combination 2*(b:ZMod p)*en
  have dn := (ZMod.natCast_eq_zero_iff N q).mpr dv
  rw [delta,mod,ZMod.val_natCast_of_lt lt,ZMod.val_natCast_of_lt cut]
  push_cast
  rw [dn,mul_zero,zero_add]
  rfl

include dv hd m in
theorem piece {a b : ℕ} (la : a<N) (lb : b<h) :
    delta F (d:ZMod p) ((b*N+a:ℕ):ZMod p) =
      part F p h a b + part F p h (N-1-a) (h-1-b) := by
  obtain ⟨i,j⟩ := indices e la lb
  have ne : 2*(h*a+b)≠p := by
    intro eq
    have bad := hp.out.eq_one_or_self_of_dvd 2 (by exact ⟨h*a+b,eq.symm⟩)
    have a2 : p=2 := by omega
    apply d.ne_zero
    rw [hd,←Nat.cast_two,←a2,ZMod.natCast_self,zero_mul]
  unfold part
  by_cases lt : 2*(h*a+b)<p
  · rw [ite_eq_left lt,ite_eq_right (by omega),add_zero,low e dv d hd la lb lt]
  have sm : 2*(h*(N-1-a)+(h-1-b))<p := by omega
  have opp : ((b*N+a:ℕ):ZMod p) = -(((h-1-b)*N+(N-1-a):ℕ):ZMod p) := by
    rw [←add_eq_zero_iff_eq_neg,←Nat.cast_add,i,ZMod.natCast_self]
  rw [ite_eq_right lt,ite_eq_left sm,zero_add,opp,reflect m,
    low e dv d hd (by omega : N-1-a<N) (by omega : h-1-b<h) sm]

include dv hd m in
theorem rectangle : auto f d - auto f 1 =
    2*∑ a ∈ range N, ∑ b ∈ range h, part F p h a b := by
  rw [total m,e,block,sum_comm]
  have eq : (∑ a ∈ range N, ∑ b ∈ range h,
      part F p h (N-1-a) (h-1-b)) =
      ∑ a ∈ range N, ∑ b ∈ range h, part F p h a b := by
    simp_rw [sum_range_reflect (part F p h _) h]
    exact sum_range_reflect (fun a => ∑ b ∈ range h, part F p h a b) N
  rw [two_mul]
  conv_rhs => rhs; rw [←eq]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro b hb
  exact piece m e dv d hd (mem_range.mp ha) (mem_range.mp hb)

def folded (F : ZMod q → ZMod q) (H D : ℕ) : ZMod q :=
  2*((∑ a ∈ range D, ∑ b ∈ range (2*H), slot F (2*H) a b) +
    ∑ b ∈ range H, slot F (2*H) D b)

omit e in
include m in
theorem formula {H D : ℕ} (eq : p+1=2*H*(2*D+1)) (div : q∣2*D+1)
    (k : U) (ek : (k:ZMod p)=2*(2*H)) :
    auto f k - auto f 1=folded F H D := by
  have pos : 0<H := by
    by_contra! bad
    rw [show H=0 by omega,mul_zero,zero_mul] at eq
    omega
  have t : p+1=2*(2*H*D+H) := by rw [eq];ring
  rw [rectangle m eq div k (by push_cast; exact ek),folded]
  congr 1
  rw [←sum_subset (s₁:=range (D+1)) (range_mono (by omega : D+1≤2*D+1)) _]
  · rw [sum_range_succ]
    congr 1
    · apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      have al := mem_range.mp ha
      have bl := mem_range.mp hb
      have al' := Nat.mul_le_mul_left (2*H) (show a+1≤D by omega)
      rw [mul_add,mul_one] at al'
      rw [part,ite_eq_left (by omega),Nat.cast_mul,Nat.cast_two]
    · rw [←sum_subset (s₁:=range H) (range_mono (by omega : H≤2*H)) _]
      · apply sum_congr rfl
        intro b hb
        have := mem_range.mp hb
        rw [part,ite_eq_left (by omega),Nat.cast_mul,Nat.cast_two]
      · intro b _ nb
        rw [mem_range] at nb
        rw [part,ite_eq_right (by omega)]
  · intro a _ na
    rw [mem_range] at na
    have al' := Nat.mul_le_mul_left (2*H) (show D+1≤a by omega)
    rw [mul_add,mul_one] at al'
    apply sum_eq_zero
    intro b _
    rw [part,ite_eq_right (by omega)]

#print axioms rectangle
#print axioms formula

end
end Proofs.Beal.VariableOrbitSafeRow
