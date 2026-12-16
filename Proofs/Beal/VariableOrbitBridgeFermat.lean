module

public import Proofs.Beal.VariableOrbitBridgeCollisions
public import Proofs.Beal.VariableOrbitRayShiftScalar
import Proofs.Beal.VariableSlope
import Mathlib.Tactic

/-! # Fermat quotients distinguish the sum differences of colliding products

Work over the integers through the division by q. After reduction modulo q
the relation is valid on the whole line, even when its parameter is zero.
-/

@[expose] public section
namespace Proofs.Beal.VariableOrbitBridgeFermat
open VariableOrbitRayShiftScalar (fermat)
open VariableOrbitBridgeCollisions
set_option maxHeartbeats 1400000

variable {q : ℕ} [hq : Fact q.Prime]
local notation "F" => ZMod q

def OnLine (c : F) (a : ℕ) : Prop := ((a:F)-1)*c + (a:F)*fermat a q = 0

private theorem expansion {a : ℕ} (pos : 0 < a) (small : a < q) :
    (a:ℤ)^q = a + (q:ℤ) * (a * (fermat a q:ℤ)) := by
  have cop := (hq.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt pos small)).symm
  have e := Nat.ModEq.pow_card_sub_one_eq_one hq.out cop
  have le : 1 ≤ a^(q-1) := one_le_pow₀ pos
  have h : a^(q-1) = 1+q*fermat a q := by
    rw [fermat, Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' le).mp e.symm), Nat.add_sub_of_le le]
  have lift : (a:ℤ)^(q-1) = 1+(q:ℤ)*fermat a q := by exact_mod_cast h
  rw [show (a:ℤ)^q = (a:ℤ)^(q-1)*a by rw [←pow_succ,Nat.sub_add_cancel hq.out.one_le],
    lift]
  ring

private theorem pair {a b : ℕ} (ha : 0 < a ∧ a < q) (hb : 0 < b ∧ b < q) :
    ((a:ℤ)*b)^q = (a:ℤ)*b + (q:ℤ)*((a:ℤ)*b*((fermat a q:ℤ)+fermat b q)) +
      (q:ℤ)^2 * ((a:ℤ)*b*fermat a q*fermat b q) := by
  rw [mul_pow, expansion ha.1 ha.2, expansion hb.1 hb.2]
  ring

/-- If ab−uv = qj, then j + ab(Q(a)+Q(b)) − uv(Q(u)+Q(v)) vanishes mod q. -/
theorem carry {a b u v : ℕ} {j : ℤ}
    (ha : 0 < a ∧ a < q) (hb : 0 < b ∧ b < q)
    (hu : 0 < u ∧ u < q) (hv : 0 < v ∧ v < q)
    (eq : (q:ℤ)*j = (a:ℤ)*b - (u:ℤ)*v) :
    (j:F) + (a:F)*b*((fermat a q:F)+fermat b q) -
      (u:F)*v*((fermat u q:F)+fermat v q) = 0 := by
  have lift : (q:ℤ)^2 ∣ ((a:ℤ)*b)^q - ((u:ℤ)*v)^q :=
    VariableSlope.lift_power ⟨j,eq.symm⟩
  obtain ⟨k,hk⟩ := lift
  rw [pair ha hb, pair hu hv] at hk
  have div : (q:ℤ) ∣ j + (a:ℤ)*b*((fermat a q:ℤ)+fermat b q) -
      (u:ℤ)*v*((fermat u q:ℤ)+fermat v q) := by
    refine ⟨k - (a:ℤ)*b*fermat a q*fermat b q + (u:ℤ)*v*fermat u q*fermat v q, ?_⟩
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.out.ne_zero : (q:ℤ) ≠ 0)
    linear_combination hk + eq
  simpa only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr div

theorem relation {S : Finset ℕ} {c : F}
    (sizes : ∀ a ∈ S, 0 < a ∧ a < q) (line : ∀ a ∈ S, OnLine c a)
    {x : Quad} (hx : x ∈ collisions q S) :
    (step q x:F) + c*(delta x:F) = 0 := by
  rcases x with ⟨⟨a,b⟩,u,v⟩
  have quot := quotient hx
  obtain ⟨ha,hb,hu,hv,h⟩ := members hx
  dsimp only at ha hb hu hv h
  have eq := carry (sizes _ ha) (sizes _ hb) (sizes _ hu) (sizes _ hv) quot
  have la := line _ ha
  have lb := line _ hb
  have lu := line _ hu
  have lv := line _ hv
  unfold OnLine at la lb lu lv
  simp only [delta, Int.cast_sub, Int.cast_add, Int.cast_natCast]
  linear_combination eq - (b:F)*la - (a:F)*lb + (v:F)*lu + (u:F)*lv + 2*c*h

private theorem faithful {z : ℤ} (short : z.natAbs < q) (zero : (z:F) = 0) : z = 0 := by
  have dvd : q ∣ z.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp zero)
  by_contra ne
  exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr ne) short dvd

variable {X Y : ℕ} {S : Finset ℕ} {c : ZMod q}
    (thin : 4*X < q) (short : Y < q) (height : X^2 ≤ q*Y)
    (bounds : ∀ a ∈ S, 0 < a ∧ a ≤ X) (line : ∀ a ∈ S, OnLine c a)

omit hq in
include bounds in
private theorem spread {x : Quad} (hx : x ∈ collisions q S) :
    (delta x).natAbs ≤ 2*X := by
  obtain ⟨ha,hb,hu,hv,_⟩ := members hx
  have := bounds _ ha
  have := bounds _ hb
  have := bounds _ hu
  have := bounds _ hv
  unfold delta
  omega

include short height bounds in
private theorem step_ne {x : Quad} (hx : x ∈ collisions q S) (ne : gap x ≠ 0) :
    (step q x:F) ≠ 0 := by
  have le := step_size hq.out.pos height (fun a h => (bounds a h).2) hx
  intro h
  have zero := faithful (le.trans_lt short) h
  apply ne
  rw [← quotient hx, zero, mul_zero]

include thin short height bounds line

theorem nonzero (x : Quad) (hx : x ∈ collisions q S) (ne : gap x ≠ 0) : prod x ≠ 0 := by
  have sizes (a : ℕ) (h : a ∈ S) : 0 < a ∧ a < q := by have := bounds a h; omega
  have rel := relation sizes line hx
  have nz : (x.1.1:F) ≠ 0 := by
    have h := sizes _ (members hx).1
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt h.1 h.2
  intro h
  rw [identity, ← quotient hx] at h
  have z := congrArg (fun y : ℤ => (y:F)) h
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_zero, ZMod.natCast_self,
    zero_mul, sub_zero, mul_eq_zero, nz, false_or] at z
  rw [z, mul_zero, add_zero] at rel
  exact step_ne short height bounds hx ne rel

/-- Equal signed nonzero quotients force equal integer sum differences. -/
theorem rigid (x : Quad) (hx : x ∈ collisions q S) (ne : gap x ≠ 0)
    (y : Quad) (hy : y ∈ collisions q S) (same : step q x = step q y) :
    delta x = delta y := by
  have sizes (a : ℕ) (h : a ∈ S) : 0 < a ∧ a < q := by have := bounds a h; omega
  have h := relation sizes line hx
  have g := relation sizes line hy
  have nc : c ≠ 0 := by
    intro eq
    rw [eq, zero_mul, add_zero] at h
    exact step_ne short height bounds hx ne h
  rw [same] at h
  have e : (delta x:F) = (delta y:F) := mul_left_cancel₀ nc (add_left_cancel (h.trans g.symm))
  apply sub_eq_zero.mp
  apply faithful (q:=q)
  · have := spread bounds hx
    have := spread bounds hy
    omega
  rw [Int.cast_sub, e, sub_self]

#print axioms carry
#print axioms relation
#print axioms nonzero
#print axioms rigid
end Proofs.Beal.VariableOrbitBridgeFermat
