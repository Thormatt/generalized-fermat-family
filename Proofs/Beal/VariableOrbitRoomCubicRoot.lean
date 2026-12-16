module

public import Proofs.Beal.VariableOrbitRoomCubicBinomial
import Mathlib.Tactic

/-! # Inverting the binomial expansion with the cubic remainder reduced exactly -/

@[expose] public section
namespace Proofs.Beal.VariableOrbitRoomCubicRoot
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

open VariableOrbitRayShiftBinomial (entry)
variable {q : ℕ} [hq : Fact q.Prime] {R K : Type*} [CommRing R] [Field K]
    [CharP K q] (π : R →+* K)

omit hq in
theorem solve {d y a b c u A B : R}
    (hd : π d = 0) (ha : 2 * π A = -1) (hb : 6 * π B = 2)
    (eq : y + d*A*y^2 + d^2*B*y^3 + q*d^2*u = a+q*d*b+q^2*d^2*c) :
    ∃ z : R, y = a + d*(q*b-A*a^2) + d^2*z ∧ 6*π z = π a^3 := by
  let g := (q:R)*b - A*y^2 + d*((q:R)^2*c - B*y^3 - q*u)
  have first : y = a+d*g := by unfold g;linear_combination eq
  have py : π y = π a := by rw [first,map_add,map_mul,hd,zero_mul,add_zero]
  have pg : π g = -π A * (π a)^2 := by
    simp only [g,map_add,map_sub,map_mul,map_pow,map_natCast,CharP.cast_eq_zero K q,
      zero_mul,hd,zero_sub,add_zero,py,neg_mul]
  let z := (q:R)^2*c - B*y^3 - q*u - A*g*(y+a)
  refine ⟨z,?_,?_⟩
  · have aux : g = (q:R)*b - A*a^2 + d*z := by
      unfold z
      calc
        g = (q:R)*b - A*y^2 + d*((q:R)^2*c - B*y^3 - q*u) := rfl
        _ = _ := by linear_combination -A*(y+a)*first
    rw [first,aux]
    ring
  simp only [z,map_sub,map_add,map_mul,map_pow,map_natCast,CharP.cast_eq_zero K q,py,pg]
  linear_combination (6*π A-3)*(π a)^3*ha - (π a)^3*hb

variable [IsDomain R] [CharZero R]

def second (q : ℕ) (a b : R) : R := q*b - (entry q 2:R)*a^2

omit [IsDomain R] [CharZero R] in
theorem reduced (large : 7≤q) (a b : R) :
    2 * π (second q a b) = (π a)^2 := by
  have e := (VariableOrbitRoomCubicBinomial.residues (K:=K) large).1
  simp only [second,map_sub,map_mul,map_pow,map_natCast,CharP.cast_eq_zero K q]
  linear_combination -(π a)^2*e

theorem extract (large : 7≤q) {d y a b c : R} (nz : d≠0) (hd : (q:R) ∣ d)
    (eq : (1+d*y)^q = 1+q*d*(a+q*d*b+q^2*d^2*c)) :
    ∃ z : R, y = a + d*second q a b + d^2*z ∧ 6*π z = (π a)^3 := by
  obtain ⟨u,hu⟩ := VariableOrbitRoomCubicBinomial.power large hd y
  have qd : (q:R)*d ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hq.out.ne_zero) nz
  have h := mul_left_cancel₀ qd (add_left_cancel (hu.symm.trans eq))
  have dv : π d = 0 := by
    obtain ⟨r,hr⟩ := hd
    rw [hr,map_mul,map_natCast,CharP.cast_eq_zero K q,zero_mul]
  obtain ⟨ha,hb⟩ := VariableOrbitRoomCubicBinomial.residues (K:=K) large
  exact solve π dv (by rw [map_natCast]; exact ha) (by rw [map_natCast]; exact hb) h

#print axioms solve
#print axioms reduced
#print axioms extract

end
end Proofs.Beal.VariableOrbitRoomCubicRoot
